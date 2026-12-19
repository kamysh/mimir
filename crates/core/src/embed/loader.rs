//! Keep ONNX weights in their original file. Rewrite only the in-memory
//! protobuf envelope so tract reads each initializer from its exact byte
//! range, instead of retaining a second model-size buffer during conversion.
use anyhow::{bail, ensure, Context, Result};
use std::{
    fs::File,
    io::{BufReader, Read, Seek, SeekFrom},
    path::Path,
};
use tract_onnx::prelude::*;

fn read_varint(input: &mut impl Read) -> Result<u64> {
    let mut value = 0;
    for shift in (0..64).step_by(7) {
        let mut byte = [0];
        input.read_exact(&mut byte)?;
        ensure!(shift < 63 || byte[0] <= 1, "overflow in ONNX length");
        value |= u64::from(byte[0] & 127) << shift;
        if byte[0] < 128 {
            return Ok(value);
        }
    }
    bail!("invalid ONNX varint")
}
fn varint(out: &mut Vec<u8>, mut value: u64) {
    while value >= 128 {
        out.push(value as u8 | 128);
        value >>= 7;
    }
    out.push(value as u8);
}
fn bytes(out: &mut Vec<u8>, tag: u64, data: &[u8]) {
    varint(out, tag);
    varint(out, data.len() as u64);
    out.extend_from_slice(data);
}
// Descend only through ModelProto.graph, GraphProto.initializer and
// TensorProto.raw_data. All other length-delimited fields are opaque.
fn envelope(
    input: &mut (impl Read + Seek),
    end: u64,
    path: &[u64],
    ranges: &mut Vec<Option<(u64, u64)>>,
) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    while input.stream_position()? < end {
        let tag = read_varint(input)?;
        let size = match tag & 7 {
            0 => {
                varint(&mut out, tag);
                varint(&mut out, read_varint(input)?);
                continue;
            }
            1 => 8,
            5 => 4,
            2 => read_varint(input)?,
            _ => bail!("unsupported ONNX field type"),
        };
        let start = input.stream_position()?;
        let next = start.checked_add(size).context("ONNX field overflow")?;
        ensure!(next <= end, "truncated ONNX field");
        if tag == path[0] && path.len() == 1 && size > 0 {
            let range = ranges.last_mut().context("weight without initializer")?;
            ensure!(
                range.replace((start, size)).is_none(),
                "duplicate ONNX payload"
            );
            input.seek(SeekFrom::Start(next))?;
        } else if tag == path[0] && path.len() > 1 {
            if path.len() == 2 {
                ranges.push(None);
            }
            bytes(&mut out, tag, &envelope(input, next, &path[1..], ranges)?);
        } else {
            varint(&mut out, tag);
            if tag & 7 == 2 {
                varint(&mut out, size);
            }
            let n = out.len();
            out.resize(
                n.checked_add(usize::try_from(size)?)
                    .context("oversize ONNX field")?,
                0,
            );
            input.read_exact(&mut out[n..])?;
        }
    }
    ensure!(input.stream_position()? == end, "invalid ONNX boundary");
    Ok(out)
}

struct Weight {
    name: String,
    shape: Vec<usize>,
    offset: u64,
}

impl Weight {
    fn read(&self, file: &File) -> Result<Tensor> {
        use std::os::unix::fs::FileExt;
        let mut tensor = Tensor::zero::<f32>(&self.shape)?;
        file.read_exact_at(tensor.as_bytes_mut(), self.offset)?;
        Ok(tensor)
    }
}

// Feed raw FP32 initializers to the same tract Const nodes directly.
// The loader keeps one file descriptor across all reads, so replacement
// of the cache path cannot mix revisions inside one graph.
pub(super) fn load(path: &Path) -> Result<InferenceModel> {
    let file = File::open(path)?;
    let len = file.metadata()?.len();
    let mut ranges = Vec::new();
    let graph = envelope(&mut BufReader::new(&file), len, &[58, 42, 74], &mut ranges)?;
    let loader = tract_onnx::onnx();
    let mut proto = loader.proto_model_for_read(&mut graph.as_slice())?;
    let g = proto.graph.as_mut().context("missing ONNX graph")?;
    ensure!(
        g.initializer.len() == ranges.len(),
        "invalid initializer list"
    );
    let mut weights = Vec::new();
    for (init, range) in std::mem::take(&mut g.initializer).into_iter().zip(ranges) {
        if let Some((offset, bytes)) = range {
            ensure!(
                init.data_type == tract_onnx::pb::tensor_proto::DataType::Float as i32
                    && cfg!(target_endian = "little"),
                "expected little-endian BGE FP32 initializer"
            );
            let shape = init
                .dims
                .into_iter()
                .map(usize::try_from)
                .collect::<Result<Vec<_>, _>>()?;
            let size = shape
                .iter()
                .try_fold(4usize, |size, n| size.checked_mul(*n));
            ensure!(
                size == Some(usize::try_from(bytes)?),
                "invalid ONNX weight size"
            );
            weights.push(Weight {
                name: init.name,
                shape,
                offset,
            });
        } else {
            g.initializer.push(init);
        }
    }
    let mut parsed = loader.parse(&proto, None)?;
    let model = &mut parsed.model;
    // Parse first so tract resolves every operator. Bind only the omitted
    // weights, leaving genuine input ports in their original order.
    let mut pending: std::collections::HashSet<_> = parsed.unresolved_inputs.into_iter().collect();
    let mut bound = std::collections::HashSet::new();
    std::thread::scope(|scope| -> Result<()> {
        let tasks: Vec<_> = weights
            .chunks(weights.len().div_ceil(4).max(1))
            .map(|chunk| {
                let file = &file;
                scope.spawn(move || {
                    chunk
                        .iter()
                        .map(|w| {
                            let data = w.read(file)?.into_arc_tensor();
                            let op = tract_onnx::tract_core::ops::konst::Const::new(data.clone())?;
                            let fact = InferenceFact::from(TypedFact::from(data));
                            Ok((&w.name, op, fact))
                        })
                        .collect::<Result<Vec<_>>>()
                })
            })
            .collect();
        for task in tasks {
            for (name, op, fact) in task
                .join()
                .map_err(|_| anyhow::anyhow!("loading encoder weights failed"))??
            {
                ensure!(pending.remove(name), "unexpected ONNX initializer {name}");
                let outlet = parsed.outlets_by_name[name];
                bound.insert(outlet);
                model.node_mut(outlet.node).op = Box::new(op);
                model.set_outlet_fact(outlet, fact)?;
            }
        }
        Ok(())
    })?;
    ensure!(pending.is_empty(), "unresolved ONNX inputs");
    let inputs: Vec<_> = model
        .input_outlets()?
        .iter()
        .copied()
        .filter(|x| !bound.contains(x))
        .collect();
    model.set_input_outlets(&inputs)?;
    Ok(parsed.model)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn retains_non_weight_fields_and_indexes_the_original_file() -> Result<()> {
        let mut tensor = vec![16, 1];
        bytes(&mut tensor, 74, &1.0f32.to_le_bytes());
        let mut graph = Vec::new();
        bytes(&mut graph, 42, &tensor);
        bytes(&mut graph, 42, &[16, 1]);
        let mut file = Vec::new();
        bytes(&mut file, 58, &graph);
        let mut ranges = Vec::new();
        let stripped = envelope(
            &mut Cursor::new(&file),
            file.len() as u64,
            &[58, 42, 74],
            &mut ranges,
        )?;
        assert_eq!(stripped, [58, 8, 42, 2, 16, 1, 42, 2, 16, 1]);
        assert_eq!(ranges, [Some((8, 4)), None]);
        assert_eq!(&file[8..12], &1.0f32.to_le_bytes());
        Ok(())
    }

    #[test]
    fn rejects_bad_boundaries_overflow_and_duplicate_payloads() {
        for invalid in [
            vec![58, 3, 42, 1, 74, 1, 0],
            vec![58, 8, 42, 6, 74, 1, 0, 74, 1, 1],
            vec![255; 10],
            vec![58, 2, 42, 8],
        ] {
            assert!(envelope(
                &mut Cursor::new(&invalid),
                invalid.len() as u64,
                &[58, 42, 74],
                &mut Vec::new()
            )
            .is_err());
        }
    }
}
