//! Check every proposed lesson before publishing any effects.
use crate::{
    learning::{Experience, Review},
    validation::{Code, Refusal, Segment},
};
use anyhow::Result;
use std::collections::HashSet;

pub fn validate_review(review: &Review, experience: &Experience) -> Result<()> {
    let mut items = experience.learning_items.clone();
    let mut ids: HashSet<_> = items.iter().filter_map(|i| i.id).collect();
    for (index, item) in review.extracted_items.iter().enumerate() {
        let fault = |code, field: &str, message: &str| {
            let identity = item
                .key
                .clone()
                .or_else(|| item.id.map(|id| id.to_string()))
                .unwrap_or_default();
            Refusal::invalid(
                code,
                vec![
                    Segment::Key("extracted_items".into()),
                    Segment::Index(index),
                    Segment::Key(field.into()),
                ],
                format!("extracted_items[{index}].{field} (item {identity}): {message}"),
            )
        };
        if !item.id.is_some_and(|id| ids.insert(id)) {
            return Err(fault(
                Code::Duplicate,
                "id",
                "The identity must be allocated and distinct from existing items. Cite an existing item in an assessment instead.",
            )
            .into());
        }
        if !experience
            .evidence
            .iter()
            .any(|text| text.contains(&item.statement))
        {
            return Err(fault(
                Code::QuotationMismatch,
                "statement",
                "Quote an exact substring of one evidence entry.",
            )
            .into());
        }
        items.push(item.clone());
    }
    crate::assessment::validate_items(&items)?;
    let assessed: HashSet<_> = review
        .assessments
        .iter()
        .flat_map(|a| a.item_ids.iter().copied())
        .collect();
    let missing: Vec<_> = items
        .iter()
        .enumerate()
        .filter_map(|(n, item)| (!item.id.is_some_and(|id| assessed.contains(&id))).then_some(n))
        .collect();
    if review.unresolved_items != missing {
        return Err(Refusal::invalid(Code::MissingEvidence,vec![Segment::Key("unresolved_items".into())],
            format!("Assess each item or list exactly the unassessed positions in unresolved_items. Expected {missing:?} (supplied items first, starting at zero).")).into());
    }
    Ok(())
}
