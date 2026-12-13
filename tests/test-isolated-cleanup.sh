#!/usr/bin/env bash
# Exercise the real runner's exit trap without compiling or starting a database.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/mimir-cleanup-regression.XXXXXXXX")
roots=()
cleanup() {
    local status=$? root
    if ((status == 0)); then
        for root in "${roots[@]}"; do rm -rf -- "$root"; done
        rm -rf -- "$scratch"
    else
        for root in "${roots[@]}"; do remove_isolated_builds "$root" || true; done
        printf 'Cleanup regression evidence: %s\n' "$scratch" >&2
    fi
    exit "$status"
}
trap cleanup EXIT
source "$repo/scripts/lib/isolated-environment.sh"
mkdir -p "$scratch/cache" "$scratch/owned/target" "$scratch/owned/eval-target"
printf 'shared cache\n' > "$scratch/cache/keep"
printf 'command output\n' > "$scratch/owned/command.log"
remove_isolated_builds "$scratch/owned"
[[ -f $scratch/owned/command.log && -f $scratch/cache/keep ]]
ln -s "$scratch/cache" "$scratch/owned/target"
remove_isolated_builds "$scratch/owned"
[[ -f $scratch/cache/keep && ! -L $scratch/owned/target ]]
if remove_isolated_builds /; then echo 'Accepted filesystem root' >&2; exit 1; fi

mkdir "$scratch/bin"
real_bash=$(command -v bash)
real_rm=$(command -v rm)
printf '#!/bin/sh\ncase "$1" in */tests/test-isolated-runner.sh|*/tests/test-isolated-cleanup.sh) exit 0;; esac\nexec %s "$@"\n' "$real_bash" > "$scratch/bin/bash"
printf '#!/bin/sh\nexit 0\n' > "$scratch/bin/cargo"
cat > "$scratch/bin/cp" <<'SH'
#!/usr/bin/env bash
set -eu
CLEANUP_SCENARIO=$(cat "$(dirname "$0")/../scenario")
destination=${!#}
mkdir -p "$destination" "${destination%/target/}/eval-target"
printf 'private artifact\n' > "$destination/artifact"
case $CLEANUP_SCENARIO in
    failure) printf 'cache copy failed\n' >&2; exit 42;;
    signal) kill -TERM "$PPID";;
esac
SH
chmod +x "$scratch/bin/"*
for scenario in success failure signal run-signal cleanup-failure; do
    printf '%s\n' "$scenario" > "$scratch/scenario"
    expected=0
    case $scenario in failure) expected=42;; signal|run-signal) expected=143;; cleanup-failure) expected=1;; esac
    if [[ $scenario == run-signal ]]; then
        cat > "$scratch/bin/cargo" <<'SH'
#!/bin/sh
printf 'retained stdout\n'
printf 'retained stderr\n' >&2
kill -TERM "$PPID"
exit 17
SH
    elif [[ $scenario == cleanup-failure ]]; then
        printf '#!/bin/sh\nexit 0\n' > "$scratch/bin/cargo"
        printf '#!/bin/sh\nfor arg do case "$arg" in /tmp/mimir-tests-*/target) exit 31;; esac; done\nexec %s "$@"\n' "$real_rm" > "$scratch/bin/rm"
        chmod +x "$scratch/bin/rm"
    fi
    status=0
    PATH="$scratch/bin:$PATH" MIMIR_TEST_BUILD_CACHE="$scratch/cache" CLEANUP_SCENARIO=$scenario \
        "$real_bash" "$repo/scripts/test-isolated.sh" --check format > "$scratch/$scenario.stdout" 2> "$scratch/$scenario.stderr" || status=$?
    root=$(sed -n 's/^Isolated test artifacts: //p' "$scratch/$scenario.stdout")
    [[ $root == /tmp/mimir-tests-* && -d $root ]]
    roots+=("$root")
    [[ $status == "$expected" ]]
    removed=true
    if [[ $scenario == cleanup-failure ]]; then
        removed=false
        [[ -f $root/target/artifact ]]
    else
        [[ ! -e $root/target && ! -e $root/eval-target ]]
    fi
    [[ -f $scratch/cache/keep ]]
    jq -e --argjson code "$expected" --argjson removed "$removed" '.exit_code == $code and .build_artifacts_removed == $removed and .container_removed' "$root/result.json" > /dev/null
    if [[ $scenario == success ]]; then
        [[ -f $root/002-isolation-regressions.stdout && -f $root/002-isolation-regressions.stderr && -f $root/002-isolation-regressions.exit ]]
    elif [[ $scenario == run-signal ]]; then
        [[ -f $root/004-format.exit && -f $root/004-format.log ]]
        [[ $(<"$root/004-format.stdout") == 'retained stdout' ]]
        [[ $(<"$root/004-format.stderr") == 'retained stderr' ]]
    fi
    printf '%s: exit %s; builds removed=%s; cache and command logs preserved\n' "$scenario" "$status" "$removed"
done
