#!/usr/bin/env bash
# Checks that a BAM whose MD5 does not match the depositors' digest stops the batch
# reproduction's worker before counting, and that xargs passes the failure on.
# Offline: curl and the counting step are replaced by stubs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
mkdir -p windows
eval "$(sed -n '/^count_bam() {/,/^}/p' "$here/reproduce_batch.sh")"
curl() { printf 'not the deposited bytes' > "${@: -1}"; }
python() { : > counted; }
export -f count_bam curl python
export HERE=$t
good=$(printf 'not the deposited bytes' | md5sum | cut -d' ' -f1)
# A matching digest is counted.
printf 'ok example.org/ok.bam %s\n' "$good" | xargs -n 3 bash -c 'count_bam "$@"' _
[[ -e counted ]] || { echo "the worker did not count a BAM with a matching digest"; exit 1; }
rm counted
# A mismatched digest stops before counting, and xargs exits nonzero.
if printf 'bad example.org/bad.bam 00000000000000000000000000000000\n' |
        xargs -n 3 bash -c 'count_bam "$@"' _ >/dev/null 2>&1; then
    echo "digest mismatch did not stop the worker"; exit 1
fi
[[ ! -e counted ]] || { echo "the worker counted a BAM with a mismatched digest"; exit 1; }
echo "a digest mismatch stops the batch worker before counting"
