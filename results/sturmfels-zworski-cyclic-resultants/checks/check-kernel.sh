#!/bin/sh
# Run after building the Lean project with Lake.
set -eu
checks=$(cd "$(dirname "$0")" && pwd)
lean=$(cd "$checks/../lean" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' HUP INT TERM
exporter_rev=26cd00e9c7aee06dffe313226ada0edafb58a717
nanoda_toolchain=leanprover/lean4:v4.35.0

cd "$scratch"
curl -fsSL --retry 2 \
  "https://codeload.github.com/leanprover/lean4export/tar.gz/$exporter_rev" \
  -o export.tar.gz
echo '31241072b51f6a78e1e27ee2ca06a096a0f596e57989cfe5105b08b2cf93f325  export.tar.gz' |
  sha256sum -c -
mkdir exporter
tar -xzf export.tar.gz -C exporter --strip-components=1
cp "$lean/lean-toolchain" exporter/
(cd exporter && lake build lean4export)
elan toolchain install "$nanoda_toolchain"
nanoda="$(elan run "$nanoda_toolchain" lean --print-prefix)/bin/nanoda_bin"

(cd "$lean" && lake env "$scratch/exporter/.lake/build/bin/lean4export" \
  CyclicResultants.Recovery -- SZ.recovery) > proof.ndjson
python3 "$checks/export-check.py"
"$nanoda" valid.json
if "$nanoda" corrupt.json > corrupt.log 2>&1; then
  echo 'Error: kernel accepted the invalid proof control' >&2
  exit 1
fi
if ! grep -Fq 'assertion failed: self.def_eq(u, v)' corrupt.log; then
  cat corrupt.log >&2
  exit 1
fi
echo 'Kernel rejected the invalid proof control'
