#!/bin/sh
# Run after "lake build Finite". Keep the large exports outside the checkout.
# Each stage can run in its own timed process.
set -eu
test "$#" = 2 || { echo "Usage: $0 {export|check|reject|lean-control} DIRECTORY" >&2; exit 2; }
mkdir -p "$2"
out=$(cd "$2" && pwd)
cd "$(dirname "$0")"
set -- "$1" Graham.Full.euclideanConclusion Graham.Full.monochromatic \
    Graham.Full.realClaim Graham.Full.realInputs Graham.Full.measurable \
    Graham.Full.inputs_measurable Graham.Transfer.RealTransfer.transfer_real \
    Graham.Pollard.arc_bound
stage=$1
shift
case "$stage" in
  export)
    lake env "${LEAN4EXPORT:-lean4export}" Full -- "$@" > "$out/proof.ndjson"
    python3 audit-export.py "$out" "$@"
    (cd "$out" && sha256sum proof.ndjson wrong.ndjson > SHA256SUMS && cat SHA256SUMS)
    ;;
  check)
    (cd "$out" && sha256sum -c SHA256SUMS)
    "${NANODA:-nanoda_bin}" nanoda.json < "$out/proof.ndjson" > "$out/check.log" 2>&1 ||
      { tail -c 2000 "$out/check.log"; exit 1; }
    cat "$out/check.log"
    grep -Eq '^Checked [1-9][0-9]* declarations with no errors$' "$out/check.log"
    ;;
  reject)
    (cd "$out" && sha256sum -c SHA256SUMS)
    code=0
    "${NANODA:-nanoda_bin}" nanoda.json < "$out/wrong.ndjson" > "$out/reject.log" 2>&1 || code=$?
    echo "nanoda negative control exited $code"
    test "$code" = 101 && grep -F 'assertion failed: self.def_eq(u, v)' "$out/reject.log" ||
      { tail -c 2000 "$out/reject.log"; exit 1; }
    ;;
  lean-control)
    code=0
    lake env lean --stdin > "$out/lean-control.log" 2>&1 <<'LEAN' || code=$?
import Lean
import Full

open Lean
run_cmd do
  let env ← getEnv
  let some (.thmInfo thm) := env.find? ``Graham.Full.euclideanConclusion
    | throwError "missing theorem"
  let copy := { thm with name := `Graham.ControlCopy }
  unless (env.addDeclCore 0 0 (.thmDecl copy) none).isOk do
    throwError "unchanged proof failed"
  match env.addDeclCore 0 0 (.thmDecl { copy with value := copy.type }) none with
  | .error (.declTypeMismatch ..) => throwError "control rejected by Lean (declTypeMismatch)"
  | .error _ => throwError "unexpected kernel error"
  | .ok _ => logError "invalid proof accepted"
LEAN
    echo "Lean negative control exited $code"
    test "$code" = 1 && grep -Ex '<stdin>:[0-9]+:[0-9]+: error: control rejected by Lean \(declTypeMismatch\)' "$out/lean-control.log" ||
      { tail -c 2000 "$out/lean-control.log"; exit 1; }
    ;;
  *) echo "unknown stage $stage" >&2; exit 2 ;;
esac
