# Checking the real-line embedding theorem

From this folder, use `lake exe cache get` followed by `lake build`. [Challenge.lean](Challenge.lean) states the supremum-norm form of the theorem, with the maximum coordinate distance. Its axiom guard permits exactly `propext`, `Classical.choice` and `Quot.sound`.

The project uses Lean 4.34.0 and [Mathlib v4.34.0](https://github.com/leanprover-community/mathlib4/commit/5ed2965256430c3649e86755f9576b54eca72435). The Lake manifest pins Mathlib to `5ed2965256430c3649e86755f9576b54eca72435`.

For an optional independent kernel check, build [lean4export](https://github.com/leanprover/lean4export/tree/26cd00e9c7aee06dffe313226ada0edafb58a717) at `26cd00e9c7aee06dffe313226ada0edafb58a717` with `lake +v4.34.0 build lean4export` in its checkout. Use `nanoda_bin` from the [Lean v4.35.0 Linux release](https://github.com/leanprover/lean4/releases/tag/v4.35.0). Its SHA-256 is `c240b74c152a6b5f5a3abc51045d325effff746b6db40d2fe46b84a10bd63610` on arm64 and `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` on x86-64. Put both binaries on PATH. From the built `lean` folder run

```sh
lake env lean4export Endpoint -- LineCase.heinonen_semmes_line > proof.ndjson
cat > check.json <<'EOF'
{
  "export_file_path": "proof.ndjson",
  "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 1,
  "print_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
nanoda_bin check.json
```

## Verification record

On December 17, 2026, on Linux arm64 with one Lean thread, a clean
`lake build` with cached dependencies took 30.00 seconds of wall time
and printed `Build completed successfully (2110 jobs).` The project
started with no local build products. In [Endpoint.lean](Endpoint.lean),
`heinonen_semmes_line` supplies `dimension`, `chains` and `profiles` to
`main_of_inputs` as the three fields of `Inputs`.

The export and independent check above took 8.60 seconds together.
The SHA-256 of `proof.ndjson` was
`6f6b441c02588ef2e99e685e2b14df4b9cae04a3386c4200aa66b2e7e1425e95`.
The checker printed `Checked 21146 declarations with no errors`.
