# Checks

The Lean project in [../lean](../lean) uses Lean 4.34.0 and Mathlib, pinned
in `lean-toolchain` and `lake-manifest.json`. Building it checks every proof;
the main theorem `Ratrec.cdmp_conjecture1` uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Independent kernel replay

An independent kernel checker replays the main theorem from an export of it
and all its dependencies. Build
[lean4export](https://github.com/leanprover/lean4export) at tag `v4.34.0`
(commit `076e8e5`) and [nanoda](https://github.com/ammkrn/nanoda_lib) at
commit `7aa17cf`, then run this from the `lean` folder after the build:

```sh
lake env /path/to/lean4export/.lake/build/bin/lean4export Main -- Ratrec.cdmp_conjecture1 > headline.ndjson
/path/to/nanoda_lib/target/release/nanoda_bin nanoda.json
```

Here `nanoda.json` is

```json
{
  "export_file_path": "headline.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true, "string_extension": true,
  "pp_declars": ["Ratrec.cdmp_conjecture1"],
  "pp_to_stdout": true, "print_success_message": true
}
```

It prints the theorem, the three axioms and
`Checked 32947 declarations with no errors`. The count includes the
constructors and recursors of the inductive types.
