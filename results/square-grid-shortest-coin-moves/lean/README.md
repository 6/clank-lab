# Replaying the two Lean lemmas

The project uses Lean 4.34.0, release commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, with the standard library. From this directory run `lake build`. [Challenge.lean](Challenge.lean) states the exact two propositions and checks their dependencies. [FirstArrival.lean](FirstArrival.lean) gives their proofs. Each theorem uses `propext`, `Classical.choice` and `Quot.sound`.

`CoinMoving.firstArrival` gives a connected list of work sites and a repetition-free list of bank destinations, with combined length at most one plus the number of moves. Its hypotheses express closure of the arena and the existence of an earlier work neighbor for every new work landing. `CoinMoving.separated` uses the two inequalities on the optimum to recognize a Steiner-tree move budget. The [written proof](../paper/paper.pdf) supplies those hypotheses and the reduction from the published NP-complete problem.

## Independent kernel

The export can be checked by the Rust kernel nanoda. Build `lean4export` with `lake build` at commit `076e8e57707e813375e8f9da8bf989799ace9680` under the pinned Lean version, and `nanoda_bin` with `cargo build --release --locked` at commit `68d5ca9db226849b41a6fff59d796ff19d0a8840`. The recorded Rust build used 1.90.0. From the result directory pass their executable paths to [the replay script](../checks/kernel_replay.py). [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) · [nanoda](https://github.com/ammkrn/nanoda_lib/tree/68d5ca9db226849b41a6fff59d796ff19d0a8840)

```sh
python3 checks/kernel_replay.py "$LEAN4EXPORT" "$NANODA"
```

The valid export contains 1,601 declarations. Its SHA-256 is `0087c311a165a31d17c16bec2a1537c0097ffe180a1a677942c42d851746a2ea`. The script changes exactly one theorem declaration, replacing the proof of first arrival by the proposition it must prove. Nanoda rejects this export on a definitional-equality check. The good and bad inputs are generated locally in a temporary directory.
