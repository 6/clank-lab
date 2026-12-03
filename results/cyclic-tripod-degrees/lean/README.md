# The indexed table fiber in Lean

Run `lake build` in this directory with Elan. The project uses Lean 4.34.0 and the libraries distributed with Lean. It has no external package dependencies.

[Challenge.lean](Challenge.lean) states the two conclusions for every positive chain length, checks the weights and both endpoints at length three, and checks the axiom lists. [TableFiber.lean](TableFiber.lean) defines the four entries of each block and the actual row, column and symbol counts. Its theorem `CyclicTripod.Table.tableFiber_iff` identifies all tables satisfying the three margins. The theorem `CyclicTripod.Table.endpoints_ne` distinguishes the two tables by their last positive-chain block. Both depend on `propext` and `Quot.sound`.

[CrossedChains.lean](CrossedChains.lean) proves the integer equations that determine all block counts from the last entry of one chain. Section 2 of the [paper](../paper/paper.pdf) identifies the indexed blocks with all allowed cyclic flows by hand. The toric-ideal argument, extension to more leaves, set-theoretic lower bound and asymptotic estimate also have written proofs. The [finite checks](../checks/README.md) start directly with ordinary cyclic residues.
