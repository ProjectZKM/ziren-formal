# Normalize commit projection and assertions

The target is [`verify_core_jagged` at bf38a7e](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/core_jagged.rs#L112-L558). A successful single-shard invocation publishes one fragment. Its Core program counters delimit the fragment. The next shard is the successor of the input shard. The execution shard advances only for a CPU fragment.

## Source correspondence

[The slicer](src/main.rs) uses the Rust AST to retain the local initializers and single-shard guard at lines 152–185 and the complete sequential suffix at lines 289–554. [The probe](driver.rs) supplies fresh registers at the output of parallel shard verification and global chain processing. It runs the original `InnerConfig` Builder, including the actual key hash, public-value digest, completion checks and commit. The key hash result is a port of the projection. The two global chain ports may coincide.

[The checker](check.py) requires one terminal commit, resolves the scalar definitions feeding its first 240 registers and rejects unresolved outputs. It checks the full expansion of each indexed expression. All 16 assignments to the CPU, memory-init, memory-finalize and global-lookup flags are exercised. Only CPU presence changes the output expressions. The probe also verifies the independent Core slot layout in [Interface.lean](Interface.lean) using the Rust `PublicValues` borrow. Two control runs change the next PC source and shard arithmetic in the Rust AST. The generated projections must then change at slots 41 and 43 respectively.

The same trace gives [Assertions.lean](Assertions.lean): every equality, inequality and range check the suffix emits before the completion checks, in order, with each operand resolved to an input or a constant. An unknown instruction or an unresolved operand stops the checker. The 16-bit range check is recognized by replaying the pinned gadget on the same registers. Runs of assertions of one form are printed with an index, and each member is compared with the printed form. An assertion that is present in some of the 16 configurations only must depend on exactly one of the four flags. The 43 completion checks that follow are counted here and compared with the completion model by the [caller traces](../../../docs/recursion-ir.md). The probe also checks that the key digest is the sponge over the preprocessed commitment followed by the entry PC. Three control runs change the delay-slot offset, the entry PC comparison and the finalize chip condition. Each must change the assertions and leave the committed row alone.

## Theorems

[Proofs.lean](Proofs.lean) identifies all seven coordinates of both `Point` endpoints, derives execution and completion fields, and instantiates `Frontend.Refines` for any fragment validity predicate and observation function. In a two-child Compose fold, the connecting PC agrees and the next Core shard is exactly one greater on natural representatives.

[Length.lean](Length.lean) proves that a complete, possibly unbalanced tree of Normalize leaves has an ordered walk and terminal shard number `1 + xs.length`. Each child receives its starting range from the parent fold. Completion gives the root its starting shard. The count concerns single-shard Normalize leaves only.

The projection assumes correspondence between an accepted fragment and the supplied 200 Core words, flags, key digest and chain endpoints. It relies on the AST slice, Builder register freshness, scalar trace decoder and field layout. It describes output data flow and assertions of successful calls. It does not establish Core execution validity, hash correctness, correctness of the final eight digest registers, or compiler and backend refinement.

[Chain.lean](Chain.lean) reads the walk as one run of an abstract machine from the program entry to PC zero, follows the committed digest and the global sum through the fold, and orders finalized addresses across shards. Its premises and the status of each public value are on the [shard chaining](../../../docs/shard-chaining.md) page.

[Accepted.lean](Accepted.lean) states the conditions on the public values of one shard and proves them equivalent to the extracted assertions. [Checked.lean](Checked.lean) uses them in place of the first shard premise of `Chain.lean`.

[The linked root](Root.lean) instantiates the program composition theorem with this frontend. It preserves the public words and completion checks, and establishes that the final compressed shard coordinate equals one plus the number of contributing fragments in natural arithmetic.

## Reproduction

Use the repository's pinned Rust and Lean environments. From the repository root run

```sh
python3 Composition/Ziren/Normalize/check.py
lake build +Claims.Normalize
```

The checker verifies the Ziren archive from `sources.json` and rebuilds its probe in a temporary directory. `--write` regenerates `Assertions.lean`. The baseline register trace and compiler log are under `.work/normalize/`.
