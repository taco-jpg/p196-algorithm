# Compatibility failure checkpoint: run51677002276

**Status: FAILED. No mathematical compatibility verdict.**

The original execution at source commit `7ac84f40c8e61c13a6353de43b810060f94dcae5` launched one official checker process. Run51677002276/job159742899340 finished with failure. Artifact17804194768 is retained as the exact original outer ZIP: 1,350,918 bytes, SHA256 `dd30569b31a47d42e3e98a32723419cab0776927b06759e06c73792f036ec8b5`, existing Git blob `92ba54769e8752d662044aa86b88552f34e19455`. The ZIP was copied without recompression; its original inner evidence contains53 members.

## Actual outcome

The first target, `P196.Direct196Nongrowth.IncomingNineEighteen`, exited1 after0.11662915100004057 seconds. Its exact96-byte stage log reports:

```text
uncaught exception: Could not find any oleans for: P196.Direct196Nongrowth.IncomingNineEighteen
```

The second target, `P196.Actual196NongrowthAdjacency.OneNineGrowthHead`, did not run. There were zero old-source compilations, zero new-theorem credit, 和 zero canonical-key updates. The selected seven old source/object bindings 和 all recorded byte, link, mode, 和 runtime checks passed. The full runtime inventory contains5,145 records. These input checks do not establish compatibility.

The original `run.json`, run/job/artifact metadata, complete job log, stage log, 和53-member inner-evidence map are retained unchanged. Independent review `a6bc81d6db06429c3463fb2dfb74f4494ec8be14a1b5050cc3864e1e83f3e377` records `VERIFIED_FAILURE_UNACCEPTED`; the exact verifier 和 its expected-bindings input are included.

## Source-confirmed discovery diagnosis

The pinned checker enumerates object files 和 infers module names before replaying declarations. Lean's path inference resolves a file through `IO.FS.realPath` 和 requires its resolved path to lie beneath a search root. The failed wrapper supplied the overlay `object_root` as its sole project `LEAN_PATH`. Its controlled links resolved into the physically separate `import_root`, so module inference rejected containment. The target bytes existed; the checker did not reach target declaration replay.

The unchanged diagnosis packet records both inspected source identities, each matched against the original pinned runtime manifest:

- [lean4checker Main.lean at e11f65c651edd58d68ba260015d2bfde5102cd7f](https://github.com/leanprover/lean4checker/blob/e11f65c651edd58d68ba260015d2bfde5102cd7f/Main.lean): 4,300 bytes, SHA256 `7d1b069e43b77bf5963a5e32eb6c706ccf22c31693fe16d56c7d7b3ee65477e4`.
- [Lean4v4.19 src/Lean/Util/Path.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/Path.lean): 6,833 bytes, SHA256 `3f966381e64955d24eba508ccbfe7d931aaba0ce990948f8b447eb47b38a4c98`.

The source diagnosis identifies the narrow wrapper correction: use the physical `import_root` as project `LEAN_PATH` 和 record that same path. This checkpoint preserves the failed attempt; it does not assert that a retry succeeded.

## Continuity boundary

Both original object-context conflicts remain unresolved by this attempt. The Global3/9 gate remains disabled; the four Joint target objects remain pending. P196 remains unresolved. The original mathematical sources, accepted object bytes, proof credit, 和 existing acceptance keys are unchanged.

The disabled203 dependency packet is separately preserved in function cache. Publication of this directory is preservation of actual failed execution evidence, not acceptance, promotion, a new proof, or permission to widen the native scope.
