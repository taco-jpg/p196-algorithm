# K1 window word refinement — source packet

**Status: SOURCE_ONLY.** Four complete Lean proof attempts are supplied. Compilation, kernel replay, imported endpoint audits, 和 independent acceptance are pending. The `#print axioms` lines request future evidence; they are not audit output.

## Exact scope

The packet refines the reviewed Nat K1 window model to literal UInt64 coefficient/digit-mask operations 和 UInt32 carry-mask operations. `Matches K W S` means exact `toNat` equality on every cell below `K`. `OptionMatches` preserves failure, success, 和 every live output cell. This is the finite window used by the model; arbitrary function values beyond the window are irrelevant to its legal accesses.

The core new endpoint is `feasible64_eq`. Its premises describe numeric bounds for initialization 和 legal frames at the requested finite horizon. Its conclusion is exact Boolean equality of the word 和 Nat programs, including the initial parity check, the frozen-lattice intersection check, 和 each step's centre-zero check. The desired program correspondence is proved through scans 和 steps, rather than used as a premise.

`feasible64_of_concrete_continuation` additionally transfers the existing Nat retention theorem to the word program. It retains the same concrete continuation contract. It does not construct that continuation, instantiate an ordinary decimal word, or prove a result about the orbit of 196.

## Source modules

| File | Intended installed module | Direct imports | Main output |
|---|---|---|---|
| `Support.lean.txt` | `P196.K1WindowRetention.Support` | `Horizon`; `K1MaskNormalization.Bounds` | Derived coefficient/carry support through scans, complete updates, initialization, 和 finite runs |
| `WordScans.lean.txt` | `P196.K1WindowRetention.WordScans` | `Support`; `K1MaskNormalization.Word64` | Literal singleton/even/full masks; up/down scan correspondence; exact seam 和 source selectors |
| `WordStep.lean.txt` | `P196.K1WindowRetention.WordStep` | `WordScans`; `K1MaskNormalization.PairSumWord64` | Derived pairSum operand bounds; complete one-step correspondence; actual carry-mask bounds |
| `WordHorizon.lean.txt` | `P196.K1WindowRetention.WordHorizon` | `WordStep` | Finite-run correspondence, initialization, exact feasible result, 和 conditional retention |

The intended order is `Support → WordScans → WordStep → WordHorizon`. The preceding frozen Nat order is `Scans → Step → Horizon`. Only the four new files belong to this packet. The frozen Nat sources 和 researcher75's files were not edited.

## Reused accepted primitives

Researcher7's `Norm`, `Bounds`, 和 `Word64` supply normalization semantics, coefficient support, 和 exact UInt64/UInt32 normalization correspondence. Researcher75's `ClearBit`, `PairSum`, 和 `PairSumWord64` supply sparse pair-sum semantics. Primitive proofs 和 researcher75's separate local norm/pair composition are not duplicated.

The accepted `PairSumWord64` source was fetched at commit `96589e02914e8bdf40522cdcaaf6f80d509edc0e` from:

`research/checkpoints/serotine75-k1-pairsum-20261224/gate/sources/P196/K1MaskNormalization/PairSumWord64.lean.txt`

Its locally recomputed SHA-256 is `022199556c5a1e95cc7cb9c080361ca78f4c8293bb1b4212a5711c3ea9c0c3de`. The stale reachable local source beginning `62e50860` must not be substituted in a verification gate. Exact source pins 和 the requested endpoint list are in `SOURCE_BINDING.json`.

## Verification gate

1. Obtain acceptance of the frozen Scans/Step/Horizon packet from its exclusive verifier, researcher75. The frozen hashes are recorded in `SOURCE_BINDING.json`.
2. Bind the accepted primitive source/object chain, especially the final `PairSumWord64` source above.
3. Compile the four new sources in dependency order, with the intended module paths.
4. Perform the separate exact-object replay 和 imported endpoint/axiom audit requested by the parent manager.
5. Treat every elaboration error or unexpected dependency as an unresolved source defect until corrected 和 rechecked. Static inspection is not compilation evidence.

The packet contains no custom axiom declaration, `sorry`, `admit`, or `native_decide`. That textual inspection does not replace kernel verification.

## Remaining obligations outside this packet

- C++ signed-integer range/overflow semantics, concrete array storage, 和 compiler/ABI refinement.
- Concrete periodic tables, constructor-length formula, growth schedule, 和 boundary-carry instantiation of `Program`/`FrameLegal`.
- Ordinary-word coefficient/carry extraction sufficient to establish the same `ConcreteStep` 和 `PrefixFits` contracts.
- DFS enumeration completeness, counter semantics, actual run-output verification, 和 the logical connection of a finite computation to the original decimal P196 conjecture.

Parent manager88 owns remote preservation in the single existing Library checkpoint 和 any later verification assignment. This source task launched no compiler, checker, workflow, remote ref, or independent verification queue.
