# Anchored quotient coverage for the decimal 196 checker

The [anchored budget search](../folded-dfa-196-fusion/anchored-covers/README.md) assigns prefix labels inside the fibers of a fixed quotient. This checkpoint formalizes the coverage argument behind that restriction. The original files at `24312e308a8bac32b6d3105f1531c98e688690c3` are unchanged.

## Exact numbering

`Fusion196.AnchoredBudget.layout_exists` in [FiberLayout](proof/FiberLayout.lean.in) takes a projection from all N states into Q fibers and an ordered list of prescribed states in each fiber. Each list must have no repetitions and all its entries must have that projection. The theorem constructs an encoding and inverse onto consecutive active slots, preserves every prescribed position, and proves that the sum of the capacities equals N. Even unreachable states are counted. It reuses `FinitePrefixCertificate.fin_injective_le`.

The source compiled under Lean 4.19.0 at commit `6caaee842e94`. Official Lean4Checker `e11f65c651edd58d68ba260015d2bfde5102cd7f` replayed the same object. The independent imported endpoint audit reports only `propext`, `Classical.choice`, and `Quot.sound`. [The original logs](receipts/) include commands, timing, source and object SHA-256. The original object is stored as XZ under base64. [Provider identities](providers.json) cover the larger dependency cone for the subsequent checker proof. Of these providers, 29 were reused unchanged and two missing imports were restored from the pinned sources.

## Projected transition rows

[AnchoredRows](proof/AnchoredRows.lean.in) proves `normalize`, `machine_projects` and `machine_run` in the same namespace. Any machine projecting onto the stated base on all 19 letters, with a nonempty list of valid prefix witnesses in each fiber, admits an anchored table with the same number of states. The root list is the single empty prefix. For every fiber the visited states must be pairwise distinct and project to that fiber. The table agrees on every state and every original letter. This includes unused states. Its arbitrary inactive rows use slot zero. Every decoding projects to the specified base and the decoded run agrees with the slot run at arbitrary valid lengths.

The original failed elaboration and log are retained in [attempts](attempts/) and [receipts](receipts/). Only three proof expressions changed. The successful source compiled and replayed on the same object. Imported audits report no axioms for `machine_projects`, only `propext` for `machine_run`, and the three permitted axioms for `normalize`. The [terminal criterion](../../../lean/P196/FoldedDFAMonitor/TerminalSaturation/Bounded.lean) is the intended next consumer. This representation does not assert a concrete formula or solver result.

## Budget equivalence

[BudgetCoverage](proof/BudgetCoverage.lean.in) now applies the original bounded terminal criterion. `within_iff` proves that the sum of the active slots above the per-fiber minima is at most the available slack exactly when N is within the total budget. Each individual capacity is also bounded by its own minimum plus that slack. `budget_iff` and `excluded_iff` transfer the original passing checker question in both directions. They quantify over all sizes at most the budget, all acceptance entries and both witnesses. Under the explicit `SoundPins` obligation, refutation is equivalent to a forbidden terminal route of fewer than 11N edges for each anchored table and numbering within budget.

The route length bound does not truncate the widths of the physical words on its edges. No concrete refutation or `SoundPins` proof for a saved table is assumed to be available. All three imported audits passed using only the permitted axioms. The original object passed kernel replay.

## Source history at d28b604c

The [draft sources](drafts/) preserve two independent follow-ups. The following records describe their status at the source freeze. Later checked receipts supersede the indicated pending statuses.

* `ArrayTransport` aims to preserve every literal transition and terminal array entry, including center absence and center zero, with the original safety and closure witnesses.
* `AnchorCheck`, `Quotient45Data`, and `Quotient45` target the concrete k45p72/000 instance with 64 positions. The input is the [literal table](../folded-dfa-196-fusion/shortest-terminal-paths/models/k45p72/000.json) in the order used by [the existing canonicalizer](../folded-dfa-196-fusion/parity-covers/lift.py), together with [the saved cliques](../folded-dfa-196-fusion/anchored-covers/cliques.json). Singleton fibers use their first breadth-first word. The attempted proof calls the existing `Fusion196.row_sound` and [the positive supplier through time 126](https://github.com/taco-jpg/p196-algorithm/blob/3e2df362daf9a5d7d8b3b5a5a27458e30e5729b9/research/checkpoints/current-mask-quotient-196/formal/CurrentMaskRefutationsOrbit126.lean.in). The ten required off-main original objects and sources were recovered from the exact 5,697,212-byte archive and matched the manifest. The original missing main imports were being recovered at the time of this freeze.

[The input map](drafts/inputs.json) records the order and each of the 20 trace selections. The converter takes the original transition array, the k45p72/000 cliques, the Orbit95 source, and the Segment099, 103, 107, 111 and 115 sources in that order. Conversion and external JSON correspondence are separate from kernel checks of literal data.

## Original d and f arrays

[ArrayTransport](proof/ArrayTransport.lean.in) has passed strict compilation, same-object kernel replay and six imported audits. The file is byte-for-byte identical to the original d28b604c draft. `indexed_d` tests the exact transition bit using equality of both slot components and `indexed_f` recovers every original terminal bit. `center_queries` separates absent center (slot 0) from center zero (slot 1). `indexed_run` covers every valid word. The theorem `repack_eq` is equality of the entire original BooleanDFA, with no renaming of the concrete state indices. It uses only `propext` and `Quot.sound`. Under the projection and witness premises, `anchored_arrays` preserves that equality and the very same raw and rb arrays for the literal checker. No numeric CNF numbering convention is assumed.

## Reproduction

Use a fresh external working directory with the pinned compiler on PATH, the original modules on LEAN_PATH, and CHECKER set to the official checker executable. For each module copy its `.lean.in` file to the same name ending in `.lean`. Copy `check.py` and run the following commands there.

```sh
mkdir -p objects attempts receipts
export LEAN_PATH="$PWD/objects:$LEAN_PATH"
python3 check.py FiberLayout fresh
python3 check.py AnchoredRows fresh
python3 check.py BudgetCoverage fresh
python3 check.py ArrayTransport fresh
```

The command compiles the module, replays just its object and audits the formula and axioms of each exported theorem. The checkpoint remains outside the active Lean build. Repository integration, numeric CNF correspondence and individual clique evidence are separate tasks. No passing automaton or conclusion on decimal 196 is claimed.
