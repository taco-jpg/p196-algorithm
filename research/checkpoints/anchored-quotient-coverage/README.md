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

## Reproduction

Use a fresh external working directory with the pinned compiler on PATH, the original modules on LEAN_PATH, and CHECKER set to the official checker executable. For each module copy its `.lean.in` file to the same name ending in `.lean`. Copy `check.py` and run the following commands there.

```sh
mkdir -p objects attempts receipts
export LEAN_PATH="$PWD/objects:$LEAN_PATH"
python3 check.py FiberLayout fresh
python3 check.py AnchoredRows fresh
python3 check.py BudgetCoverage fresh
```

The command compiles the module, replays just its object and audits the formula and axioms of each exported theorem. The checkpoint remains outside the active Lean build. Repository integration, numeric CNF correspondence and individual clique evidence are separate tasks. No passing automaton or conclusion on decimal 196 is claimed.
