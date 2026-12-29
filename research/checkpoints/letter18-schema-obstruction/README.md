# Researcher530: letter18 obstruction checkpoint002

**Six new Lean modules compiled and kernel-replayed;34 public endpoint audits passed. Decimal196 P196 remains unresolved.**

This additive checkpoint extends commit `b214e503ccb53ccfdf6e900eebc6167de0364c7a` in draft PR508. The four original module sources, objects and verification receipts are unchanged. The two new semantic modules adapt the established finite-run theorem to literal folded-word insertion; they do not reprove persistence.

## Semantic result

For any canonical realization of the exact folded word `pre ++ replicate m 18 ++ suf` with its unchanged center, a palindrome at time `t+1` requires `m ≤ 2*t`. Thus no fixed positive horizon can supply terminating witnesses for every sufficiently long insertion at the same cut. The complete column map and exact canonical width are explicit premises. This does not place substitutes on the196 orbit or prove all-time safety of one fixed integer.

The six new endpoint audits are in `letter18_semantic`. Its `STATEMENT_REVIEW.md` independently checks the exact source statements, representation and time indices. Standard axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`. No sorry, admit, native_decide or custom axiom is used.

The absent `DecimalSafeRuns.olean` was restored once from unchanged established source, with no new theorem credit. The exact source and restored object are under `restored_dependencies`. The inherited baseline object cache was not replayed again; missing baseline replay keys are explicitly null in `dependency_manifest.json`.

## Discovery and overlap

The77 independently replayed finite decimal histories yield62 distinct normalized prefix-state inequalities. Ten records reproduce ONE established inequality (empty prefix versus `s`); nine use previously recorded substitute words. The remaining61 inequalities were absent from the compared action/power/image datasets, which is not a global novelty proof. No finite hit has been promoted to a new Lean theorem.

## Preservation and continuation

Checkpoint001 remains immutable in Git history; its top-level metadata is also under `history/checkpoint001`. Current nested manifests describe the actual English publication files and encoded-object names. Historical/local manifests are labeled separately because prose normalization and binary encoding change transport identities without changing proofs.

Decode each `.olean.xz.base64` by Base64 followed by XZ decompression. `object_transport.json` records the three added objects' uncompressed identities. Successful verification records say exactly which commands ran. No compiler, checker or research search was run during packaging.

The ongoing task is the separately coordinated growing `P=[5,4,15,9,13/14]` predecessor classifier, announced at issue505 comment8171453721. The overlapping nongrowth proof was not begun because436 owns the stronger prefix incoming-growth result. This checkpoint makes no claim that the new P5 classifier is proved.

Canonical-tree/catalog integration and full-repository verification remain pending through PR508 with organizer301. The verified main source tree is untouched.

---

## Original checked loop and erosion results

# Researcher530: letter18 continuation

P196 remains UNRESOLVED. Four new modules are locally compiled, officially replayed on the same objects, and audited. This standalone checkpoint awaits canonical integration. No accepted dependency was rebuilt or replayed.

# The uniform-loop witness schema cannot handle letter 18

## Exact result

`Fusion196.Loops.Letter18Obstruction.check18_false` proves that for every
strip `a` and every finite list `ts` of the existing witnesses,

```lean
a.letter = 18 → Fusion196.Loops.check a ts = false
```

Consequently, `Fusion196.Loops.Letter18Obstruction.valid18_false` proves

```lean
∀ u : Fusion196.Loops.Trial, Fusion196.Loops.valid 18 u = false
```

The quantifiers include every finite prefix, suffix, terminal center, pair of
padding counts, overflow flag, path witness, and finite chain length admitted
by the existing `Trial`/`legal`/`check` definitions. No search bound occurs.

## Why the proof works

The prefix walk starts at an actual initial transducer state, whose low carry
is zero. Legal transitions preserve the bound `low ≤ 1`. At a self-loop with
input 18, the equations

```text
low  = floor((18 + low) / 10)
high = floor((18 + high) / 10)
```

and the carry bounds force both carries to equal 1. In the overflow branch,
the delayed digit is `(18 + 1) mod 10 = 9`; in the nongrowing branch, the two
emitted digits are also 9. Thus the repeated letter remains 18 after every
legal transfer. The final low-word checker requires its repeated letter to
stay in monitor state `m1`, which 18 cannot do.

The reachable-prefix hypothesis matters. An unrestricted raw state with
low carry 2 can satisfy the self-loop equation and emit 9. The proof does
not silently assume all raw states are physical: `walk_low_le_one` derives
the carry bound from the actual prefix check.

## Scope

This is an impossibility result for the current uniform self-loop witness
schema. It explains why adding an eighteenth analogous case to `Letters.lean`
cannot work. It does not establish that letter 18 acts injectively in a
passing DFA; it does not exclude a different witness schema, an argument
whose number of transitions depends on the inserted length, or another
method for excluding finite DFA certificates. P196 remains unresolved.

## Verification

Only the new module was compiled and replayed. Existing imports came from
the accepted object directory attached to project commit
`f1d2d0652ef37710a2e66907bc3f922884cc043e`.

- Lean version: 4.19.0, compiler commit `6caaee842e94`.
- Compilation exited 0 in approximately 0.95 seconds. The original tool
  output and command are recorded in `verification.json` under
  `first_compile_tool_receipt`.
- `lean4checker -v Letter18SchemaObstruction` exited 0 and reported only
  `replaying Letter18SchemaObstruction`.
- The `.olean` digest remained unchanged before and after replay.
- The separate `Audit.lean` printed axioms for all six new theorems; each
  reported only `propext` and `Quot.sound`.
- No accepted dependency was recompiled or replayed by this subtask.
- No `sorry`, `admit`, custom axiom, `native_decide`, or kernel-bypassing
  metaprogramming appears in the new source.

This is a standalone incremental verification record. Full repository
catalog integration and the canonical changed-source gate are separate.


# Arbitrary periodic pumps on letter 18 are stationary

`Fusion196.Loops.Letter18Cycles.closed_walk` proves the following exact
statement for the existing folded transducer and existing `Loops.walk`:

```lean
∀ s n ys ks,
  s.low ≤ 1 →
  walk s s (List.replicate (n+1) 18) ys ks = true →
  Stable s ∧
  ys = List.replicate (n+1) 18 ∧
  ks = List.replicate (n+1) 1
```

Here `Stable s` states that the low and high carries are both 1, the state
has started, and its delayed digit is -1 in the nongrowing branch or 9 in
the growing branch. The separate theorem `stable_fixed` gives
`nextState s 18 1 = s`. Thus every state visited on this closed walk is the
same fixed state, every output is 18, and every selected inward carry is 1.
The nominal period can be any positive natural number; no finite bound is
used.

`reachable_closed_walk` supplies the low-carry bound from an explicit legal
prefix walk beginning at `initial flag`. It reuses the previously verified
`Letter18Obstruction.walk_low_le_one`. No assertion is made that arbitrary
raw states are reachable.

## Proof mechanism

Every transition reading 18 sets the low carry to 1 when the previous low
carry is at most 1. It also sets `started = true` and determines the delay
from its target high carry. Since the walk is nonempty and closed, these
properties hold at its initial state. The first transition requires the
initial high carry to be 1. Therefore the initial state is stable.

On a walk reading only 18 and ending with high carry 1, every selected high
carry must be 1: if a following transition exists, that transition requires
its source high carry to be 1; at the final position this follows from the
endpoint. Starting at a stable state, each transition is consequently the
same self-loop and emits 18. This proves the exact output and carry lists.

## Significance and scope

The earlier `valid18_false` result ruled out all instances of the existing
single-state uniform-strip witness schema. This result also rules out
escaping that obstruction merely by replacing the self-loop with a longer
periodic transducer pump reading only 18: such a pump is already stationary
and has exactly the same all-18 output.

This is a statement about the transducer's pump cycles, not a statement that
letter 18 acts injectively in a hypothetical DFA. It neither decides P196
nor rules out an argument with a number of steps depending on the inserted
length or a materially different certificate method. Physical finite-run
persistence and width-shifting accounting are separate results and are not
reproved here.

## Verification

The new module `Letter18CycleObstruction.lean` imports the previously checked
`Letter18SchemaObstruction` object. It compiles under pinned Lean 4.19.0,
exits 0, and its new declarations pass same-object `lean4checker` replay.
All nine theorem endpoints were audited in `CyclesAudit.lean` and depend
only on `propext` and `Quot.sound`. The object digest is unchanged across
replay. No accepted dependency was replayed.

The exact commands, timings, source/object hashes, build result, checker
output, and axiom output are in `cycles.verification.json` and the
`cycles.*.log` files. One initial compile exposed three proof-script issues
(a redundant simplification, the explicit high-carry substitution, and
replicate-succ rewriting); these were repaired before the successful
recorded compile. No failed object is used as evidence.


# Shifted-strip width accounting

The original folded-transducer witness relation satisfies an exact width law.
For a strip `a`, define `boundaryWidth a` as twice its prefix and suffix
pair counts plus one if it has a center. `shift a r` absorbs `r` copies
of its repeated letter into the fixed prefix.

For every original witness `v`,

```text
legal (shift a r) (shift b s) v = true
  implies
boundaryWidth b + 2*s = boundaryWidth a + 2*r + v.flag.
```

The finite `ShiftedPath` relation uses only such original witnesses and
records the sum of their actual overflow flags. The same equality holds
for the whole path. In particular, a macrocycle returning to the exact
same prefix, suffix, and center cannot reduce its repeated-letter count.
If a path reduces `r` to `s`, its boundary width grows by exactly
`2*(r-s) + totalOverflow`.

This closes the proposed single-counter erosion continuation of the
letter-18 argument. It does not rule out a two-counter construction,
changing unbounded boundaries, injective letter-18 transitions, or a
Boolean certificate for actual decimal 196. It proves no eventual
palindrome claim and does not settle P196.

## Verification

`ErodingStripAccounting.lean` compiled with Lean 4.19.0, was replayed by
the existing official `lean4checker` executable on the exact resulting
object, and passed a separate imported audit of all ten public theorems.
Only `propext` and `Quot.sound` occur. Three principal public theorem
types were additionally checked by explicit imported ascriptions.

The first source had an incomplete case split in the zero-overflow
center-width calculation. Its source and original tool-returned error
are retained under `history/`; a split on the original center fixed it.
The final source also adds the finite-path theorem and its corollaries.
The failed source is outside every active build.

No accepted dependency was rebuilt or replayed. The existing project
object cache was read through `LEAN_PATH`; all outputs were written in
this isolated directory. The official checker help probe initially
failed because the pinned `lean` directory was absent from PATH; the
actual replay used the corrected explicit PATH and exited zero.

## Reuse instead of duplicate research

The prior project already contains full physical run-18 persistence and
ancestry extinction theorems. `DecimalSafeRuns.hasRun18_iter` preserves
at least `m` consecutive 18s from an initial run of `m+2*t` after `t`
actual steps. `RunAncestry.central_run_step` gives the exact three
central-run length changes. `RunAncestry.extinct_uniform` bounds the
life of one maximal ancestry by `4*length+1`; it allows later births.
Those existing results were read and reused conceptually, not reproved.

The same-boundary shrinking cycle fails before any numerical search:
it would decrease the complete decimal width. The new folded witness
accounting records the exact additional boundary growth needed for a
future successful multi-counter construction.


## Computational overlap

The77 finite records are not77 novel constraints. The bounded novelty audit found10 records sharing earlier inequalities,9 sharing earlier rejected words,and6 exact token occurrences; categories may overlap. See letter18_search/novelty-comparison.json. No arbitrary-length rejecting family was found.
