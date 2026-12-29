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
