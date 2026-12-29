# Interior obstructions for decimal 196

This inactive checkpoint extends main 24312e308a8bac32b6d3105f1531c98e688690c3. P196 is open.

## Growing predecessor

`InteriorTrace` proves that for an admissible symmetric row r of width W with final carry one and q its complete actual output of width W+1, the following factors cannot occur wholly in columns below W, at any offset.

* `growing_no_15915` rules out 15, 9, 15.
* `growing_no_0515_nines_15` rules out 0, 5, 15, followed by an arbitrary number k ≥ 0 of nines and a final 15. The intermediate theorem `growing_locked` identifies the low carry, reflected carry and delayed digit as 0, 1, 0 after the first three symbols and after each successive 9.

All statements use namespace `P196.Direct196Overflow.Interior`. The state relation comes from the original decimal equations in Foundation. The sole external import is [CarryPartition](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry), with object SHA256 `2b7e33dc2cb2161ffb78927914325275522ee6bd2908d46a08a092a4a984e8a3`. Its Foundation object has SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`.

## Verification

Restore the .lean.txt files outside the active build by dropping the final .txt. With the donor modules available under P196 at the Lean import root, use Lean 4.19.0 and official lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f.

```
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/Direct196Overflow/InteriorTrace.olean P196/Direct196Overflow/InteriorTrace.lean
lean4checker P196.Direct196Overflow.InteriorTrace
lean -D Elab.async=false -D warningAsError=true -j1 InteriorTraceAudit.lean
```

The three commands exited zero in 8.294, 5.523 and 1.096 seconds. The first two logs were empty. The unchanged object SHA256 was `944888b14eb90d02b7ecac69337ee744aeec8e479b97ab5f3f4b8e1a935a8033`. The audit log is below.

```
'P196.Direct196Overflow.Interior.growing_edge' depends on axioms: [propext, Quot.sound]
'P196.Direct196Overflow.Interior.growing_no_15915' depends on axioms: [propext, Classical.choice, Quot.sound]
'P196.Direct196Overflow.Interior.growing_locked' depends on axioms: [propext, Classical.choice, Quot.sound]
'P196.Direct196Overflow.Interior.growing_no_0515_nines_15' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Unfinished work

The source in `pending` studies the complementary nongrowing predecessor using [BinaryCode](https://github.com/taco-jpg/p196-algorithm/commit/6841863081ef26ca2a00bcbd75fe730a79d83881). It has no proof credit in this snapshot. The combined both-width exclusion, the ordinary 196 bridge, original object packaging, diagnostics and repository integration checks are pending. This checkpoint supplies no all-time certificate.
