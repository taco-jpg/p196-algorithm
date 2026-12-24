# Conditional index-four restriction: g-to-e component

Status: two complete Lean proof sources are prepared in one module; no compilation, kernel replay, or imported endpoint audit has run. The actual positive-index-four conclusion remains pending the separately owned forward theorem 和 its accepted handoff. Frozen native004 is unchanged.

Every index is zero-based. Indices1,3,4 designate the second, fourth, fifth paired coefficients respectively.

## Completed source argument

For an admissible overflowing source q of width W≥5, suppose its emitted coefficients satisfy r0=1, r1=0, r3=0, r4=0. Accepted `OverflowEntryPrefix.overflow_one_zero_gap_source` forces q3=0. Apply accepted `RunBirths.Overflow.next_column_zero_iff` at index4. Its first alternative is q3=q4=0; each other alternative requires q3=9 or q3=10. Thus q4=0. The only carries used by the classification are the recursively computed carries of that same q.

For the actual selected `NongrowthRun t L 4 d e`, supplied canonical g,W at `orbit196(t-4)`, supplied carry1, 和 t≥110, the accepted canonical successor bridge identifies every emitted coefficient of g,W with the same e,L. The accepted numeric width bound plus canonical uniqueness gives W≥5; W+1=L ensures the inspected output indices are valid. Therefore e1=e3=e4=0 implies the SAME actual incoming g4=0.

## Exact remaining forward obligation

Researcher90 owns the forward classification for source prefix9,9,10,9. The only required corollary for the actual consumer is the following type, with the same source/carry throughout:

```lean
∀ (q : Nat → Nat) (U : Nat),
  Admissible U q → 5 ≤ U → carry q U = 1 →
  q 0 = 9 → q 1 = 9 → q 2 = 10 → q 3 = 9 →
  nextColumns q U 3 = 0 → 9 ≤ nextColumns q U 4
```

This type is an unresolved imported obligation, not an axiom or an asserted checked theorem. No duplicate proof of that forward classification is included.

## Actual consumer argument

Assume the selected actual e1=e3=0 和, for contradiction, e4=0. The completed source component gives the same g4=0. `FourZero13DoubleGrowth.actual196_four_run_zero13_double_growth` supplies canonical h,U at clock t−5, terminal carry1, source prefix9,9,10,9, U+1=W, 和 the complete emitted-column equality from h,U to that same g,W. Its a2bd8b3a source is in frozen native004 和 is still uncompiled at this preparation.

Accepted `FourEntryPrefix.actual196_four_run_zero_gap` gives g3=0. The complete h-to-g equality therefore supplies `nextColumns (columnSum h U) U 3=0`. The accepted numeric width bound applied to the actual canonical h gives U≥5. The pending researcher90 corollary gives `9≤nextColumns (columnSum h U) U 4`; the same complete equality transports this to `9≤columnSum g W 4`, contradicting g4=0. Consequently `0<columnSum e L 4`.

The intended consumer retains the original supplied t,L,d,e,g,W hypotheses. It needs no additional first-hit premise, unrelated word realization, guessed carries, or stronger conjecture. Its only outstanding proof input beyond the completed g-to-e source is the exact forwarded theorem above, plus completion of the separately scheduled a2 native gate. The consumer source will use the actual handed-off module/theorem identifiers; none are fabricated here.
