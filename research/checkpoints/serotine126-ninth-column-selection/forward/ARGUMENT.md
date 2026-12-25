# SAME-history forward initial ninth-column support

## Public result

The new module `OuterElevenNineNineNineNinthProfile` exports `nine_step_nine_nine_eighteen_initial_ninth_support`. Its original eleven-caller block is byte-identical to the reviewed eighth-column provider. The four conclusion-side guards remain:

```text
s5 = 1
row6 coefficient4 = 18
s6 = 9
s7 = 9.
```

There is no premise about s8. The conclusion is

```text
(s8 = 9 or 14 or 16 or 17 or 18)
and (s8 = 16 implies carry s (L - 9) = 1)
and (s8 ≤ 11 implies s8 = 9).
```

The exact source/audit pair is `8d8c83cd447bf37bd114cf89974f2944d4365fec`. Both complete readbacks match. This new theorem is source-only, with independent review 和 native verification pending.

## Accepted 和 source-reviewed inputs

The direct provider is the unchanged paired eighth profile f3786cde, with genuine independent review 64f4ca8e. That review checks the actual changing-width row3 growing-port application, all original caller types, 和 the terminal eighth-column deduction. Its mathematical source remains native pending.

The wrapper also uses the already accepted six_step_third_alignment on the SAME first-six-clock restriction to derive s2=9. It supplies no new third premise. Qualified iterPairs_admissible 和 the unchanged symbolic width-monotonicity helper give actual row admissibility 和 widths.

The genuine eighth profile supplies 9≤L, so every index8 used below is strictly inside its actual row width. No additional width premise appears in the public statement.

## Coordinates 和 inherited joint cut

Write

```text
Rk = (iterPairs s L k).2
Wk = (iterPairs s L k).1
Vk = Rk 7
Gk = carry Rk (Wk - 8)
Xk = Rk 8
Hk = carry Rk (Wk - 9).
```

The new opaque-row core receives the actual R/W sequence 和 its symbolic successor equality. It uses the following existing eighth-profile facts:

```text
V0 = V1 = V2 = V3 = 9
G0 = G1 = 1, G2 = 0
V4 = 16 + G3
V5 = 13 + 2*G3 + G4
G4 = 1 implies G5 = 1 and G6 = 1.
```

The last implication is a joint terminal consequence. It retains the SAME G5/G6 cuts that occur in the new ninth recurrence. Replacing these by independent bits would lose the contradictions below.

For every actual row the ninth high cut is

```text
(Xk + Hk) / 10 = Gk.
```

All Hk 和 Gk are bounded by 1 using carry_bounded on that row.

## Derived low cuts 和 ninth recurrence

The initial exact prefix [7,4,9,9,9,1,9,9] gives low carry at index8 equal to zero. The actual initial nongrowing edge gives row1 sixth3 和 seventh9, hence its low8 is also zero.

At row2, V2=V3=9 和 G2=0 in the nongrowing eighth emission force low7=1, hence low8=1. At row3, V3=9 和 V4≥16 in the growing eighth emission force low7=0: low7=1 would make the first remainder zero 和 the whole output at most9. Thus low8=0.

V4 和 V5 are between10 and18, so the actual low8 at rows4 and5 equals1. The six derived low8 values are exactly

```text
0, 0, 1, 0, 1, 1.
```

Using the SAME original whole-row clock yields

```text
X1 = X0 % 10 + (X0 + H0) % 10
X2 = X1 % 10
X3 = (X2 + 1) % 10 + (X2 + H2) % 10
X4 = X3 % 10 + (9 + G3) % 10
X5 = (X4 + 1) % 10 + (X4 + H4) % 10
X6 = (X5 + 1) % 10 + (X5 + H5) % 10.
```

No emission/cut is taken from a separate history.

## Excluding the small second-row values

If X2≤1, the row2 nongrowing formula gives 1≤X3≤4. Its actual high cut forces G3=0, so the row3 growing formula gives 10≤X4≤13. Thus G4=1, 和 the inherited joint consequence gives G5=1. But the next nongrowing emission gives X5≤8, forcing G5=0 through its actual cut. This is a contradiction.

If X2=2, the same formulas give 5≤X3≤6 and14≤X4≤15. Again G4=1, now giving both G5=1 andG6=1. The row4 formula bounds X5 by12. Its high cut G5=1 和 the row5 formula give X6≤6, forcing G6=0. This is a contradiction.

Each interval argument is a small symbolic arithmetic lemma. The opaque-row core performs no omega invocation 和 contains no iterPairs expression.

## Initial selection

The first two actual high cuts G0=G1=1, the initial nongrowing formula 和 X0≤18 give either X0=9 or X0≥14.

If X0=15, then X1 is10 or11 和 X2≤1, already impossible. If X0=16 和 H0=0, then X1=12 和 X2=2, also impossible. Therefore

```text
X0 belongs to {9,14,16,17,18};
X0=16 implies H0=1.
```

The final implication X0≤11→X0=9 is a direct consequence of this support. Its bound is a conclusion-side guard for a separate exact incoming supplier. The public caller block is unchanged.

## Source organization 和 scope

The new module copies six small structural helpers verbatim from the reviewed eighth provider, then adds sixteen scalar helpers, one opaque-row core, 和 one public wrapper. SOURCE_REUSE.json retains all exact copied bodies 和 pins. API_BINDINGS.json supplies the complete 864-byte public/audit type, original648-byte caller block, 和 all provider argument maps.

The author executed 44 static source/API/reuse checks. No Lean command, transition enumeration, original log/artifact request, binary payload read, or accepted-proof replay occurred. No timing/performance or native acceptance is inferred from proof organization.

The incoming companion is a distinct actual-ancestry bound. Their later SAME-canonical-row composition belongs to root. Neither packet asserts that this selected lane exhausts the actual196 problem, or that a relaxed local trace is realizable.
