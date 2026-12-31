# SAME initial fourth coefficient 4 exclusion

Status: SOURCE_ONLY_UNCOMPILED. No native, provider, host, control, finite-search, or projection execution.

## Exact public consequence

```lean
theorem supplied_two_twelve_nine_not_four
    (k H : Nat) (a : Nat → Nat)
    (hOld : GenuineTwoTwelveNineIndexFour k H a) :
    GenuineTwoTwelveNineIndexFour k H a ∧ columnSum a H 3 ≠ 4
```

The first returned conjunct is the entire existing result, supplied by the literal proof step
`refine ⟨hOld, ?_⟩`. The new proof destructures its existing c/K, v/J, w/N, p/LP.
It neither chooses replacement witnesses nor requests a new predecessor. The older R/S/T records remain retained in hOld; this shorter contradiction does not use them.

## Source binding

Write A=columnSum a H, C=columnSum c K, V=columnSum v J, W=columnSum w N,
P=columnSum p LP. Every beta uses that row's own width.
The actual maps are P -> W growing (LP+1=N), W -> V nongrowing (N=J),
V -> C growing (J+1=K). The retained P clock is (((k-1)-1)-1)-1 >= 100.
The accepted numeric width theorem plus canonical-width uniqueness supplies LP>=5;
the three literal width equalities supply the other index4 rooms.

The retained incoming predicates supply, from A3=4:
C3=12, betaC4=0, V3=2, W3=11, betaW4=0.
They also supply cW3=0, cV3=1, betaV3=0; therefore cW4=1, cV4=0.
No following band, extra carry, or P2 choice is assumed.

## Complete P -> W restriction

The existing W3=11 clause supplies either
P3=9, cP4=betaP3=betaP4=0,
or P3=18, cP4=betaP3=1. This clause covers both existing P2 values.

At index4 the true equations are:
- W4 + 10*(cP5+betaP3) = P4+P3+cP4+betaP4.
- cP5 = (P4+cP4)/10.
- betaP4 = (P4+betaP5)/10.
- betaW4 = (W4+betaW5)/10 = 0.

With P4<=18 and betaP5,betaW5<=1, the full correlated outcomes are:

| P3 | P4 | cP4 | cP5 | betaP3 | betaP4 | betaP5 | W4 |
|---|---|---|---|---|---|---|---|
| 9 | 0 | 0 | 0 | 0 | 0 | either bit | 9 |
| 18 | 0 | 1 | 0 | 1 | 0 | either bit | 9 |
| 18 | 9 | 1 | 1 | 1 | 0 | 0 | 8 |
| 18 | 9 | 1 | 1 | 1 | 1 | 1 | 9 |

The final row was absent from Root's provisional table. It is the explicit fourth
disjunct of GrowingElevenLowCases. The correction concerns an unverified proposal,
not a native failure. Every W4=9 row forces betaW5=0; W4=8 retains both betaW5 bits.

## W -> V -> C contradiction

The three actual forward/reflected identities reduce to:
- V4 + 10*cW5 = 2*W4 + 1 + betaW5, cW5=(W4+1)/10.
- betaV4=(V4+betaV5)/10, cV5=V4/10.
- C4 + 10*cV5 = V4+2+betaV4.
- (C4+betaC5)/10=0.

For W4=9: betaW5=0, V4=9, cV5=0, hence C4=11+betaV4>=11.
For W4=8: V4=17+betaW5, betaV4=cV5=1, hence C4=10+betaW5>=10.
The final reflected identity forces C4<=9. Both outputs are impossible.
This proof is symbolic; no bounded computation is used.

## Original13 scope

The unchanged a684 Original13 supplier has the exact thirteen parameters retained in
the premise map. Its E1=0 units-two branch supplies the SAME a/H with A3 in {4,5,6,9}.
The existing genuine-history chain supplies the index4 parent at k=t-6; the new theorem
removes A3=4 from that supplied parent. Thus the applicable remaining initial set is
{5,6,9}. This is an implication of the existing source chain, not a new full13 wrapper
or a native result. The whole original first-hit result remains with its caller.

The a3=5/6 P2=11 correlations from 82cf remain available; their P2=2 alternatives,
both a3=9 continuations, and the separate E1=1 arm remain open. No entire B/G/E row
or first-palindrome obligation is declared closed solely by this increment.

## Reuse and verification boundary

The three Foundation transport wrappers, actual_width_five, and
initial_four_five_six_transport are copied literally from the immediate parent,
because they are private there. Their public primitive owner headers are preserved.
No imported private declaration is called.

The raw module imports only the already accepted Foundation. The attachment imports
the unchanged index4 parent plus the new raw core. All new declarations, imported
full propositions, definition-body equivalence, and axiom queries are in the full4/48
audit. No query was executed. Parent source review does not confer compiler acceptance.
