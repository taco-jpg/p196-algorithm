# Double-growth physical geometry and residual exclusion

Status: SOURCE_ONLY_NATIVE_PENDING. This packet contains ordinary Lean source and exact source/API checks. It contains no native result, accepted-proof execution, or new finite enumeration.

## Sources and scope

- Geometry: feb16ddf6b8e450faddb664f55e033895ee58117.
- Physical exclusion: 91af757d7d369c413fa7dfe091aca3320a09ce5d.
- Frozen twelve-field definitions: 45c159a8ba589cd33cc190df31feac3c5fb4277d.
- Imported finite certificate: b45151f75c59cdb8b591e70616d9cb2ed7b6f3f5.

The five SAME supplied rows are r, q, a, b, p at widths L, L+1, L+2, L+2, L+2. Their clocks are G/G/NG/NG/NG. Every admissibility and all four complete finite joins remain explicit.

The physical endpoint has 28 explicit arguments. It requires 5 <= j and j+6 < L, outer heads 9/10/1/2/4, p 1 = 9, output head 9/9/10, every output nine at 3 <= i < j, and the correlated seven-column tail 4/17/16/5/9/13/2. It concludes False. No equation relating L to j, centre meeting, parity hypothesis, time bound, canonical history, or original196 occurrence is added.

## Actual column and state interfaces

The public 21-argument actual_double_columns theorem identifies doubleQ, doubleA, doubleB, doubleP with q i, a i, b i, p i. Both growing emissions use the ordinary public growing_interior_emission theorem from source 5eb75bbe2670f295cb76794dee91ab509b3e4e88. The r emission retains r(i-1) and carry r(L-i); the q emission separately retains q(i-1) and carry q((L+1)-i). These are the current reflected cuts, not the next reflected cuts.

The following a/b/p nongrowing emissions all use width L+2. Their next reflected cut is ((L+2)-(i+1)); the source normalizes width-1-i to this exact expression before using Foundation folded emission and carry transitions.

The full 23-argument actual_double_cell_and_next theorem supplies all twelve ValidDoubleCell conjuncts and the exact nextDouble = actualDouble(i+1) equality. The five reflected-carry bounds come from the matching admissible row; the five high transitions come from the matching folded_carry_transition. The successor equality advances both stored previous coefficients to r i and q i and uses the actual low-carry recurrence.

All frozen definitions, structure fields, decidability instance, and initialTwo are byte-exact. The only model-file edits are one ordinary direct import and the appended proof block.

## Initial state

The full 26-argument actual_double_initial theorem retains all five rows, admissibilities, clocks, four joins, and six outer facts. It proves membership in the exact two frozen states.

The r terminal equation is 1=(9+rHigh)/10 with rHigh<=1, so rHigh=1. The a/b/p nongrowing outer emissions are respectively 2=1+(1+aHigh)%10, 4=2+(2+bHigh)%10, and 9=4+(4+pHigh)%10; their bounded actual high bits are 0/0/1. The low bits are 0/1/0/0/0 from the five outer heads. Only qHigh=carry q L remains free, with its actual bound giving the two literal alternatives. No small-width case is discarded; the initial theorem uses the positive width supplied by Admissible.

## Composition with the existing finite certificate

The physical proof calls double_growth_residual_finite_certificate exactly once. It supplies actual ValidDoubleCell and actual next-state identities to checked_transfer.

1. Actual initialTwo membership gives cut1 membership.
2. At column 1, actual_double_columns and p1=9 discharge exactly prefixOne. There is no extra q/a/b filter.
3. Columns 2, 3 and 4 use output 10, 9 and 9 with keepAll. The bound j>=5 provides the two nine-strip facts and allows the j=5 boundary.
4. The existing inclusion puts cut5 into stableNine. An induction over n+5 advances through precisely the given nine strip to j.
5. Seven keepAll transitions transport the actual states through the exact correlated tail. The last transition is afterTail6 to StateTree.empty at output2.
6. Empty-tree membership reduces to false=true.

The finite result already has an empty last successor set without a centre filter. This packet does not replay or recompute its tables. The quoted state counts belong to the parent finite API, not a new measurement.

## Exact checks and limitations

The 40-check author record is fe742ed06e813c91dcdb9a04f89829110da8a318. It checks complete Git identities/readbacks, both geometry transformation directions, all frozen definitions, every full source/API/audit header and argument order, the ordinary import surface, the twelve-field actual cuts, and exact finite consumer interfaces. The reversible record is 971c3338b091e8d6380cf2abd903f9c259bf3653; it contains both geometry edits and complete creation inverses for the physical source and all full API/audit/type files.

These are static source and mathematical interface checks. Lean elaboration, kernel checking and imported axiom audits remain pending. Dependency 5eb75 and the new finite certificate are pinned without claiming completed acceptance. The complementary rNG history is outside this theorem, and no unconditional actual196 or whole surviving-branch conclusion is asserted.
