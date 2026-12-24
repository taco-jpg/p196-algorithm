# Outer-eleven same-word interface: excluded draft

Status: SOURCE_ONLY_UNCOMPILED. No strict Lean compilation, official object replay, or imported endpoint audit has run for this source. The file is excluded from the active Lean tree. This checkpoint creates an unreferenced Git commit; it does not move a branch, update main, register a target, or activate a workflow.

## Exact scope

Authoring assignment: researcher92 actual-word binding, coordinated with researcher95's separate scalar classification. The draft's only import is the already accepted P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix. That import supplies the original PrefixObstruction 和 Foundation APIs. No alternate source copies or additional dependencies are introduced.

Source: OuterElevenSupport.lean.txt
Source Git blob: 7cb3730456e0ad0d14dadddc55e7adc645a49582
Parent: d4982b5b054caa0bbbe40864c5596a0e57d27648
Namespace: P196.Actual196NongrowthAdjacency.OuterElevenSupport
Public endpoints: outer_chain, second_column_data

T U L = nextColumns U L.
R U L = nextColumns (T U L) L.
Q U L = nextColumns (R U L) L.

Both endpoints assume Admissible L U, 3 <= L, the three literal terminal carries of U/T/R are zero, 和 Q U L 0 = 11. No earlier predecessor of U, numeric orbit membership, later palindrome, or bound on Q's second coefficient is assumed.

outer_chain concludes:
- U0=1, T0=2, R0=5;
- actual low carries at column1 of U/T/R all equal0;
- actual reflected carries at L-1 of U/T/R equal0,1,1 respectively.

second_column_data sets a=U1, b=T1, c=R1, z=Q1, with h/k/j the ACTUAL carries of U/T/R at L-2. It concludes a,b,c<=18, h,k,j<=1, 和 all six literal equations:
(a+h)/10=0; b=a%10+(a+h)%10;
(b+k)/10=1; c=b%10+(b+k)%10;
(c+j)/10=1; z=c%10+(c+j)%10.

## Proof dependencies 和 validation boundary

Admissibility is transported by NormalizationBridge.admissible_next without selecting another row. The first two outer inverse slots instantiate folded_carry_transition 和 next_column_no_overflow. The final outer slot reuses DecimalPrefixObstruction.even_no_overflow_inverse with output2. The second-column interface instantiates folded_carry_transition 和 folded_emission_no_overflow at physical column1. Original carry_bounded supplies all reflected-carry bounds.

No scalar support classification, new census, canonical/orbit adapter, or global branch exclusion is supplied here. Researcher95 retains the scalar classification. Composition with the accepted f9 bound requires a genuine predecessor of U; this draft does not manufacture one. For a global first-hit k3 application, preceding three nongrowth carries remain separate proof obligations.

Static preparation checked the sole import, two public endpoint names, exact hypotheses, retained row identities, 和 absence of proof placeholders/custom axioms. These source checks are not Lean acceptance. The next native gate must compile this exact source, replay its actual produced object, 和 audit both imported endpoints before any established-result claim.
