# Outer-eleven same-word interface: excluded draft

Status: SOURCE_ONLY_UNCOMPILED. No strict Lean compilation, official object replay, or imported endpoint audit has run for this source. The file is excluded from the active Lean tree. This checkpoint creates an unreferenced Git commit; it does not move a branch, update main, register a target, or activate a workflow.

## Exact scope

Authoring assignment: researcher92 actual-word binding, coordinated with researcher95's separate scalar classification. The draft's only import is the already accepted P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix. That import supplies the original PrefixObstruction 和 Foundation APIs. No alternate source copies or additional dependencies are introduced.

Source: OuterElevenSupport.lean.txt
Source Git blob: 43ff575884599b80f003ea4a2bb0412d2df5c6fd
Parent: ac35620ff49172164655427a4042c9ef5fc7f0c2
Initial physical draft: 54cfa8e8ced9beb316e68884d28472bd798aca30
Native process count for this physical source: 0
Namespace: P196.Actual196NongrowthAdjacency.OuterElevenSupport
Public endpoints: outer_chain, second_column_data, third_column_data, fourteen_fourth_small

T U L = nextColumns U L.
R U L = nextColumns (T U L) L.
Q U L = nextColumns (R U L) L.

The first three endpoints assume Admissible L U, 3 <= L, the three literal terminal carries of U/T/R are zero, 和 Q U L 0 = 11. No earlier predecessor of U, numeric orbit membership, later palindrome, or bound on Q's second coefficient is assumed.

outer_chain concludes:
- U0=1, T0=2, R0=5;
- actual low carries at column1 of U/T/R all equal0;
- actual reflected carries at L-1 of U/T/R equal0,1,1 respectively.

second_column_data sets a=U1, b=T1, c=R1, z=Q1, with h/k/j the ACTUAL carries of U/T/R at L-2. It concludes a,b,c<=18, h,k,j<=1, 和 all six literal equations:
(a+h)/10=0; b=a%10+(a+h)%10;
(b+k)/10=1; c=b%10+(b+k)%10;
(c+j)/10=1; z=c%10+(c+j)%10.

third_column_data sets x=U2, y=T2, v=R2, w=Q2. It retains the same a/b/c 和 h/k/j from second_column_data; hn/kn/jn are the ACTUAL carries of U/T/R at L-3. Its conclusions are x,y,v<=18, hn,kn,jn<=1, 和:
h=(x+hn)/10; y=(x+a/10)%10+(x+hn)%10;
k=(y+kn)/10; v=(y+b/10)%10+(y+kn)%10;
j=(v+jn)/10; w=(v+c/10)%10+(v+jn)%10.
At L=3, the actual reflected interior position L-3 is zero. These same functions retain center/reflection overlaps; no width>=4 assumption or independent carry witnesses are introduced.

The first three endpoint statements 和 proof bodies remain byte-identical to ac35620ff49172164655427a4042c9ef5fc7f0c2. This continuation changes only this physical source 和 its scope metadata. The separately saved third-column computation, its note, 和 its status are unchanged.

fourteen_fourth_small retains the same U/T/R/Q assumptions, strengthens the explicit width premise to 4<=L, 和 additionally assumes U1=9, U2=7, carry U (L-3)=0, carry (T U L) (L-3)=0. It concludes U3<=4.

Its proof obtains the actual low carry at1 from outer_chain, derives the low carries at2 和3 as zero, then instantiates the U/T reflected transitions at physical column3. The actual U emission remains attached to the same T row. The zero quotient constraints 和 this emission imply U3<=4 using natural-number arithmetic. The width-four reflected overlap is retained. No scalar classification or predecessor197 inverse is added; the latter remains researchers91/4's separate scope.

## Proof dependencies 和 validation boundary

Admissibility is transported by NormalizationBridge.admissible_next without selecting another row. The first two outer inverse slots instantiate folded_carry_transition 和 next_column_no_overflow. The final outer slot reuses DecimalPrefixObstruction.even_no_overflow_inverse with output2. The second-column interface instantiates folded_carry_transition 和 folded_emission_no_overflow at physical column1. The third-column interface derives each actual low carry at2 from the retained low carry0 at1, then instantiates those same accepted APIs at physical column2. Original carry_bounded supplies all reflected-carry bounds.

No scalar support classification, new census, canonical/orbit adapter, or global branch exclusion is supplied here. Researcher95 retains the scalar classification. Composition with the accepted f9 bound requires a genuine predecessor of U; this draft does not manufacture one. For a global first-hit k3 application, preceding three nongrowth carries remain separate proof obligations.

Static preparation checked the sole import, four public endpoint names, exact hypotheses, retained row identities, 和 absence of proof placeholders/custom axioms. These source checks are not Lean acceptance. The next native gate must compile this exact source, replay its actual produced object, 和 audit all four imported endpoints before any established-result claim.
