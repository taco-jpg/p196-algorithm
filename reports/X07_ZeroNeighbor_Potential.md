# X07 regular-family return restrictions

## Accepted ordinary theorems

Write N_r=11*10^r*(10^(r+2)-1), and let T be ordinary decimal reverse-and-add. For every r>=20, m>=1 and s>=2,

    T^m(N_r)=N_s  implies  41*r+63<=34*s and 6*r+14<=5*s.

Both statements are Lean-verified at source64b57db9a617c6cace1893ff794fb2e8f0e09a1a. Their public endpoints are integer_return_front_pair_charge in FrontPairReturn.lean and integer_return_two_predecessor_charge in TwoPredecessorCharge.lean, under namespace X07AdaptiveZeros. The respective fixed-shift corollaries exclude N_(r+c) whenever34*c<7*r+63 or5*c<r+14. Larger parameters remain possible; neither inequality supplies an infinite palindrome-free orbit.

The complete selected-project verification is run51540740173, job159288811870:46 builds,46 fresh official lean4checker replays,223 endpoint audits, source rulesPASS,errors=[]. The only permitted foundational axioms are propext, Classical.choice and Quot.sound. VERIFIED46_INTAKE.json and verification/github_51540740173.json provide exact source hashes and endpoint evidence. This is the selected X07 gate, not a whole-repository replay. Main integration remains separately owned by f86.

## Why the two-neighbor bound is an actual orbit theorem

The established canonical phase16 word has width2r+10 and zero interval[8,r). Local/Trajectory track its descendant using the complete word's actual carries. FrontPairActual retains the nearest two outside coefficients on each side and uses their computed deeper input. It does not choose a separate carry schedule for an ordinary trajectory.

The finite potential H(a,p,f), with0<=H<=28, satisfies

    7*E + H(next) <= H + 17*g,
    E = 2*(1-g)*entry + g.

Here a is the outer paired coefficient, p/f the nearest/farther front coefficients, and g the actual overflow. Both phase16 initial H values are0. All25992 finite edge inequalities are proved by ordinary Lean kernel reduction. The external optimization only suggested integer data.

With S the sum of the two H values while the gap is nonempty, and S=0 once it is empty, the actual total inequality is

    14*ell_old + S_next <= 14*ell_next + S_old + 34*g.

Singleton preservation has its own physical adapter. Singleton consumption uses the proved implication entry=1 and g=0 => H>=14. Thus the span-two formulas are not incorrectly applied to a consumed singleton, and the clipped law remains valid after extinction. Telescoping yields

    14*ell_0 + S_t + 34*L_0 <= 14*ell_t + S_0 + 34*L_t.

Every actual immediate predecessor of N_s has width2s+3 and strictly positive paired coefficients. Hence the tracked zero gap is empty one step before the target. Substitute ell_0=r-8,S_0=0,L_0=2r+10,ell_t=S_t=0,L_t=2s+3 to obtain41r+63<=34s. The existing early phase table excludes times1 through15; the initial gap excludes time16.

## Two-step positivity and its sharp depth limit

RegularPredecessorShape identifies the entire immediate-predecessor paired word:

    [10,9] ++ 9^(s-2) ++ [8,18,8] ++ 9^(s-2) ++ [9,10].

This reuses the existing symmetric-value injectivity and published row normalization. Individual predecessor digits need not be unique. The accepted TwoPredecessorOverflow and TwoPredecessor results prove that every actual two-step predecessor also has strictly positive paired coefficients. The physical outer inverse leaves prefixes(5,4) at width2s+3 or(9,9) at width2s+2. The established two-column potential has respective values16 and12. Applying its old4/10 total budget two steps before the target gives24r+53<=20s or24r+55<=20s, each implying6r+14<=5s by integrality.

This positivity cannot be extended to three steps. BackwardZeroWitness provides the exact ordinary chain

    9099999999999090909090909099909090909090909090909090909
    ->18190909090908181818181818199818181818181819090909090818
    ->100000000000000000000000000098999999999999999999999999999
    ->1099999999999999999999999999989000000000000000000000000000=N_27.

The first number has canonical width55 and paired coefficient0 at index1. Every antecedent shown before N27 is nonpalindromic and divisible99. All digit lists, paired rows, arithmetic steps and divisibility claims are checked in Lean. The endpoint not_nonpal_multiple99_backward_positive negates that proposed general invariant. No N_r starting point or196 orbit membership is asserted.

## Current additional mathematical sources

TwoPredecessorShape sharpens the overflow branch to the complete paired word9^s[18,18]9^s. TwoPredecessorLanguage binds the nongrowth branch to the existing N152 neutral Route grammar, with prefix[5,4], route endpoints1->1 or1->2, and the corresponding central patch[14,8,14] or[13,18,13]. These are new actual necessary-shape statements awaiting their next gate; a complete-word converse is separate work. Existing neutral-cell classification and route semantics are imported directly.

The accepted two-cell finite relaxation has a27-edge cycle with totalE17,g7, forcing17*w<=7*A for every signed potential valid on that entire relaxation. FrontPairActualEntry now retains the genuine first phase16 inputs(1,1,1), then finds a shared-clock relaxed route to that cycle. Subsequent binary ports are not asserted physically realized.

The new FrontTriple model retains one more outside coefficient. Its finite cycle proof excludes even a single traversal of the named17/7 cycle: the critical erasure resets the third coefficient to16; the next updates put it in[12,13], then[4,7], then[13,16]. The next prescribed input0 contradicts its carry. FrontTripleActual connects the model to actual complete-word normalization for source gaps of span at least2. The53-module gate failed on a missing existing dependency and rootModel normalization; corrected sources are in the67-module gate.

The full third-cell extension was also computed:123462 states,493848 edges,288287 tight edges relative to the accepted two-cell potential. The tight graph is acyclic and its maximum path length is33. Code, exact rank vector, compressed data and source pins are saved. This is computational evidence until its finite certificate is accepted; a stronger rational potential and total actual consumer are being developed separately.

## Relation to P196 and reused work

These restrictions concern possible regular-family renewals and invalid proof shortcuts. They do not give unrestricted regular-family nonreturn, a compatible repeatable guard, or a complete infinite safe decimal orbit. The literal196 orbit is not identified with the regular family. The actual N20 time39 zero-free row remains a checked obstruction to relying on a permanent zero band.

A new separated-packet proof would duplicate DecimalProfile.phi_separated, isolated_decomposition, and NumericBridge.iter_embed. Those results already supply actual overflow-coupled evolution while sufficient separation remains. A collision-inclusive invariant for the complete phase16 outer/central profile is still absent from this work. Historical weaker bounds, failed source attempts and their review scopes remain available in Git rather than being relabeled as current verification.


## Exact three-cell coefficient and ordinary consumer (pending gate)

The full three-cell graph admits a natural potential H in{0,2,4,6,8,10,12} with3*E+H(next)<=H+7*g. Every493848edge and30870singleton charge seed was independently checked. Both actual phase16 initial values are0. A22-edge cycle has totalE14,g6; the pending FrontTripleOptimal certificate gives the matching lower bound7*w<=3*A for any signed potential valid on all admitted edges.

The complete table is saved as compressed uint64 data and a separately decoded dictionary. Exact natural-number packing uses bases7,512,256,16. Six bounded ordinary-kernel proof modules cover all18 outer values and all19^3 front triples with both control bits. No unsafe evaluation or external assertion is used as a proof.

The source-complete actual consumer uses6*ell_old+liveH_next<=6*ell_next+liveH_old+14*g, with separate physical maps for span-two sources and surviving singletons. Consumed singletons use their old potential; empty gaps clip to0. At the actual regular target predecessor, substitution gives34r+92<=28s+42, hence candidate17r+25<=14s. Endpoint: X07AdaptiveZeros.integer_return_front_triple_charge; fixed-shift corollary14c<3r+25. Full acceptance is pending the current67-module gate.

The source checkpoint also imports the prior NeutralRunInverse module unchanged, with32 attributed dependency endpoints and a precise origin manifest. The new mathematical contribution is its actual regular-predecessor application, not the existing neutral grammar. P196 remains unresolved.


## Current fourth-cell obstruction 和 inverse converse

## New inverse converse
TwoPredecessorConverseba00e242, from staged3bd8913a, retains every Route1 U(1+e),e<=1. Its full symmetric paired word is[5,4]++U++[14-e,8+10e,14-e]++reverse(U)++[4,5]. It has a positive canonical realization; every realization reachesN_(|U|+2) in two ordinary steps. Complete scans, centre, final carry 和 digit recovery are retained. Four endpoints pending.

## Fourth coefficient
FrontFourCyclea28d8359, stageda32936f3, excludes the named22-edge critical cycle: its first edge forces fourth coefficient17; the second requires inlet0. The direct actual normalization lemma needs no zero-band premise. Source review passed; eight endpoints pending compilation/replay.

The exact3cell tight graph has two computed cyclic SCCs,18 和1743 states. Their4cell lifts still contain cycles. A different11-edge cycle hasG3/E7; FrontFourOptimald64ebc96 directly proves7*w<=3*A for every4cell potential of the stated form. Four endpoints pending. This prevents a stronger4cell coefficient; it is not an ordinary-orbit realization. Exhaustive SCC counts remain computational and are not premises of the Lean witness proof.

Actual code/data:front_tight_scc.js,front_three_tight_scc.json,front_four_tight_scc.json,generate_front_four_optimal.js. Full original3cell table/generator remain saved.

Root now investigates the actual second global outer coefficient coupled with the3cell tight graph, reusing outer_two_actual_transition. issue_frontier checks collision-inclusive Route invariants. No repeated4cell optimization. Local transport interrupted computations; no missing terminal receipt is labeledPASS. GitHub publication/hosted verification continued. Unrestricted regular reentry, a safe infinite decimal orbit 和 P196 remain unresolved.
