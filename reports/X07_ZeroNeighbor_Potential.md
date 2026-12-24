# X07 regular-family return constraints

## Established theorem

Let N_r=11*10^r*(10^(r+2)-1), and let T be ordinary decimal reverse-and-add. For natural r>=20, m>=1 and s>=2,

    T^m(N_r)=N_s implies 6*r+13<=5*s.

Consequently no positive-time return to N_(r+c) is possible when5*c<r+13. Public endpoints are X07AdaptiveZeros.integer_return_predecessor_charge and alltime_fixed_shift_predecessor_charge in lean/P196/X07AdaptiveZeros/PredecessorCharge.lean.

Larger targets remain possible. This is not unrestricted family nonreturn, palindrome avoidance, an existential closed decimal construction, or a result identifying an orbit of196.

## Verification and exact intake

Source commit00886692c97c16b1e305ec40735a494a4a2ade2b passed https://github.com/taco-jpg/p196-algorithm/actions/runs/51530843678, job159256552820:28 source builds,28 fresh official lean4checker replays,142 registered endpoint audits and source rules. No replay-cache skip was counted as a fresh replay; errors=[].

The repository verifier, source scanner, Lean4.19 toolchain and Lake inputs are unchanged from baselinef0226331937874c910faa84d6bf48c4f426e94a3. Permitted foundational axioms are propext, Classical.choice and Quot.sound. Scope is the selected X07 project, not a whole-repository replay. Main integration is separately owned by f86.

The full source-bound receipt is committed at calculation/x07_adaptive_collision/verification/github_51530843678.json. VERIFIED28_INTAKE.json records every selected source hash, kernel acceptance key and endpoint. Exact dependency artifact17745926981 has SHA25631ba09d7a24b2eca27981e592638f8c81aacc2d484bc8f3658acc1f9b2b1a295; verification artifact17744679328 has SHA2565e9cc21eefd3b15ba709a78dc620c2ee0efd1cf309777d804674b34ca0ef1a49.

## Generic actual predecessor result

X07AdaptiveZeros.regular_predecessor_model_positive proves that every canonical positive n with T(n)=N_s, s>=2, has actual overflow1, predecessor width2s+3, outside paired coefficient10, and strictly positive paired coefficients at all in-range positions. It reuses Agent105DecoderTarget9df76b.canonical_predecessor_payload and payload_congr; canonical width and inverse normalization are not reproved.

The zero units digit forces the positive bounded outer pair to equal10. Reflection forces overflow. Target digits at positions s through2s+1 are8or9; a zero old coefficient would emit only its binary incoming carry. Hence those predecessor coefficients are positive. Reflection covers the remaining internal indices, and admissibility covers the ends. The result concerns paired columns, not unique individual predecessor digits.

## Total live-gap accounting

The existing exact phase16 table has width L0=2r+10 and zero interval[8,r). Its adaptive descendant uses only actual complete-word carries. RunAncestry/AncestryExtinction already supply ancestry; Local/Trajectory specialize that framework to ordinary zero intervals.

The outside potential F(p) is0 at0,1;1 at2,3;2 at4,...,7;3 at8,...,18. For clamped interval length ell, the live potential S is the sum of both outside potentials when ell>0 and zero otherwise. The checked total step law is

    4*ell+S_next <= 4*ell_next+S+2+2*g.

Singleton consumption pays length1. The invalid two-cell emission identity is never applied to a doubly consumed singleton. Empty intervals remain empty.

A finite two-column outer potential P satisfies P(next)+1<=P+4*g. All684 finite edge inequalities are kernel-checked; actual_forwardPrefix and highDigits_segment identify the actual inner carry and both actual output columns. Its values are P(8,10)=7, P(1,0)=18 and P(10,9)=15.

With U=S+2P, the exact total trajectory inequality is

    4*ell0+U_t+10*L0 <= 4*ell_t+U0+10*L_t.

Initially ell0=r-8 and U0=17.

## Terminal predecessor charge

At a return after phase16, the immediate predecessor has no zero paired column. The existing canonical zero-gap representation therefore forces the tracked interval to be empty one step before the return.

The physical inverse of target prefix(1,0) forces predecessor prefix(10,9), inner carry0 and overflow1. Thus its width is2s+3 and U=30. Substitution gives

    4*(r-8)+30+10*(2*r+10) <= 17+10*(2*s+3),
    24*r+51 <= 20*s,
    6*r+13 <= 5*s.

The last line uses integrality. Times1,...,15 are excluded by the existing early phase table; time16 has its nonempty initial gap; every later time uses the actual predecessor. An independent source-hash-bound semantic review checks these cases and the fixed-shift corollary.

## Other verified results and method limits

The earlier reserve theorem3*h+38<=4*r excludes every natural regular target at time16+h. Intermediate quantitative bounds7*r+11<=6*s,6*r+8<=5*s,6*r+10<=5*s,6*r+11<=5*s and6*r+12<=5*s remain as verified source modules. The predecessor theorem supplies the strongest verified endpoint above.

JointCycle/JointCycleRepeat certify the3/4 time-rate obstruction in the independent-input scalar model. JointWidthCycle/JointWidthReachable give reachable relaxed traces with erasure12+10n and overflow6+4n, including reserve at every proper prefix. These are not ordinary trajectories.

OuterThreeCycle retains the coherent cycle[1,5,10]→[2,11,1]→[5,2,3]→[10,4,6]→[1,5,10], with deeper carries1,0,0,0 and one overflow. Any signed inequality H(next)+w<=H+A*g on all admitted prefix edges must have4*w<=A. No coherent ordinary lift is asserted.

ZeroFreeRow verifies61 positive paired columns in the actual N20 iterate39, excluding an all-time zero-column argument. ZeroFrontReview verifies19010→20101 as a counterexample to dropping the two-cell source-span guard in an outside-emission identity.

## Continuing work and remaining obligations

Four new source-complete modules are registered for a separate gate: exact folded predecessor shape via existing symmetric-value injectivity; the no-overflow branch of two-step predecessor positivity; reuse of existing width-three strong connectivity; and the actual phase16 three-column adapter. Their later verification status must be read independently of the verified28 package.

The two-neighbor boundary investigation retains actual carry propagation between adjacent outside cells. Its initial finite calculation rejects the old scalar extremal trace; that alone does not prove a better universal rate. A computed zero-slack graph is now being converted into an independently checkable potential certificate.

The source-level consumer audit found no further closure hypothesis discharged by the6/5 return bound alone. Actual entrance, compatible renewed guard, a parameter-uniform safe bridge and phasewise safety remain separate obligations. No such witness or P196 verdict is supplied here.


## Coherent two-neighbor continuation (source-complete, pending gate)

The scalar saturation history cannot retain its next outside coefficient: an erasing9-to1 step resets the farther coefficient to9; the next required zero incoming carry gives pair(2,18); that far18 forces carry1 and near5, excluding the proposed next near4. FrontPairCycle formalizes this short obstruction. The old scalar cycle remains valid only in its expressly independent-input relaxation.

Retaining the actual farther coefficient leads to6,498 outer/near/far states and25,992 binary-port edges. The exact integer candidate H in[0,28] obeys7*E+H(next)<=H+17*g, where E=2*(1-g)*entry+g. The full Lean table is in FrontPairPotential. A27-edge tight cycle has totalE17,g7, and FrontPairOptimal telescopes arbitrary signed potentials to17*w<=7*A. Thus17/7 is the proposed exact coefficient for this finite relaxation, not an ordinary-realization assertion. The independent zero-slack graph of the previous4/10 budget is also preserved: every tight path has at most32 edges.

FrontPairActual supplies the complete-word carry adapter for source gaps of length at least2. FrontPairSingleton extends only the surviving singleton case with actual zero entries. A consumed singleton is covered by the finite implication entry1 and outer<=9 => H>=14. Clipping the sum of two H values to0 on empty gaps gives the candidate total actual law14*gapLength_old+liveH_next<=14*gapLength_next+liveH_old+34*overflow. This remains valid after gap disappearance. FrontPairInitial identifies phase16 farther coefficients8 and13, and the initial summed H is24. Reusing the verified predecessor-positive theorem and exact predecessor width2s+3 gives the source-complete candidate **41r+51<=34s** for every positive ordinary regular-family return. Both this consumer and every newly registered module remain pending the current43-module gate. No larger-target nonreturn, seed196 bridge, all-time palindrome avoidance, or P196 verdict is claimed.

Every computational generator now resolves the Lean tree in both the isolated research layout and its committed calculation/x07_adaptive_collision location. Integer edge checks were rerun after that reproducibility fix. The LP is only a source of candidate integers; Lean uses ordinary kernel reduction and explicit theorem proofs.


## Refined pending45-module snapshot

The same7/17 finite model admits a separately audited natural-valued table with both initial potentials0 and consuming-boundary potential at least14. The revised ordinary candidate is41r+63<=34s. No Lean minimality theorem is claimed. The previous+51 source and reviews remain historical.

Two-step predecessor positivity now covers both actual overflow branches. Reusing the4/10 trajectory and actual prefixes(5,4)/(9,9), the new independent candidate is6r+14<=5s. The finite-certificate elaboration errors of43-source2bc64cd are repaired. All45 modules/207 endpoints remain pending the full gate.

A complete-carry backward calculation produced9099909→18199818→100098999→N_3, with zero paired columns at the first number. This is an actual integer witness, still awaiting its Lean certificate in this checkpoint. Its source is a palindrome. Neither two-step positivity nor a possible nonpalindromic-only extension is contradicted. Code, limits and observed rows are retained.


## Sharp limit of the backward-positivity shortcut

The s3 palindromic example has been strengthened to an actual large target: a55-digit nonpalindromic multiple99, with a zero paired column, reachesN27 in3ordinary additions. Every antecedent is nonpalindromic and divisible99. `BackwardZeroWitness.not_nonpal_multiple99_backward_positive` is the source-complete formal negation of that proposed general invariant. Exact digits, paired rows and all intermediate integers are retained in the Lean source and JSON. This does not place the witness on the196 orbit or within the initial regular family.

The46-module/223-endpoint gate also repairs the sole remaining45-source compiler error in the two-step induction base case. The prior43-module return proof compiled, but the combined run never reached fresh replay; full verification is still pending here. The new exact two-step shape/language drafts remain excluded from the registered scope until their own source gate is prepared.
