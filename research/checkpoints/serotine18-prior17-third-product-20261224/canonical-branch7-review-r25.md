# Independent source/API review: canonical bridge and branch7

Status: SOURCE_API_REVIEW_PASS. Native compile, SAME-object replay and imported audits remain pending. This review invokes no Lean compiler or checker and changes no mathematical source.

Reviewed source: PriorSeventeenThird.lean.txt, SHA256 6793772872f4ce8f96bc76f5812018b240a56cd839c61595d1144abd751781a0, 14422 bytes. Reviewed expanded audit: f464533beabe6f710a9c4e0791fd8c0625393389d91d7d11da0ad49f7aaf7ae8, 3698 bytes.

## Same-history branch7 cuts

The surviving provisional branch has original t1=3,t2=9, opposite cut c=1, r2=13, Q2=7, opposite r cut e=1, and S2=15. L>=3 comes from the original head theorem. L=3 contradicts original symmetry t0=t2 together with t0=14,t2=9, so the proof obtains L>=4 before accessing t3. The actual low cuts are carry(t,3)=0 and carry(r,3)=1. The original delayed t emission at this same cut is (9+1)%10=0, hence r3=t3%10<10. The same opposite r cut e=1 and its bounded inner carry force r3=9 and that inner carry=1. Nongrowth then gives Q3=0. The actual low Q cut is (7+1)/10=0; the opposite Q cut is zero because Q3=0 and its inner carry<=1. Its delayed digit is7, so the original growing Q row emits S3=7. Accepted two_nongrowth_profile_adjacent, on this same full S profile and positions2,3, therefore gives Compatible15 7, contradicting its exact accepted finite criterion. No independently chosen carry, replacement row, padding, or parity premise enters this argument.

## Canonical bridge and time indices

The canonical adapter constructs d1=extended(t,L), then d2=output(nextColumns(t,L)), then d3=extended(afterGrowthThenZero(t,L),L+1). Original canonical overflow/nongrowth/overflow theorems establish the SAME values step(n),step^2(n),step^3(n), at widths L+1,L+1,L+2. he1,he2,he3 are full function equalities, not bounded-prefix identifications or existential witnesses. Their rewriting directions match both the next canonical representation and the terminal carry assumptions. canonical_three_nongrowth_small is reused at step^3(n), with exactly the three supplied carries hs0,hs1,hs2 and palindrome step^6(n); this is precisely the small-row premise consumed by the raw theorem. The actual196 adapter substitutes orbit196(t) and unfolds only the original successor equation to bind the terminal palindrome at t+6. The resulting literal carry clock is101000.

## Intended type audit and limits

The expanded ThirdCases predicate retains both alternatives: Q2=1 with t2=7 or16 and S2=9; or Q2=6,t1=3,t2=9,r2=13,S2=14. All three explicit imported examples apply every argument by name and keep the source width, all row expressions, all carry hypotheses, and the same final time. The raw theorem deliberately takes two zero carries plus its explicit small-row condition; only the canonical adapter derives that condition from the third zero carry and the palindrome. No extra Q2 hypothesis, first-hit premise, orbit occurrence, or P196 conclusion is introduced. Root10 reviews the separate finite scalar certificate/head derivation; this review is not a second native or finite census. PriorClockTen is a frozen source dependency whose own native gate remains pending.

Reviewer: researcher25, GPT-6 Astra Pro. Source edits0; native commands0; new mathematical endpoints0. No blocking source/API issue found in the assigned scope.
