# Independent review: physical000 fourth-column lower bound

Status: **SOURCE REVIEW PASS; NATIVE LEAN VERIFICATION PENDING**.

Selected source933bc3a20dcfeae581cf1bbbd52fcadc4b796783 and complete imported audit379e2064bd1566da6b5c6222f00f3b12311acb40 remain unchanged.

The full12 theorem is physical000_ten_nine_third_nine_or_seventeen. Its only premise changes from the old full10 physical theorem are L≥3 strengthened to L≥4, plus the explicit hypotheses U2=4 and U3≥9. The old admissibility, head, terminal carries000, and G head[10,9] are unchanged. No canonical orbit, positive age, later terminal100 condition, center rule, or tail shape is added.

The complete old physical conclusion is retained literally as the first conjunct. The added conjunct states exactly G2=9∨G2=17.

## Supplier interfaces

The proof invokes the old physical000_ten_nine_third_profiles theorem with all10 arguments and the derived width3≤L. Its second conjunct begins with the complete ThirdProfiles statement, so hOld.2.1 has the exact type used.

The full9 scalar four_output_profile is applied to the seven actual coefficients/carries and the two proofs ThirdProfiles and U2=4. It has two alternatives:

- V2=8, reflected U carry at L−3 equal0, R2=17 plus the reflected V carry, and G2=14+2 times that V carry plus the reflected R carry.
- V2=9, reflected U carry1, reflected V carry0, R2=9, reflected R carry1, and G2=9.

The second alternative supplies G2=9 directly through the final projection. No part of that branch is discarded.

In the V2=8 branch, the separate full10 physical000_ten_nine_profile supplies ordinary carry U2=0 and ordinary carry V2=1. The tuple extraction uses the seventh and eighth conclusion positions correctly. V2 as a coefficient is8; carry V2 as an ordinary carry is1. The proof does not confuse these two values.

## Exact fourth-column derivation

Write cX_i=carry X i and bX_i=carry X(L−i). All rows U,V,R have the same width L because the terminal carries are000.

In the V2=8 branch, the scalar profile gives bU3=0. The actual reflected recurrence at input index3 is

\[
0=\lfloor(U_3+bU_4)/10\rfloor.
\]

The explicit U3≥9 hypothesis and nonnegativity force U3=9 and bU4=0. No binary assumption on bU4 is needed for this implication.

Ordinary carry recursion with U2=4 and cU2=0 gives cU3=0. Then U3=9 gives cU4=0. The full nongrowing emission at index3 is

\[
V_3+10(cU_4+bU_3)=2U_3+cU_3+bU_4.
\]

Every carry on both sides is retained. Substitution yields V3=18.

The reflected recurrence for V then gives

\[
bV_3=\lfloor(18+bV_4)/10\rfloor=1,
\]

using the physical binary bound bV4≤1.

The ordinary carries of V are crucial. The old supplier gives cV2=1, while the branch gives V2=8. Hence cV3=floor((8+1)/10)=0. The newly derived V3=18 then gives cV4=1.

The next complete nongrowing emission is therefore

\[
R_3+10(1+1)=36+0+bV_4,
\qquad R_3=16+bV_4.
\]

Omitting cV4 would change this equation. The selected source explicitly includes cV4=1 and the reflected current carry bV3=1.

Since bV4≤1 and the physical reflected R carry bR4≤1, the final reflected recurrence gives

\[
bR_3=\lfloor(R_3+bR_4)/10\rfloor=1.
\]

The already established correlated third-output formula becomes

\[
G_2=14+2bV_3+bR_3=17.
\]

This completes the V2=8 alternative. Together with the unchanged V2=9 alternative, the added conclusion is G2∈{9,17}.

## Width, reflection, and admissibility

The strengthened width hypothesis gives3<L, so each new active index3 is valid. The explicit identity L−1−3=L−4 converts the reflected next index. No illicit cancellation of truncated subtraction is used.

Admissibility of V at width L is obtained from admissible_next U L using terminal carry U=0. Admissibility of R at the same width follows from admissible_next V L using terminal carry V=0. Thus the two new carry bounds are on the actual physical rows at the actual width.

carry_bounded has three declaration binders and a result universally quantified over an index and its upper-bound proof. Each application therefore receives five arguments. Both selected calls supply q,L,boundedness,L−4,and Nat.sub_le L4.

Small widths and centers require no extra premise. When the supplied hypotheses are inconsistent because ordinary and reflected indices overlap, the theorem is vacuous at that width; the proof remains within the stated L≥4 domain.

## Std-only tactic and numeral support

The accepted Foundation body begins with import Std and already uses rcases, obtain, omega, calc, rw, and the other proof constructs used here. No Mathlib dependency appears in the new source.

Official Lean4.19.0 source was read at:

- src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean, Git blob0e3ee007562cd49fafd07cd99beb33ccd24f9845.
- src/Lean/Meta/Tactic/Simp/BuiltinSimprocs.lean, Git blob4206eaceb9fd860e7d543af4eaccbda0cbd6d9e7.
- src/Std.lean and src/Std/Tactic.lean.

The Nat implementation registers Nat.reduceAdd and Nat.reduceMul as built-in simplification procedures, and the built-in aggregate imports that implementation. Std.Tactic explicitly separates tactic-support declarations from the Lean frontend's tactic metaprograms. The old scalar provider already uses the same named numeral procedures.

This is source/API evidence for the Std-only environment. It does not claim that this particular module has been elaborated successfully.

## Scope of the independent result

Eight private helpers contain at most three scalar Nat variables each. Their hypotheses suffice: quotient0 plus U3≥9 fixes U3=9; quotient(18+bit) is1; R3+20=36+bit gives R3=16+bit; and quotient(16+bit+bit) is1. The public theorem contains zero omega calls.

The complete imported audit repeats all12 antecedents and the entire old-plus-new conclusion. No source or audit edit was made.

The independent first comparator produced11/12 PASS. Its one failure was an observer whitespace error: the comparator inserted an outer parenthesis before the old result's leading newline, creating an extra normalized space after that parenthesis. Trimming only the old result's surrounding whitespace fixed the failed predicate. The focused comparison passed3/3: full old-result retention, exact one-span observer correction, and unchanged source/audit/provider identities. The other11 groups were not replayed, and the corrected whole comparator was not invoked.

The original author history is separate:11/12 first checks, then3/3 focused checks fixing its carry_bounded arity observer. Neither author checker was replayed.

No mathematical defect, hidden premise, projection mismatch, lost ordinary carry, or likely API mismatch was found. Native compilation, exact dependency acceptance, official replay, and the full imported audit remain pending. The theorem is a physical conditional refinement, not an actual196 occurrence or a resolution of P196.
