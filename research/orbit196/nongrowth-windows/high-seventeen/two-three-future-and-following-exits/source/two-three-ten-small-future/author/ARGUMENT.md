# Conditional D2/D3 continuation in the existing F16six/seven branch

Status: complete Lean source, SOURCE_ONLY_UNCOMPILED. This point supplies the future-column half of the current6/7 continuation. It is not an original196 occurrence or a whole-branch contradiction.

Assume admissible d/u/r/q at common widthN, three nongrowing maps d→u→r→q, then growing q→s. At 0<i<N, the current low carries are0111, current reflected d/u/r carries001, q(i−1)=10 with reflected q(i−1)=1, d(i)=2 or3, s(i)<=4 and SAME s(i)!=3. The last two conditions are already available from the retained two-zero-back bound and palindrome guard in the intended actual branch; the generic point keeps them explicit.

Common next d/u/r low carries are001. If d=2, next q low and current q reflected carry are0. Exactly three correlated alternatives remain: (u,r,q,s; reflected d/u/r at i+1)=(4,9,0,1;001),(4,10,1,2;010),(5,11,3,4;100).

If d=3, next q low is1. The four alternatives are (6,14,9,0;010; current/next q reflected00), (6,14,9,1;010; current/next q reflected11), (6,14,10,2;011; current q reflected1), and (7,15,12,4;101; current q reflected1). In the last two alternatives the following q reflected bit is deliberately not fixed.

The proof normalizes the four exact map identities, derives the three common low carries, splits d=2/3, then uses the finite s alternatives. All scalar arithmetic is over Nat. New universal certificate:26 implications,941 checks,920 negated clauses. The earlier checker-wide elimination size failure was repaired by smaller exact affine consequences; no Lean source weakening occurred. A subsequent upload failure occurred only after the selected arithmetic PASS. The same completed report is preserved losslessly as compact JSON plus13 bounded parts, with no arithmetic rerun.

Four private transport/column lemmas are copied literally from selected Small60c9de; their earlier reviews are reused. Independent source review and native compile/kernel replay/imported audit remain required before theorem admission.
