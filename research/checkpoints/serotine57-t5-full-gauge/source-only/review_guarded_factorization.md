# GuardedFactorization static statement/API review

Status: PASS_SOURCE_ONLY_STATIC_REVIEW. No concrete statement or API blocker identified. This review grants no new compilation or acceptance status.

Reviewed target: GuardedFactorization.lean.txt, 4154 bytes, SHA256 2ab88fd9cb00a795672190ed28b265d75cf142e7f7a8bc7c255b9344c1187c20. Its imports are frozen IncomingFourCore b46aa0cc4562310093ac5ee9741d94b1d3faa23442ca4de9e714f08b24be3cab and the supplied Scalar source 9451284da66d6751a2dd539934c89046aa68ae5ba32576d32a65723ac1eca9e2. Scalar imports only Std. Its object/acceptance receipt still needs its separate exact intake before use; this source review is not that intake.

The actual Guarded definition was read at immutable candidate eb1d94e1319873e5721ca50a1e0bb0729fab2d0c: 0<q and q<10^h and q%9=2. Its projections in the target are correct. At exponent zero the upper bound is q<1, contradicting positive natural q. The two explicit branches therefore establish positive h and k without assuming a hidden width lower bound.

The scalar theorem's signature exactly matches both applications. For h<k, F=q has positive quotient, residue2 and the weaker bound q<9*10^h obtained from its guard; Q supplies positive quotient and residue2. Its forbidden equality is the supplied he. For k<h the argument swaps h/k and q/Q and uses he.symm. The remaining order case forces h=k. Rewriting k to h in he then permits cancellation by repunit_pos h hh, giving q=Q. No arithmetic proof from Scalar is repeated.

The private commonExitGuard is correctly scoped to h>=3. With L=10^(h-1)>=100, the exact power identity is 10^(h+1)=100L. Thus 88L+22 is positive and below that power. X07GuardBridge.ten_pow_mod9 exists publicly in Padding with signature forall m, 10^m%9=1, so the residue obligation is the linear modular identity (88L+22)%9=2. The calc confines the exponent rewrite to the left side.

For the T5 physical-state exclusion, hs.2.1 supplies Guarded k Q. Uniqueness returns h+1=k and commonQuotient=Q. Both reverse rewrites transport the original full FamilySource witness to precisely the accepted common-exit exclusion; neither exponent nor quotient matching is a premise.

For the T4 consumer, the extracted final conjunct is Guarded (originalWidth family m) Q. Uniqueness returns h+1=originalWidth family m, whose symmetry is exactly the frozen Core theorem's width premise. Rewriting only Q transports the same original family, parameter and full signed-word predicate. The target exponent is the original family's actual width, varying with its family and parameter; the result does not quantify over unrelated four-return families.

All three public statements keep equality of the same positive natural integer represented by guarded repunit products. They assert no trajectory occurrence, recurrence, palindrome exclusion over all times, or unrestricted P196 conclusion. The first endpoint is a thin formal interface to existing paper-level uniqueness and accepted Scalar exclusion, not new minimality arithmetic.

No source was edited. Local native proof processes: zero. External mutations: zero. Actual compile, same-object official replay and imported audits remain the acceptance gate for this source.
