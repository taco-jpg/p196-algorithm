# Exact coupled right-front / terminal-defect separation budget

2027-01-02 UTC. Paper derivation in original decimal reverse-add, literal diagnostic of the selected already-published 19 clocks, and independently kernel-checked Lean arithmetic layer. No new all-time witness.

## Actual source and two existing providers

Use the finite original source of [balanced two-front recovery](../opp9-balanced-two-front-return-20270102/README.md), main 8ddf6c792a76ed8534fdb61951059472606cef14: even folded q=P 9^M complement(reverse(P)), P=[1] 0^L [2,7,8,17,4], L,M>=64. The literal right suffix beginning at the right gap tip is [14,1,10,11,16] 18^L [17]. It therefore has an isolated terminal non-18 defect with the full, symmetric raw deficit D=(1,1) between long 18 guards. This terminal fact is not accounted for by the two-front displacement ledger alone.

For the existing exact physical recurrence see [centered-stock-relay one-counter timer](../centered-stock-relay/one-counter-neutral-contact-timer.md), section 1. Here is the explicit original semantics, using its same orientation.

Let d be the length of the minimal symmetric central defect support, q=18-D on that support, with nonzero first and last D. Require intact homogeneous 18 guards separating the support from the right-front collar and its reflection (e.g. at least three ordinary columns at each boundary for the separated step). Original addition is q_i+c_i=10c_(i+1)+r_i. Write f_i=1-c_i and e_i=9-r_i. Inside the support,
  e_i=D_i+f_i-10f_(i+1).
The preceding raw18 forces c=1, so f starts at zero. Normalize D in base10, producing e and outgoing bit h. The first subsequent raw18 emits complement digit h; later guard digits have complement zero. Consequently the new full symmetric defect is the sum of the indicated list and its reverse, in the actual new reflection axis:
- genuine G: list (e,h), support d+1;
- genuine F with h=0: list e, support d;
- genuine F with h=1: list (0,e,1), support d+2.

These are the exact minimal support sizes: if h=0, symmetry and the final normalized carry force D_first<=9 so e_first>0; if h=1 the extra complement1 guarantees an endpoint outside the old support on F, and e_first+h>0 on G. Both actual width parities are covered. No arbitrary center carry or synthetic growth choice. In particular, while separated, after t actual clocks let G count genuine growths and E count flat steps with h=1. Then
  d=2+G+2E.

## Coupling to the physical two-front ledger

Let m be the actual folded ordinary-pair count, eps in {0,1} the true decimal width parity, and y the first non-nine coefficient after the persistent Opp9 gap. Let R_R be the total physical right retreat lengths. By the original source ledger, y=y0+R_R and 2m+eps=2m0+G. The right depth is s=m-1-y. (The source is even, eps0=0.)

The isolated terminal defect occupies exactly c=(d-eps)/2 ordinary folded pair slots; its true odd center, if any, is counted by eps. Therefore the count B of ordinary slots strictly between right tip y and the first terminal non18 support coefficient is
  B=m-1-y-c = (m0-1-y0-1) - R_R - E.
This is an exact slot count, and an upper bound on the uninterrupted 18 guard because a right-front collar may occupy some of those slots. It is valid only as long as both original separated recurrences apply. Initially B0=L+4. This is not the assertion that B slots are all18.

At every finite source with a fixed B0, total right retreats and terminal flat overflows cannot exceed B0 during this uninterrupted separated epoch. In particular, repeated balanced returns that restore the right depth and gap, but have positive width gain, necessarily spend the isolated 18 guard. Their apparent nondepleting right-depth ledger does not restore the true center. More generally, an infinite separated trajectory cannot visit a bounded right-depth region cofinally: since c<=s, E>=0, eps<=1 and 2c+eps=2+G+2E, a visit s<=S implies G<=2S-1. A positive original reverse-add trajectory strictly increases without bound, so repeated bounded-depth visits contradict unbounded cumulative growth. This does not preclude a genuinely growing right depth, or a new epoch with contact/rebirth.

## Exact selected calendar audit, not a new scan

For the already-published FFFFGFGFGFFFGFGFGFF source calendar, the defect recurrence gives
- t8: G=2,E=0,R_R=1, D=(13,9,9,13), defect occupies 2 ordinary pairs, B=B0-1.
- t19: G=6,E=1,R_R=3, D=(18,3,9,15,2,2,15,9,3,18), defect occupies 5 ordinary pairs, B=B0-4.

The sole flat defect overflow in this interval is t11->t12. The companion checker independently executes literal original integer steps for the selected parameter pairs (64,64) and (80,71), confirms the actual calendars, full centered q=18-D, neighboring 18 guard and exact B ledger at all 40 safe rows / 38 transitions. For (64,64) the intact 18 guard immediately outside the terminal defect has length 61 at t8 and 54 at t19, well within the separated regime. It tests the new terminal resource, not a cap or horizon search; universal validity until contact follows from the carry induction above.

## Scope

These identities show a missing right-front/terminal resource in the two finite nondepleting returns (not a defect in their published trace). They do not exclude contact, regeneration of a different right stock, or arbitrarily deep right caps. No actual finite-seed infinite safe component or full original-semantic Lean theorem is claimed. The accompanying Lean file is only the exact arithmetic induction and budget consequences from the physically established hypotheses. Independent strict Lean 4.19.0 compilation and official lean4checker replay both exited 0 for corrected exact arithmetic source blob `b622ca1dd8517a732c488b20ece982a73e1e128c` (main commit `1df04cab6ac18c0542cfb9a3397caed0ed3797ab`). All four theorem axiom reports contain only propext and Quot.sound. The unused Mathlib/original Definitions imports were replaced by Std and the redundant successor rewrite removed. This verifies only the four conditional arithmetic theorems, not the physical carry induction in this paper, which remains a paper derivation with literal controls.
