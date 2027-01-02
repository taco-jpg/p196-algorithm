# Immediate rebirth at exact centered-nine contact (2027-01-02 UTC)

Status: unrestricted paper proof, executed exact Python audit, no Lean kernel result, no all-time witness. Original definitions unchanged. Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-master-debt-contact-20270102/README.md (19a0802d3939cc01fe3033342fd18502a76b8cef), three-growth-stock-birth-alias-20270102/README.md, original lean/P196/Foundations/LychrelDigitSums.lean, and lean/lean-toolchain (v4.19.0). Recent commits reviewed include 36a28a7916de9a2d7f9683a9150979ae3d92daf6, 3f96a56ae4ebd3ea20bddc4310ac1406b1839a3b, 1e20b24d486d0d0ad1ce87975308dcfebd10d526. No repository-wide novelty claim.

## Exact immediate-rebirth theorem

Use the master contact notation: N=A 9^s C with equal caps of width m, p=10^m, maximal centered stock; H=A+R_m(C)+1, V=2p-C-R_m(A), g=[H>=p], b=[V>p], T=(2p if b else p)-V. A first contact occurs when the current residual s is at most d, where d=1 for g=1, d=2 for g=0,b=1, d=0 otherwise. Let W=step(N) be the stock-free contact and Y=step(W). The following is exhaustive:

1. Flat exact exhaustion (s=2,g=0,b=1): W=H 98 T, even width. Its innermost folded raw pair is 17. Y has zero centered literal-nine stock.
2. Flat overshoot (s=1,g=0,b=1): W=H 8 T, odd width. Y has zero centered literal-nine stock.
3. Growing exact exhaustion (s=1,g=1): W=H (9-b) T, even width 2(m+1). Let Q be its true folded raw row, outer to inner. Let r be the maximal trailing raw-nine run in Q (possibly zero), and c the low-side carry entering that run, obtained from Q before that run with initial carry zero. Let G2 be the actual growth bit of W -> Y. Then the exact new centered literal-nine stock is 2r-G2 if r>0 and c=0, and zero otherwise.

In case 3 a necessary condition for positive stock is that the old innermost cap raw pair q0 equals 9 when b=0, or 0 when b=1. In particular arbitrary complementary precontact caps do not provide immediate renewal.

Proof: the literal contact words follow from the previously proved master arithmetic. In case 1 the innermost raw pair 17 emits 7 or 8 on the low side and 8 on the high side. Neither the flat central pair nor the growing true center can be nine. In case 2 the old central digit 8 emits 6 or 7; in a flat edge it is the true center, and in a growing edge it belongs to the new central pair, so no symmetric stock survives. In case 3 the innermost raw pair is (9-b)+(H mod 10), which is at most 17 by the master maximality property (for b=0, H mod 10 <=8). For raw pair <=17 the high inner emitted digit is 9 exactly when the raw pair is 9 and the incoming low carry is zero: q<=8 cannot make high nine since its low outgoing carry is zero; q=9 with low carry one emits zero on both sides; 10<=q<=17 emits high digit 1..8. If the trailing raw-nine run exists, its carry map is the identity; c=0 gives all literal nines, c=1 gives all zeros. A flat output has precisely 2r centered nines, since an adjacent raw pair outside the maximal run cannot emit both nines with central carry zero. With growth the true center moves by half a digit and the symmetric stock is exactly 2r-1: the next high-side digit outside the run cannot be nine, because its incoming carry is zero and its raw sum is not 9. All-nine raw words cannot grow from incoming zero. Finally H mod 10=(q0+1) mod 10. b=0 forces 9<=q0<=17; hence the necessary q0=9. b=1 forces q0<=9; hence the necessary q0=0. This is a proof for arbitrary m, not a scan.

## Exact backward packet constraint for a large immediate birth

Suppose case 3 yields a contact raw-nine run of length r>0. Enumerate the original cap raw pairs q_i from center outward (q_0 adjacent to old central nine). After the original central column 18, the inward-to-outward carry bookkeeping begins at state (l,h,z)=(0,1,8) or (1,1,9): l is the required outgoing low-side carry from the next outward column, h its incoming high-side carry, z the pending previously emitted low digit. For q_i to emit the next contact folded raw 9, choose its incoming low carry a in {0,1} and require

    floor((q_i+a)/10)=l
    z + ((q_i+h) mod 10)=9.

The successor state is (a,floor((q_i+h)/10),(q_i+a) mod 10). This is exact at the real old center because the first pending low digit is the actual center output and the next high digit is paired with it by the genuine leading growth digit.

The complete reachable transitions lie in alternating phases E={(0,1,8),(1,1,9),(0,0,9)} and O={(0,0,0),(1,0,1),(1,1,0)}:

    (0,1,8) --0--> (0,0,0) or (1,0,1)
    (0,0,9) --0--> (0,0,0) or (1,0,1)
    (1,1,9) --9--> (1,1,0)
    (0,0,0) --9--> (0,0,9)
    (1,0,1) --18--> (0,1,8) or (1,1,9)
    (1,1,0) --18--> (0,1,8) or (1,1,9).

These follow by substituting q in 0..18 and a in {0,1} into the two equations. In particular for every 0<=i<r,

    q_(2j) in {0,9}, q_(2j+1) in {9,18},

whenever the index is in range. This is a necessary all-rank physical packet condition with exact inward carry constraints, not a claim that all words satisfying the alphabet condition are realizable. The old low and high boundaries still have to match. The carry criterion above is necessary and sufficient using the actual contact row. Together these give a disjoint exact classification for immediate birth, including the contact parity regimes.

## Specialization: precise one-clock return obligation for the previous family

Let X_s=904 9^s 508, s=36+24k. Its actual next return to the same family exactly one clock after first contact at t is possible if and only if that contact is case 3 and its actual folded row is [8,10,4,9^r; even] with r=18+12k' for some k'>=0.

Proof: any output X_(2r) begins in 9 and thus cannot be a growth output. Inverting its outer output pairs (high,low)=(9,8),(0,0),(4,5), starting at outside cut (l,o)=(0,0), forces q=8,10,4 and successive inside cuts (0,1),(1,0),(0,0). For every remaining literal pair (9,9), the cut (0,0) forces q=9 and stays (0,0). This follows immediately from q+l=10u+D and q+h=10o+E with q in 0..18 and binary carries. The even midpoint joins correctly. Conversely the specified folded row yields exactly X_(2r) under these physical carry equations. Cases 1 and 2 are excluded by the no-birth theorem above.

If G counts actual growth steps through first contact, the width equation gives 2r=s+G, so a return in the selected family requires G a positive multiple of 24. Also X_s mod 9=8, and step doubles residue modulo 9, so t+1 must be a multiple of 6. Every such exact return strictly increases stock; this is an arithmetic reduction of the missing renewal, not an assertion that a return occurs or that intervening states are safe.

## Verification

audit.py (commit 3c6eb9d66aae42453df223b754010b3dd4eb4d7b) executed locally in Python:
- 9,836 exhaustive m=1,2 literal contact controls: 2,421 flat overshoots, 2,421 flat exact exhaustions, 2,124 growing borrow contacts, 2,870 growing nonborrow contacts; 495 positive immediate births.
- Both alternating phases closed exactly, five local transitions per phase.
- 75 first contacts for the fixed-cap selected family through master clock 3000. Four immediate births (initial s, contact t, new stock): (1284,2127,2), (1308,2162,2), (1380,2287,2), (1668,2758,2). Zero exact returns. These are bounded diagnostic controls only; no general absence claim.

The direct immediate-return route therefore has a much stronger necessary obligation than generic stock birth: a centered alternating cap packet of length m-2 at precontact, with exact carry states, matching outside cap, and the calendar congruences. A later stock-free route is not excluded. Next decisive obligation: derive an autonomous reachable parameter family of these mixed packets or construct a multi-clock stock-free return that avoids this restriction, proving full safety through the bridge and closure. Merely increasing the number of contact samples does not address existence.

Local lean/lake unavailable; no Lean kernel claim, no new axiom or definition change. Serotine not used. DecimalLychrelExistence remains unproved.
