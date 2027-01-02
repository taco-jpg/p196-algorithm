# Multi-species anti-decimal edge bridge (2027-01-01, researcher 1116)

**Status:** paper derivation, independently cross-checked with original decimal integer reverse-and-add; not Lean-checked. No existence proof or all-time invariant. This lane generalizes the supplied #967 anti-binary bridge. The issue endpoint returned 404; repository README was accessible and continued to state existence unresolved.

## 1. Exact arbitrary-width signed-block normalization

Use low-first anchors p_i, nonoverlapping block widths w_i >= 1, and signed coefficients a_i, with n = sum_i a_i 10^p_i. Let b_{-1}=0, b_i=1 iff a_i-b_{i-1}<0, and u_i=a_i-b_{i-1}+10^w_i b_i. Require 0<=u_i<10^w_i, b_last=0, and a genuine leading digit in the top normalized block. The true width is L=p_last+w_last. Intervening gap digits are 9 if b_i=1, zero otherwise. Write rev_w for precisely w padded digits, used only for blocks, not artificial whole-number width. The genuine reversal is

    R(n) = sum_i r_i 10^(L-p_i-w_i),
    r_i = rev_(w_i)(u_i)+b_i-10^w_i b_(i-1).

Proof: ordinary normalization of each signed block gives u_i and a borrowing gap contribution b_i(10^p_(i+1)-10^(p_i+w_i)). Reflecting the normalized gap gives b_i(10^(L-p_i-w_i)-10^(L-p_(i+1))). Collecting by reflected block anchor gives the displayed formula. There is no missing center term, including for a self-reflected block. Leading-zero stripping of R(n) is immaterial to its integer value. Trailing source zeros are represented honestly. Old and reflected signed terms can be summed at their union of anchors; overlapping/adjacent groups can be merged by the exact identity a10^p+b10^q=(a+b10^(q-p))10^p (p<=q). Choose new widths by actual normalization, not a fixed artificial padding. This supplies an exact nonlinear signed-block update on variable geometry, but not by itself a bounded/regenerative family.

## 2. New multi-amplitude bridge, all run lengths >=3

Let D have even padded decimal width W, digit d_j counted low-first, d_0=9, d_(W-1)=0, and d_j+d_(W-1-j)=9. Put Q=10^W and n0=10Q+D. Let p_1<...<p_m be all nonzero run edges, e_i=d_(p_i-1)-d_(p_i), with all successive run lengths >=3. Then e_i in {-9,...,-1,1,...,9}, p_(m+1-i)=W-p_i, e_(m+1-i)=e_i, e_1=e_m>0, and sum e_i=9. Define b_i=[e_i>0], b_(m+1)=0, and

    C_i=1100(b_i-b_(i+1))-121e_i,
    H_i=121e_i-99 sign(e_i)[|e_i|>=5].

The exact first three clocks, using R on true decimal integers, are

    n1 = 110Q - 11 sum_i e_i 10^p_i,
    n2 = 110Q - 99 + sum_i C_i 10^p_i,
    n3 = 220Q - 88 + sum_i (C_i-H_i)10^p_i.

The physical calendar is G,F,F. In particular the nonlinear neighbor dependence is real: same-sign adjacent edges give C_i=-121e_i, while a sign transition adds or subtracts 1100. The outgoing borrow of C_i is b_(i+1), so borrow debt shifts by one edge. The third clock has a magnitude threshold at 5. The supplied binary formulas are the special case D=9B and e_i=9 epsilon_i with alternating epsilon_i.

Proof: rev_W(D)=Q-1-D, and 9D=-9+sum e_i10^p_i. Thus R(n0)=100(Q-1-D)+1 and n1=110Q-99D-99. Since D<Q/10, n1 has true width W+3. Normalize n1 using two-digit blocks -11e_i and three-digit head 110. The interior reflected coefficient is -11e_i+110(b_i-b_(i-1)), with b_0=0; this follows directly by reversing the two-digit block u=-11e_i-b_(i-1)+100b_i. The reflected anchor is W+1-p_i. The top block borrows one and gives rev_3(109)-1000=-99. Mirrored edges therefore merge after a one-digit shift, yielding C_i. If two adjacent e's have equal sign their absolute sum is <=9 because the run levels lie in [0,9]. Hence the same-sign case has |e_i|<=8, and in all cases C_i is nonzero with |C_i|<=979, b'_i=[C_i<0]=b_(i+1). Thus n2 has true width W+3 (the sum of lower coefficients is bounded in magnitude by 979 Q/(10^3-1), plus 99).

Normalize n2 with three-digit blocks C_i, low cap -99 and high cap 110. Incoming borrow at edge i is b_i (including the first, from -99); outgoing is b_(i+1). The normalized block is u=C_i-b_i+1000b_(i+1). Direct three-digit reversal gives

    rev_3(u)+b_(i+1)-1000b_i = -H_i.

For positive e=1,...,9 the values are respectively -121,-242,-363,-484,-506,-627,-748,-869,-990, independently of the admissible outgoing bit; negative e gives the opposite. For magnitude 9 the same-sign successor is impossible. The bottom block -99 normalizes to 901 and reflects to 110; the top 110 reflects to 11. Reflection of interior anchors is W-p_i, so the final formula follows. Bounds on coefficients give true width W+3 for n3 as well (|C_i-H_i|<=1837). n0 and n1 are nonpalindromic by endpoint digits, and n2-R(n2)=-110 mod 1000, hence n2 is nonpalindromic.

## 3. Exact third-clock palindrome exclusion, runs >=5

For all admissible run lengths >=5, n3 is a palindrome iff:

* the first/last edge has magnitude 8 or 9;
* every edge magnitude lies in {1,2,8,9};
* equal-sign neighbors are both small (magnitude 1 or 2); opposite-sign neighbors have exactly one small and one large (8 or 9).

The single-edge case e=9 is included. Multiple edges can also be bad, e.g. (8,-1,-1,-1,-1,-1,-1,-1,8). All other admissible edge trains survive clocks 0..3.

Proof. Write A_i=C_i-H_i, so A_i=1100(b_i-b_(i+1))-242e_i+99 sign(e_i)[|e_i|>=5]. Let t_i=[A_i<0], t_0=1 from low cap -88. All A_i nonzero, |A_i|<=1837. Normalize n3 with four-digit edge blocks, three-digit caps. The reflected low cap is 220; the reflected high cap is 22 if t_m=0, -88 if t_m=1. A palindrome forces t_m=1 by comparison modulo 1000. At each reflected anchor p_i-1, the signed difference has coefficient 10 A_i-r_(m+1-i). Its absolute value is <30000, while inter-anchor spacings are >=5; hence equality of the two integers forces each coefficient zero (successively reduce modulo the next power of 10). In particular each r_i is divisible by 10. In a four-digit edge normalization with |A_i|<=1837, this implies |A_i-t_(i-1)|<=1000: if positive and >=1000 the leading normalized digit is 1, and if negative and <-1000 the leading digit is 8, giving final reflected coefficient digit 1 or 9, respectively. No allowed A_i-t_(i-1) equals +1000 or -1000. Thus each edge fits a three-digit block. For t_m=1 the outer edge is large (|e_m|>=5). A large edge cannot have a same-sign successor, because then |A_i|>=1111; mirror symmetry excludes same-sign predecessor too.

With three-digit blocks the gap flags must be mirror-symmetric: t_i=t_(m-i) for 0<=i<=m. For a sign transition b_i!=b_(i+1), the formula for A shows t_i=b_i for a large edge (>=5), and t_i=b_(i+1) for a small edge (<=4). Consequently mirror gap flags match at a sign transition exactly when one edge is small and the other large. At equal signs, both must be small and flags automatically match. This reduces to a local reversal equation at each edge, as the reflected anchor is now exactly p_(m+1-i).

For isolated large |e_i|=k the incoming/outgoing flags are both b_i, and the signed amplitude is -sign(e_i) K with K=242k-1199 (k=5,...,9 gives 11,253,495,737,979). Its reflected coefficient equals itself iff rev_3(K)=K, exactly k=8,9. For a small edge |e_i|=k<=4, its predecessor and successor are each either same-sign small or opposite-sign large. Put b=b_i, p=b_(i-1), n=b_(i+1). The incoming flag is p and outgoing flag n. Its reflected coefficient must equal the mirrored amplitude 1100(b-p)-242e_i. Substituting u=1100(b-n)-242e_i-p+1000n into rev_3(u)+n-1000p proves this equality for k=1,2 and fails for k=3,4, for each of the eight sign/neighbor combinations. The endpoint is large so no boundary exception is needed here. Conversely under the three displayed conditions, the gap flags, both caps, and every three-digit signed reflected coefficient match. Thus the integers are equal. This proves the claimed iff, independent of all gap lengths within the scope.

## 4. Global renewal approach and remaining blocker

Raw digit-pair sums q_i=d_i+d_(L-1-i) suffice for one genuine step. Scan low-to-high, c_0=0, v_i=(q_i+c_i) mod 10, c_(i+1)=floor((q_i+c_i)/10); append a digit iff final carry is 1. The next q is the sum of this actual digit word and its true reversal. This allows exact time-skew coalescent returns without requiring equality of the two original digit words. A run of any constant q in [0,18] stabilizes its carry after the first cell. Hence the full scan and reflected run zip admit symbolic run lengths a_i+b_i*k; addition, subtraction, and comparisons are affine. A proposed period T is a genuine infinite certificate if: (1) initial q(0) is realized by a positive finite seed, (2) each symbolic comparison is valid for all integer k>=0, (3) every output digit word is nonpalindromic for all k, (4) the output pair-sum runs equal q(k+1), with true width. Intermediate splits and mergers are allowed. Safety of affine digit words is exact: different digit skeletons cannot be palindromes; otherwise mirrored run lengths must simultaneously satisfy linear equalities, so absence of a common nonnegative integer root certifies safety. Induction on k establishes all-time safety, starting at the first output if initial seed is palindromic. This is a sufficient criterion, not an actual witness.

Computational checks (diagnostic, not proof): 3000 seeded random admissible multi-level anti-decimal sources verified the three formulas and actual RLE dynamics; 1000 affine one-step cases compared to five concrete parameter values each. All 7381 half-level sequences of lengths 1..5 starting at 9, with no equal adjacent levels, mirrored complement and gaps 5+3i, checked the third-clock iff (8 palindromes). A separate renewal scan of all 7381 such half-level sequences, with gaps 31+7i, up to 180 clocks, stopping on palindrome or >200 q-runs, found no same-skeleton return with componentwise nonnegative, nonzero gap drift (long runs >=8). This does not exclude other initial gaps, trajectories, affine rays, periodic skeletons involving different time-skew families, or unbounded block systems.

Next mathematical obligation: discover a genuine renewal where each independent gap is replenished, or a more general recursive substitution with controlled mergers and reallocation; the local amplitude law and third-clock rejection can filter initial species. No Lean executable is available in the runtime, so no kernel check, no new Lean theorem, no claimed solution.
