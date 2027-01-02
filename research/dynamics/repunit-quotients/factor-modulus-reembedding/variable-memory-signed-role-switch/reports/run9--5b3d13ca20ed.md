# Run 9 — all higher signed same-next aliases excluded at the exceptional delayed exit

2027-01-01. Original T(n)=n+rev(n), true decimal reversal. Current main README, check.py, run8.md read; issue506 latest observed comment 8296385886 still open, Serotine through 22657, public MathWorld/OEIS still conjectural. No accepted existence proof found. Paper proof only, local Lean executable absent.

## 1. Exhaust the shifted-pair perturbation, not a larger grid

Let l>=2 even, r=2l+1, R=10^r, Q=10R-1, M=R+1. Generalize run8's fixed shifted coefficient identity by allowing ALL tapes w of length 2l (LSD first) with w_(2l-1)=1, w_i+w_(2l-2-i)=7 for even i, and w_i+w_(2l-2-i)=2 for odd i<2l-1. Thus even digits in [0,7], odd digits in [0,2] except the terminal 1. No monotonicity assumed. W=val(w), v=rev(W) as a padded coefficient word of length 2l (numerically equal to actual reverse), P=R^2+(10v+7)R+10W+1. The pair identity is 11(10W+v)=19(R/10-1), and run7's physical second-retention conditions hold: C0+v0=w0+2<=9; other reflected digit pairs <=9; W full width. Hence original n=M(R^2-R+10W+9) reaches y=T^2(n)=11MP=QH, as before.

The symmetric multiplication raw tape s of (1+x)(1+x^r)P has length L=3r+2 and no final overflow. Exterior adjacent sums <=9; s_r=9; s_(r+1)=9+w0; s_(r+2)=8+w1; s_(r+j)=9+w_(j-1)-w_(j-3) for 3<=j<=2l. These follow by replacing reflected coefficients with the shifted-pair complements. The remainder is reflected; s_(2r+1)=9 and s_(2r+2)=1+w_(2l-2)<=8. The actual outgoing multiplication carry c is binary, zero outside exactly the possible interval r+1..2r+1 (m=r+1 consecutive positions).

Since s symmetric, rev(y)=y-99E, where E is the reversed outgoing carry integer divided by 10 (the final carry is zero). Q|T(y) iff Q|99E. Removing the harmless power of ten leaves a binary m-digit word divisible by Q/99 (m even). The binary multiples are exactly the repeated two-digit blocks 00,01,10,11: binary word <=Q/9, so quotient j<=11, and Q/99 is the repetition of 01; j=0..11 introduces no inter-block carry. Reflection/reversal of the interval does not change this classification. However c_(2r+1)=c_(2r) because s_(2r+1)=9, eliminating both alternating patterns. All-zero implies y palindrome; all-one implies w0>=1, w1>=1 and w_(j-1)>=w_(j-3) for every j=3..2l. Both parity stocks nondecreasing; the odd stock ends at1, so all odds=1. Even complement7 forces all evens in [1,6]. Conversely these are exactly run8's monotone hypotheses and give all-one. Therefore SAFE first retention of the new negative rank within the complete fixed shifted-pair class is equivalent to the original monotone stock. Nonmonotone signed perturbations of that class cannot repair the delayed exit without losing rank earlier (or encountering palindrome). This is not an exclusion of other pair-sum species or rank-losing paths.

## 2. True exceptional exit geometry

Use the unique full jump from run8, X=10^l. The fourth physical row is
f=(100X^2-1)(4400X^4+1010X^3+781X^2+101X+44)/9.
Let g=T(f). Expand f numerator as 440000X^6+101000X^5+73700X^4+9090X^3+3619X^2-101X-44. For l>=6, successive division by 9 gives the seven base-X blocks of f (MSD first)
48888, (8X+100999)/9, (X+73700)/9, 1010, 402, (X-109)/9, (8X-44)/9.
Each nonleading block lies in [0,X-1]. The following decimal table gives their padded words, the exact reversed word (regrouped into the same lengths), and the actual addition; d^k denotes k repetitions of digit d.

index | f | rev(f) | g
---|---|---|---
6 | 48888 | 48888 | 97777
5 | 8^(l-6)900111 | 8^(l-5)99011 | 7^(l-5)99122
4 | 1^(l-4)9300 | 1^(l-5)20400 | 2^(l-5)39700
3 | 0^(l-4)1010 | 0^(l-4)1010 | 0^(l-4)2020
2 | 0^(l-3)402 | 0^(l-3)391 | 0^(l-3)793
1 | 1^(l-3)099 | 1^(l-2)00 | 2^(l-2)00
0 | 8^(l-1)4 | 9 8^(l-2)4 | 8 7^(l-3)68

The reverse column is direct string reversal and regrouping; the addition has carry 1 out of blocks0,5 only. For l=2, exact g=97992972027930078; for l=4, exact g=97779912397002020079322008768. Write L=6l+5, h=3l+2 so L=2h+1, and q_i=d_i(g)+d_(L-1-i)(g). In all cases:
* q_h=0, q_(h-1)=4, q0=17;
* q_b in [13,17] for 0<=b<l (l>=6: q1=13, q2..q_(l-2)=14, q_(l-1)=15; exact short words cover l=2,4).
* g has leading digit9 and units8. Thus T(g) has width L+1, leading1 and units7.

## 3. Same-next uniqueness and exact signed cyclic integration

Suppose a positive integer N satisfies T(N)=T(g). Its width must be L or L+1, by T(N)>=N and T(N)<2*10^digits(N). A width L+1 predecessor would be flat. For any flat physical reverse-add, the output's leading digit is at least its units digit: the outer raw pair q0 must be <=9 (otherwise terminal overflow), so the units are q0, and the leading digit is q0 plus the incoming carry. But T(g) has leading1 and units7. Thus N has exactly width L.

At equal width, T(N)=T(g) forces identical reflected raw sums. Indeed the difference of the two symmetric raw tapes is 10 e_i-e_(i-1), where e is the difference of their actual outgoing binary carry words; e_-1=e_(L-1)=0 (same final overflow). Symmetry implies 10(e_i-e_(L-1-i))=e_(i-1)-e_(L-2-i), and the right-hand side has absolute value<=2. Both differences vanish. Combining reflection and shifted reflection gives e_(i+1)=e_(i-1), starting from e_-1=e0=0. Hence e=0 and raw tapes equal. In particular N's center digit is zero. No assumption about borrow freedom, normalization of a quotient, or equal actual quotient width is needed.

For a proposed factor 10^s-sigma, sigma=+1 (minus) or -1 (plus), fold actual digits of N into t_j=sum_k sigma^k d_(j+ks)(N), 0<=j<s. Divisibility implies exact integer cyclic carries
t_j=10c_j-c_(j-1), c_-1=sigma*c_(s-1).
Proof: val(t)=(10^s-sigma)c_(s-1); backward recurrence from this integer c_(s-1) gives the required endpoint by telescoping. This is the finite-support residue integration with the physical signed wrap; not an unconstrained gauge.

When s>=2l+3 there are at most three digits per residue, and at least one residue has fewer than three. For sigma=+1, t_j in [0,27]. Minimum and maximum carry inequalities imply 0<=c_j<=3; a carry3 would require t_j=27 and previous carry3, propagating around every residue, impossible because a residue has <=2 digits. Hence c_j in [0,2]. If s>h (at most two lanes, at least one single lane for s<=L), same argument gives c_j in [0,1]. For sigma=-1, -9<=t_j<=18. Maximum absolute carry is <=2 by 9 max|c|<=18 (signed wrap included). A -2 is impossible since t_j<=-18 there. A +2 requires preceding +2, propagating back to index0 where preceding=-c_(s-1) cannot equal2. Thus c_j in [-1,1]. If s>h, |t_j|<=9; a nonzero carry then requires predecessor of same sign all the way to index0, contradicting signed wrap (iterate around the entire cycle). All c=0 in this two-lane plus sector.

## 4. Universal higher-stride obstruction at g

Theorem: for every even l>=2 and EVERY integer s>2l+2, neither signed factor 10^s-1 nor 10^s+1 divides ANY positive N with T(N)=T(g). In particular g itself has neither higher signed factor. No finite bound on s apart from the trivial width restriction, no search over digit splits. Proof:

Case A: 2l+3<=s<=h. Let b=h-s, so 0<=b<l. Residue b contains exactly the reflected triple b,h,b+2s; the middle digit is zero and the two exterior digits sum to q_b. Thus t_b=q_b for BOTH signs (the middle has either sign but is zero, and the two exterior signs agree). Since 13<=q_b<=17, this is impossible: minus carries in [0,2] give t_b=10c_b-c_(b-1) in {0,-1,-2,8,9,10,18,19,20}, with the same bound at the wrap; plus carries in [-1,1] give |t_b|<=11. This uses the true center and unchanged numerical next rather than requiring digit splitting to preserve a guessed quotient.

Case B: s=h+1. At j=h-1, there are precisely two digits j and j+s=L-1. Their reflected pair is at j*=0 (positions0,s). Minus aggregate identity t_j+t_0=q_(h-1)+q0=21, impossible since both t<=10 with c in [0,1]. Plus aggregate identity t_j-t_0=q_(h-1)-q0=-13, impossible since all t=0.

Case C: h+2<=s<=L. Index h-1 is a single-lane residue: L-s<=h-1<s. Its reflected index h+1 is also a single-lane residue (for s=h+2, h+1=s-1). Their digits sum to4. In minus sector single-lane t in [0,9] and c in [0,1] force t in {0,9}; their sum cannot4. In plus sector all t=0, again impossible.

Case D: s>L. Both factors exceed N by width, so cannot divide. This finishes all higher strides, including literal acquisition and any same-next representative with actual carries and true width. It is stronger than an exclusion of carry-free repair or only stride+1. It does not prohibit later delayed aliases starting at T(g), nor a change of shifted-pair species before this exit.

## 5. Consequence and pivot

The full fixed shifted-pair class can only retain its higher negative rank safely through the run8 monotone sector; its unique two-retention exit g cannot be immediately repaired by ANY higher signed same-next rank, even with arbitrary overlap and nonuniform normalization carries. The central-zero folded residue is the decisive obstruction. This excludes the proposed immediate renewal and shows why modifying only the gauge or split cannot fix it.

Next actual research task: derive the post-exit T(g) raw geometry (now even width) and solve higher-stride signed residue constraints with two central positions rather than a central zero, or construct a new shifted-pair-sum species with nonzero central stock and a physically retained rank switch. A delayed return must pay the real clock and preserve every intermediate row's safety; do not infer recurrence from modular satisfaction. Use exact carry integration and the width/center alias obstruction here to select the next species, not larger finite grids. No all-time invariant or finite Lychrel seed established.

Evidence: run9_check.py executed six representative parameter groups l=2,4,6,10,20,40, including selected nonmonotone and nonconstant odd perturbations, exact original T trajectory, exact block words and central-residue witness checks. All passed. SHA256 80c20a71b8f334faedb541f9e8717829aa977cbea8e4216bd70b99498a0d228e. No Lean compiler locally; no formal verification claim.
