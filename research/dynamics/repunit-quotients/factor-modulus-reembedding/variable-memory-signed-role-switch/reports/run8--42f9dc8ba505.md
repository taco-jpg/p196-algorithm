# Run 8 — mixed positive-to-negative renewal with two retained clocks, and exact obstruction

2027-01-01. Original T(n)=n+rev(n), no padded reversal in the dynamics. Current README/check.py/run7 read. #506 latest inspected comment 8295342291, Serotine through 22655, current public MathWorld/OEIS: no accepted existence proof found. Paper only; local Lean executable absent. No expanded finite grid.

## 1. A new mixed-payload rank switch
Set l even >=2, r=2l+1, m=r+1, X=10^l, R=10^r=10X^2, B=10R, M=R+1, Q=B-1. Let W have 2l digits w_i LSD first. Require all odd-index digits 1, all even-index digits in [1,6], with w_i+w_(2l-2-i)=7 at even i, and even-index sequence nondecreasing. These are physical digit constraints. Set v=rev(W), P=R^2+(10v+7)R+10W+1 and n=M(R^2-R+10W+9).

The exact run7 second-retention criterion holds since W full width, units <=6, and every mirrored pair w_i+w_(2l-1-i)<=7. In particular C0+v0<=10 and all other pairs <=9. Its formula simplifies to y=T^2(n)=11MP, with P a true palindrome. Unlike the {1,2} run7 sector, W contains high central stock. The symmetric raw coefficients of 10W+v have outer digits 1 and interior alternating 7,2 (at odd/even indices respectively); no carries. Thus
11(10W+v)=19(R/10-1).
Direct exact polynomial division gives
11P=Q(11R/10+11v+8).
So y=QH with H=M(11R/10+11v+8). This is a literal plus rank r -> minus rank r+1 acquisition, retaining the old plus factor at y, with genuine variable-width mixed payload and no artificial reembedding.

## 2. Exact subsequent retention for the whole monotone family
The symmetric raw tape s of y is (1+x)(1+x^r)P(x), length L=3r+2, no overflow. In the intermediate tape b=(1+x^r)P(x), b0=b_(L-2)=1, outer block W and its mirror, seams b_r=b_(2r)=8, central a_j=w_(2l+1-j-1)+w_(j-1)=w_(2l-j)+w_(j-1) for 1<=j<r. Outside seam all adjacent outer sums <=7 (odd=1, even<=6). s_r=9, s_(r+1)=9+w0>=10, s_(r+2)=8+w1=9. For 3<=j<=2l, s_(r+j)=9+w_(j-1)-w_(j-3), by the pair relation and odd digits1 (the first central sum formula applies through j=2l). Monotonicity gives s>=9. Remaining columns follow reflection, s_(2r+1)=9 and s_(2r+2)<=8. The actual normalization carry mask of y is exactly i=r+1..2r+1. In particular E=X^2 Q/9, rev(y)=y-99E, and z=T(y)=Q(2H-11X^2). y and z are not assumed palindrome-free from divisibility: y nonpal from E>0, and z nonpal from the next actual normalization below. n nonpal since n ends9 but T(n) ends0, unlike 2n; T(n) nonpal since positive and ends0.

For the raw reflected sums q_i of y, use q_i=2s_i+c_(i-1)+c_(L-2-i)-10(c_i+c_(L-1-i)), with zero out-of-range. Since l even and paired monotone even digits, w_even<=3 for i<l and >=4 for i>=l. Hence actual carry in adding y+rev(y) is on the low interval l+1..r, high interval 2r+2..3r-l. At i=r-1, q_i=2(1+w_(2l-2))+1>=11; at i=r, q=9 propagates; at r+1 q=2w0-1<=5 clears. At i=r+2..2r-1, q_i=2(s_i-9), so it is even, <=10, and equals10 only if some even-index jump is 1->6. That forces ALL even digits on each half to be 1 and 6 respectively, by monotonicity and complement; the unique position is i=r+l+1. No other central q initiates/propagates carry (all <=8); the reflected seam q_(2r+1)=9 has incoming0. Remaining upper/lower outer behavior follows the explicit symmetry. Thus z has nonzero actual carry and no overflow and is nonpal.

For f=T(z), Q retention iff Q divides 99 E2, E2=sum outgoing carry times 10^(L-2-i) for the addition forming z. Fold the carry indices mod m; reversal shifts/permutates residue indices and may swap parity. Folded coefficients are at most3, so the folded value lies in [0,Q/3] and is divisible by Q/99 exactly iff its digits are constant by parity (multiples j=0..33 of Q/99=(10^m-1)/99 are two-digit periodic words). The two outer intervals have exactly one representative per residue EXCEPT residue l (low interval residues l+1..m-1, upper interval residues 0..l-1). Central extra carry, if present, is at residue l. Consequently Q|f iff the even sequence makes the unique full jump 1->6. For every other monotone payload, Q is lost. This is an exact all-width carry criterion, not a finite scan.

## 3. The exceptional full jump: exact further cap growth, followed by a forced rank exit
For the unique maximal jump W=(X-1)(16X+11)/99, v=(X-1)(11X+61)/99. The two outer carry intervals plus the central extra give
E2=[100X^4(10X-1)+90X^3+X(X-1)]/9,
99E2=Q(110X^3-11X^2+11X).
Thus f=T(z)=QH_f, H_f=4H-22X^2-(110X^3-11X^2+11X)=(4400X^4+1010X^3+781X^2+101X+44)/9. f is nonpal by the actual nonzero no-overflow carry mask that forms it.

Write H_f=aB+D+1. Exact division gives
a=(440X^2+101X-10)/90,
D=(881X^2+101X+35)/9.
Both are integers, 1<=a<B, 0<=D<B and D>=a. a has r=m-1 digits. From X mod900=100 and X mod9000 in {100,1000} with l even>=2, a units1, D units5; a mod100X=(8101X-10)/90 in [90X,100X), D mod100X=(X+35)/9<10X. Thus a digit at l+1 equals9, D digit there0. The subtraction D-a has a genuine borrow, but no initial borrow. By run4 physical classification, D>=a can retain Q only with no borrow or alternating clear starting with a borrow (even m). Neither occurs. Hence Q does NOT divide T(f), at every such width. This is a delayed controlled rank exit after two exact higher-negative retentions, not an indefinite renewal. No conclusion about a higher-stride alias of T(f), nor its subsequent safety.

## 4. Next constructive obligation
Use this explicit exceptional f with cap a and remainder D to solve for a genuine higher signed factor or same-next representative of T(f), retaining physical center and endpoints. Alternatively drop monotonicity of the even and odd stocks in section1, preserving the exact alternating pair-sum relation 11(10W+v)=19(R/10-1), so the central carry tape can encode a nonuniform signed correction instead of the single missing residue l. Use the parity-folded carry condition to guide construction, not grid expansion. Aim for a repeatable increased-stride cap with an independent growing stock. No all-time safety or Lychrel existence claim.

Evidence: run8_check.py executed 18 selected representative cases (l=2,4,6,10,20,40; three stock choices), original integer reversal. SHA256 8423cc1ce5138bbc819ae8f58c36c088bd7d67ae8c06eac36ef6e174f4a24256. No Lean binary or Lean acceptance. All analytic derivations are unverified.
