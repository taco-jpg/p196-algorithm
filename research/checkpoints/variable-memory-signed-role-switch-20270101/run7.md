# Run 7 — complete second retention in the units-9 exit, and exponential-stock third/fourth obstruction

2027-01-01. Paper derivations only. Read current README, check.py, run6.md; checked #506 last six comments (latest 8291687506), Serotine cursor 22652, current MathWorld and OEIS. No accepted original decimal Lychrel existence proof found. No expanded finite grid. T(n)=n+rev(n) with true unpadded reversal throughout.

## 1. Exact second-retention criterion for all units-9 exits
Let r>=4, R=10^r, M=R+1, B=10W+9, 0<=W<R/10. Initial n=M(R^2-R+B). By run6, T(n)=10 M J where
v=rev_(r-1)(W) (padded), A=v-1, C=8R/10+W+1, J=R^2+A R+C.
If W=0, direct calculation T^2(n)=11 M(R^2+7R+1), a palindrome: the symmetric raw polynomial (1+x)(1+x^r)(1+7x^r+x^(2r)) has digits at most 9. Exclude this branch.

For W>0, J has width 2r+1, 0<=A<R/10, C<R; X=M J has width L=3r+1 (top1 and no possible overflow). Original reversal of 10X is rev(X), not 10 rev(X). Let c_i be physical outgoing binary carries normalizing (1+x^r)J(x), E=sum c_i 10^(L-2-i). Then
T^2(n)=M[10J+rev(J)]-99E.
Carries begin at r and E has at most 2r digits. Write E=R U+V, U,V binary r-digit blocks. M retention iff M divides 99(V-U). For even r, U=V by the bound; for odd r possible nonzero differences +/-M/11 have unique balanced binary alternating digits. The positive difference forces E0=1, impossible since the penultimate physical column is A_(r-1)=0; the negative difference forces E1=1,E2=0, impossible in the pure upper portion (a carry cannot restart). Thus U=V exactly.

Let t=v10(v). The terminal pure upper block has no carry at its final digit (A_(r-1)=0), so equality of the blocks forces c_(2r-1)=0. At i=2r the raw sum is 1+A_0, hence last-overlap carry iff t>0. If t>0, the last overlap and following t-1 pure-upper columns carry, then clear; if t=0 none do. Consequently U=V iff the first r overlap carries are precisely 1^t 0^(r-t). In digit notation C_i, v_i, necessary and sufficient conditions:
- t=0: C_0+v_0<=10 and C_i+v_i<=9 for every 1<=i<r.
- t>0: C_0>0 and C_i+v_i<=9 for every t<=i<r.
Proof: A=v-1 has trailing9s length t, A_t=v_t-1 and all higher digits equal v. A0+incoming0 initiates iff C0>0 when t>0; carry then persists through those9s. At t it clears iff C_t+v_t<=9. Thereafter no carry iff each sum <=9. t=0 follows from A0=v0-1 directly.
This is an exact classification including arbitrary W ending9, C carry increments and padding; no guess about the quotient's digit width.

On retention E=M(R-10^(r-t))/9. Reversal of J in three blocks gives rev(J)=10 R rev_r(C)+10 rev_r(A)+1; rev_r(A)=10W+R-11*10^(r-1-t). Substitution yields exact growing quotient:
T^2(n)=M H2,
H2=10R^2+[10(A+rev_r(C))+7]R+110W+11.
All such H2 end in 1; the physical trailing zero has been discharged. This is an exact return to the original rank, not an inductive rank-increase.

## 2. Entire full-width binary-positive payload sector: no safe fourth retention
Take W of width r-1 with every digit in {1,2}; let w_i be LSD-first. This gives 2^(r-1) independent payloads; second retention always holds by section1 with t=0, since C_i+v_i<=4 except endpoints. Define the actual palindrome
P=R^2+(10v+7)R+10W+1.
Here rev_r(C)=10v+R/10+8 and H2=11P. Set y=T^2(n)=11 M P.

Use the symmetric raw polynomial s=(1+x)(1+x^r)P(x) of length L=3r+2, no overflow (last digit1). For the intermediate (1+x^r)P(x), outer endpoints1, inner outer-block digits W and reverse(W), seam coefficients8 at r and 2r, central coefficients w_(r-1-j)+w_(j-1) at r+j for 1<=j<r. Therefore s_r=8+w_(r-2), s_(r+1)=8+w_(r-2)+w_0; reflected counterparts s_(2r+1)=s_r,s_(2r)=s_(r+1). Remaining central s_i in [4,8], outer s_i<=4. All carries are actual, including the even/odd true center, not just modular sums.

If w_(r-2)=1, the only outgoing carry positions are r+1,2r,2r+1. Reversed E modulo M is -1, so z=T(y)=2y-99E satisfies z=99 mod M: third retention impossible.

If w_(r-2)=2, the carry positions are exactly r,r+1,2r,2r+1. The normalized row y is nonpalindromic (reverse y=y-99E with E>0) and exact third retention is
z=11 M [2P-99 R/10].
Now compute raw reflected sums q_i of y from its actual normalized digits. Symmetry of s and this carry mask c gives q_i=2s_i+c_(i-1)+c_(i+1)-20c_i (out-of-range zero). The two seams have q_r=q_(2r+1)=1, q_(r+1)=q_(2r)=1+2w_0 in {3,5}; all outer q<=9 (no carries). Interior q_(r+2)=2s_(r+2)+1>=11, since s_(r+2)>=3+2=5. Thus the next physical addition forming z has a nonzero carry, supported ONLY in r+2..2r-1; it cannot overflow since q0=2. Hence z is nonpalindromic. With reversed carry E3=10^(r+1) D, D a positive binary integer of at most r-2 digits, the next actual row f=T(z)=2z-99E3. Since 0<99D<=11(10^(r-2)-1)<M and gcd(10,M)=1, M cannot divide f. This proves rank loss at fourth clock for every top2 payload; no safe fourth retention anywhere in this exponential-stock sector. For completeness f need not always be safe merely from E3>0 (which proves z nonpal, not f); the representative cases tested f nonpal. No all-width claim about f safety is needed or made.

## 3. Higher literal stride +1 excluded at the third-retained row, including gcd121
For top2 sector z above, eta in +/-1, M'=10R+eta. Put F=2P-99R/10 and g=gcd(11M,M'). Then M'|z iff M'/g | F, equivalently
g[202-41eta+200(10W-eta v)]=j(10R+eta)
for some integer j, by multiplying F by 100 and reducing modulo M'. Here W,v in [(R/10-1)/9,2(R/10-1)/9].
For eta=+1, g=1 or11, 0<j<5g and j=161g mod200. Both impossible. For eta=-1, g in {1,11,121}; 2g<j<4.9g for r>=4 by the above digit bounds; j=-243g mod200. g1 and g11 impossible. g121 forces j397, the only residue197 mod200 in (242,592.9). Rearranging gives
242(10W+v)=397*10^(r-1)-298.
Reducing modulo10 forces units(10W+v) in {1,6}, contradicting v units=w_(r-2)=2. Thus neither higher signed factor occurs at the third-retained row. This includes the high 11-adic gcd exceptional widths, not just coprime cases.

## 4. No same-width carry-free plus-stride +1 alias of y's next row
For same input width L, equality of T values implies equality of raw reflected-sum tapes. Proof: a symmetric zero-value difference w_i with |w_i|<=18 has signed normalization carries k_i with |k_i|<=2, k_-1=k_(L-1)=0, w_i=10k_i-k_(i-1). Symmetry gives 10(k_i-k_(L-1-i))=k_(i-1)-k_(L-2-i), hence reflected equality on both sequences by |RHS|<=4. Combining gives period2 and boundary zeros k0=k1=0. All w_i=0.

For y from top2 sector, its reflected sum q above cannot be the tape of a same-width input n'=(10^(r+1)+1)H' with carry-free factor normalization: such a raw tape would be divisible as a polynomial by 1+x^(r+1), but its constant folded coefficient is q0-q_(r+1)+q_(2r+2)=2+2(s_(r-1)-w0)>0. This is an exact alias exclusion restricted to carry-free normalization, not all aliases; different input widths and physical nonzero carry aliases are open.

## 5. Next obligation
Use full criterion section1 outside binary-positive W: seek high-central or mixed digits yielding a genuine long carry spill and a rank-changing second or third output. Instead of repeating the eliminated top2 finite branch, solve the exact congruence for H2 with the actual digit-pair inequalities on C,v, and allow same-next aliases with nonzero carries and true growth width. In particular the units9 branch has a terminal zero discharge that changes the recentering but supplies no rank increase on its own. A global return to the exceptional spill class at strictly increased r with nonpalindromic intermediate rows is still required. No existence claim.

Evidence: run7_check.py executed 52 selected representative cases (32 second retention, 20 third/fourth, plus four B=9 boundary equalities); widths 4,5,8,22, no search grid. SHA256 6b6ee8ae6adce7b7a23259bafbf5c1941c8ec5aa03f9275d38b928ed15abae10. Lean executable unavailable (command -v lean empty); no Lean acceptance, no sorry/admit/native_decide. All analytic arguments paper-only.
