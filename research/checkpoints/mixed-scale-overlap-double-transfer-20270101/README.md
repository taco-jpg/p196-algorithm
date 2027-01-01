# Mixed-scale overlap absorption and two successive actual rank doublings
Status: proved finite arithmetic identities and actual three-clock family, not all-time Lychrel existence. Python independently executed; Lean draft not compiled locally.

Let B=10^b, r>=2, K1>=1, Kj>=0 (j>=2), sum K_j<=B. D=K1-1, P=sum K_j(B^j-1). Its normalized base-B digits high-to-low are [K_r,...,K_2,D,B-sum K_j], padded to r+1 blocks. Write h_j=R_b(K_j), e=R_b(D)-D, s=R_b(D)+sum_{j>=2}h_j-R_b(sum K_j-1). Exact identity:
B^(r-1)P+R_((r+1)b)(P)
= B^(r-1)(B^2-1)+sum_{j=2}^r (B^j-1)(B^(r-1)K_j-B^(r-j)h_j)+B^r s-B^(r-1)(B-1)e.
Proof: normalize P by collecting its base-B polynomial; reversal of low block uses R_b(B-1-x)=B-1-R_b(x), giving (B-1-D-e-sum h_j+s)B^r+(D+e)B^(r-1)+sum h_j B^(r-j). Substitute, collect each K_j and h_j, and combine the rank-one component into B^(r-1)(B^2-1). If c_i are the incoming carries in D+sum K_j (j>=2), then s=99 sum_{i=1}^{b-1} c_i 10^(b-1-i), by reversing the decimal digitwise addition equation. The e=s=0 transfer absorbs rank one into an already occupied rank-two layer, with arbitrarily many higher-rank signed terms.

## Two doublings, all odd b
Set n=2b, c_i=1 for i mod4 in {0,1}, 0 otherwise; d_i=7 if c_(i+1)=1 else 2; X=sum_{i=0}^{n-1}d_i10^i. For b odd, c_n=0, c_i=c_(n-1-i), and d_i+d_(n-1-i)=9. Hence R_n(X)=10^n-1-X and Y=2X+1 has digits 4+c_i, a true n-digit palindrome.
Let H=floor(X/B), D=1 for b=1 else 10^(b-1)+1, K=D+1. D is pal, D+H carry-free, K+H<=B, X=BH+B-1-R_b(H).
Take P=K(B-1)+H(B^2-1). In one padded 4b-digit band define
Q0=BP, Q1=(B^2-1)(X+1), Q2=(B^2-1)(Y+1), Q3=B^4-1.
Q0+R_(4b)(Q0)=Q1 by the overlap identity. For 1<=A<=B^2, exact reversal R_(4b)(A(B^2-1))=(B^2-1)(B^2-R_(2b)(A-1)). Consequently Q1 reverses to itself, Q1+R(Q1)=Q2, and Q2+R(Q2)=Q3. All bands fit width 4b. True rank b to 2b to 4b in three clocks.

Classification: if X is width-2b anti-pal, Y=2X+1 fits and is pal, the doubling carry equation implies by parity c_i=c_(n-1-i), then 4d_i-18=10(c_(i+1)-c_(n-i)). Thus d_i in {2,7}, c_1=1 and c_(i+1)=1-c_(i-1). c_n=0 forces b odd, and X is unique for that b. This excludes only an immediate repeat of this aligned two-clock route at even rank.

## Synchronized original decimal realization
Choose any finite nonempty list of odd scales b_j. Set a_1=6, a_(j+1)=a_j+4b_j+1, L=2a_(k+1)+1. Assign mirror bands of width 4b_j with low positions a_j and L-4b_j-a_j. Caps (high,low) at clocks t=0,1,2,3 are (129880,198701), (237771,287622), (464553,465354), (918117,820818).
N_t=A_t*10^(L-6)+C_t+sum Q_(j,t)*(10^a_j+10^(L-4b_j-a_j)).
All bands disjoint; actual width L because A_t has six digits. Reversal interchanges mirror bands exactly, and the cap sums are A_(t+1)=A_t+R_6(C_t), C_(t+1)=C_t+R_6(A_t) without inter-band carries. Thus three literal reverse-add steps. A_t != R_6(C_t) guarantees all four N_t nonpal, even when inner packets are pal.
For b=(1,3):
1298802160027710162100000027710162100002160198701
2377712772027722772277200027722772277202772287622
4645535544055445544554400055445544554405544465354
9181179999099999999999900099999999999909999820818

Independent Python run: 1200 guarded overlapping identities and 25 synchronized families, 75 literal clocks passed. At the next clock caps become 1736145 and 1532637; rank-four packets also overflow their bands. No global moving width/phase closure or bounded-root arbitrarily deep family proved. The even-rank classification is not a no-go theorem for other role exchanges.
