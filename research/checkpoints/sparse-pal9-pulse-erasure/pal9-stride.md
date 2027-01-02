# Sparse palindromic pulse: exact lower-rank Pal9 alias and four-clock reset into a pure S9 component

This finite component bridge combines the signed-cap erasure mechanism of the independent mixed-pulse lane with the literal stride-palindrome selector. It is not an unbounded component or an all-time proof.

Take even s>=4, odd k>s, ell>=2 satisfying 5k-1=(4ell+1)s. Put i=(k-1-s)/2, X=10^k, Rk=(X-1)/9, q=2k-1, Q=10^q, Y=10Q^2, H=6k-2, R=QY=10^H. The condition implies i>=2. Let W=10^i+10^(i+s), a=xRk, b=(9-x)Rk+X/10 (1<=x<=8). W is a k-place padded palindrome, two isolated ones at spacing s. Actual N_v=(R-1)(aY-b+vQ), with v=-5W, and N_0 the same expression with v=0.

## True raw polynomial and Pal9 rank s

Write U=aY-b+vQ, A=U-1, D=digits(A)=5k-1. Since D<H, N_v consists of A followed by the H-place digit complement of A (A padded by leading zeros to H). The digit polynomial low-first is (z^H-1)A(z)+9R_H(z), where R_H=sum z^j, j=0..H-1. Reflection gives exact full raw polynomial
T=(z^H-1)(A(z)-A*(z))+9(1+z^D)R_H(z),
where * reflects the D-place word.

At v=0, A0 is the word (a-1) | 9^(3k-1) | reverse(a-1), literally palindromic: b=(9-x)Rk+X/10, whose k-digit complement is reverse(a-1). At v=-5W, only the two middle 9 digits of A0 at positions q+i,q+i+s (LSD-first) become4, because the normalized blocks are (a-1) | (10Q-1-5W) | (Q-1-b). Consequently
A-A*=5(z-1)z^q W(z)
and W(z)=z^i(1+z^s). Set p=q+i=2ell*s-1. The exact stride quotient T/(1+z^s) is
P(z)=9 R_H(z) sum_{j=0}^{4ell}(-1)^j z^(js) + 5(z^H-1)(z-1)z^p.
The baseline coefficients are 9/0 alternating s-blocks until D, then9 until H-1, then their reflection. Here D=(4ell+1)s<H. At the only noncentral corrections p,p+1 and their reflected sites H+p,H+p+1, the baseline values 0,9 become5,4 (reflected4,5), since p is the last place of an odd block. Every coefficient is therefore an ordinary digit0..9. The leading and units coefficients are9, and P is a genuine palindrome of length H+D-s. The literal source M=10^s P(10) has true width H+D=11k-3, endpoints9 and0, and exactly the same folded raw word, including actual even center, as N_v. Thus f(M)=f(N_v) literal numerical equality.

## Exact original four clocks and pulse erasure

For a generic cap U=aY-b+vQ, let d=digits(a), and let L=d+4k-1 be the true width of U-1. Here U<R and U-1 has width L, with every block below aY separated. Since N=(R-1)U, its literal high/low blocks are U-1 and the H-digit complement of U-1. Exact ordinary reversal gives f(N)=(R-1)[U+10^L-rev_L(U-1)].

For b>=0,v<=0, U-1 splits into (a-1) | (10Q+v-1) | (Q-b-1); each lower block has true padded width q+1 and q. Reversing their complements gives
a_new=a+rev_d(b), b_new=b-10^d+rev_d(a-1), v_new=v+10rev_d(-v).
For b<0,v>=0, the blocks of U-1 are a | v | (-b-1), all padded as above; direct reversal gives
a_new=a+10^d-rev_d(-b-1), b_new=b+rev_d(a), v_new=v-10rev_d(v).
All reversals here use exactly d-place padding. Every v used is within d digits, as i>=2.

The two branches yield these exact cap rows, valid also with W=0:
(a,b,-5W),
(X,-1,45W),
(11X,0,-495W),
(11X,-99,5445W),
(22X,-88,0).
Their d values are k,k+1,k+2,k+2,k+2. In particular rev_k(5W)=5W, rev_(k+1)(45W)=54W, rev_(k+2)(495W)=594W, rev_(k+2)(5445W)=5445W/10. These are exact disjoint polynomial digit concatenations (spacing s>=4): the padded k-place W is reciprocal, and the 4-digit palindromic kernel5445 has nominal convolution width k+3 but leading and trailing padded zeros permit the k+2 reversal and division by10. Also rev_(k+2)(11X-1)=100X-99 and rev_(k+2)(98)=89X. Hence both the nonzero pulse and pure v0 reach the identical literal N4=(R-1)(22XY+88), actual calendar GGFF and width 11k-3 -> 11k-1. Bounds L<=5k+1<H and all signed blocks strictly smaller than their radices follow immediately from k>=11 and d<=k+2.

Safety: source M is nonpalindromic by endpoints. For the first three cap steps U_new != 2U by the separated leading coefficient (a_new!=2a); at step four the nonzero constant difference -110 and nonnegative pulse make U_new-2U strictly negative. Thus N0..N3 and the v0 counterparts are nonpalindromic. Final A4=22XY+87 has true width L=(k+2)+4k-1; A4+rev_L(A4)=100XY+109>10^L-1, so N4 is nonpalindromic (a palindrome in this factor shape would require A4+rev(A4)=10^L-1). The pure source has exact raw 9^(5k-1)18^((k-1)/2), with actual even center, which is the existing S9 role of parameters M=5k-1,t=k-1. This is an exact nonuniform Pal9 rank-s to pure S9 common-future edge. Physical widths of both sources are equal; no same-family width-drifting loop is established.
