# Arbitrary one-clock factor-rank multiplication by clustered binary palindrome

Let k≥4, j≥2, Q=10^k, M=Q−1, H=1+Q+...+Q^(j−1)=(10^(jk)−1)/M. The theorem below constructs actual positive decimal nonpalindrome N with original reverse-add N' also nonpalindrome, width+1, M|N and MH∤N, but MH|N'. The multiplier j of the exponent is arbitrary. This is a finite rank gain, NOT an all-time renewal.

## General signed borrow identity
Let W be any positive decimal coefficient of n true digits, L=n+k. Write padded digit polynomial W(X). N=M W has true length L or L−1. Signed coefficients a_i=w_(i−k)−w_i, with zero padding, evaluate to N. Normalize by bits b0=0,b_(i+1)=[a_i−b_i<0], decimal digits d_i=a_i−b_i+10b_(i+1); b_L=0. Let J(X)=sum b_(i+1)X^i, i=0..L−2; D(X)=(X^k−1)W(X)+(10−X)J(X). Reversing in length L yields at X=10
R_L(N)=−M R_n(W)+99B, B=R_(L−1)(J).
This uses actual padded reversal, so ordinary reverse-add is
full width L: N'=M(W−R_nW)+99B;
short width L−1: N'=M W +[−M R_nW+99B]/10.
No different reverse operation is substituted.

Suppose nonzero digits of W form finite clusters of diameter<k, with strict gap >k from the last nonzero of one to the first nonzero of next. (Strict >k required; exact-k weighted contact not claimed.) Within each cluster all negative signed births occur before any positive death, and the following cluster starts strictly after preceding deaths. Borrow latch is1 from its first birth through just before its first death k positions later, then0. Let A mark lowest exponent of each cluster, C=R_n(A) padded n digits. Thus J=A*(10^k−1)/9, B=C*(10^k−1)/9. For pal W, C exactly marks highest exponent of each cluster by reflected geometry. Therefore
full: N'=11M C;
short: N'=M(9W+11C)/10.
For binary pal W with isolated endpoint1, short case D=W−C has units0, and W'=(9W+11C)/10=2C+9 D/10; the two supports do not intersect by highest-marker selection and separated clusters. Literal quotient W' uses digits0/2/9, with leading and units2. If D nonzero then N'=2N−(11/10)M D<2N, so reverse N≠N (actual source nonpal).

More generally for binary palindrome W without separated-cluster restriction, window coefficients s_i=sum_{t=0}^{k−1} w_(i−t) have signed derivative a_i=−(s_i−s_(i−1)); borrow b_(i+1)=1 on increase,0 on decrease and propagates on equality, so 0≤b_(i+1)≤s_i. J≤WR_k coefficientwise, R_k=(10^k−1)/9. After reversal B≤WR_k because W palindrome and symmetric convolution. E=WR_k−B≥0. Full N'=11N−99E; short N'=2N−99E/10. E=0 iff each k-window contains at most one 1 (if all s≤1 then b=s by induction; if any s≥2, bit borrow< s). This broader identity is used only to explain overlap defect, not to claim general recurrence.

## All-j construction
Make W palindrome about exponent axis P, a multiple of jk. A mirrored cluster pair centered at e has digits at e+α and P−e−α for offset set T. Its C marks e+maxT, P−e−minT. Work modulo H (10 coprime H, 10^(jk)=1). A pair of type T centered at residue r contributes
W: sum_{α∈T}(10^(r+α)+10^(−r−α)),
C: 10^(r+maxT)+10^(−r−minT).
The NEGATIVE of any such pair residue contribution in both W and C can be realized by j−1 ordinary positive pairs at residues r+a k for a=1..j−1: the sums over all j ordered powers Q^a and Q^(−a) vanish modulo H. These are real bit clusters in the source; no negative digit inserted.

Fix r=1 and S=10+10^(−1) modulo H. Use 20 positive mirrored T={−1,0,1} pairs at residue r, and 20 negative-equivalent mirrored T={−1,1} pairs at residue r (j−1 ordinary pairs each). The difference adds exactly S to W and zero to C for each copy because endpoints agree. Add 9 negative-equivalent singleton pairs T={0} at residue r; they contribute −9S to both. Finally endpoints 0,P are singleton ones contributing2 to W,C; add one negative-equivalent singleton pair at residue0 to cancel. Total left cluster pairs Lc=20+30(j−1)=30j−10. Thus
W ≡ 11S, C ≡ −9S (mod H);
10W ≡1111 nonzero mod H (H≥10001), and 9W+11C≡0.
Hence H∤W but H|W'=(9W+11C)/10.

Explicit separation: list 20 times one positive triple at residue1, followed by j−1 negative-equivalent endpoint-only pairs at residues1+ak; then nine copies of j−1 singleton pairs at residues1+ak; finally j−1 singleton pairs at residues ak. Each residue lies in [0,jk). At list position t=0..Lc−1 choose e_t=2jk(t+1)+residue_t, axis P=4jk(Lc+2). Add the mirrored cluster about P−e_t. Add actual endpoint singletons0,P. Consecutive centers in left half have gap≥jk+1, so cluster gaps≥jk−1>k for k≥4,j≥2. Right half reflected, middle gap and endpoint gaps strictly larger. All diameters≤2<k. Thus all digits literal0/1 and no cluster interference. Nearest nonendpoint digit to either endpoint is ≥2jk≥4k away.

W has n=P+1 digits, W=10^P+R with 0<R<10^(P−4k+1) by endpoint gap, so (Q−1)R<10^P. Consequently N<10^(P+k), and N≥(Q−1)10^P≥9·10^(P+k−1), true width P+k (=L−1). W' begins and ends2 and other digits separated far from both ends, so 2·10^P≤W'<2·10^P+10^(P−4k+2); hence 10^(P+k)<M W'<2·10^(P+k), true width P+k+1 and leading1. Its units8 (M*2 mod10), nonpal. W includes triple clusters, so D nonzero and source nonpal by formula. Thus actual original G maps N exactly to N'=MW'. Source M|N but MH∤N, target MH|N'. These are literal divisibility, not merely same-folded alias.

Independent literal numerical replay on 8 (k,j) pairs recomputes true reversal, complete signed borrow bits, all separations, widths, pal tests, exact quotient/marker algebra and both divisibility decisions. Source widths1668..16745. All eight pass.

## Immediate pal quotient reentry obstruction
A transformed source triple gives literal block2099 at exponent e−2, and reflected triple also gives2099 at P−e−2. Product by M gives k+4 digits 2098·9^(k−4)·7901 at each location. These product supports remain separated (original gaps≫k). At position e−2, emitted low digit1 faces zero one past reflected product block high endpoint, since true width P+k+1. Thus a genuine folded ordinary pair has raw q=1. For any full-width factor (10^r−1)·U with pal quotient U (arbitrary decimal digits), its signed raw coefficients antisymmetric; paired actual digit sums are −(two incoming borrow bits)+10(two outgoing borrow bits), hence palette contained in {0,8,9,10,18}. No same-folded full-pal factor alias at immediate target (any rank). If such product short, quotient leading/units1 (otherwise full), actual leading9 by short-width bound and units9, head q0=18; immediate target head q0=9. No short-pal samefold alias either. Cross-width original F/G same-next requires source heads1,11 (previous exact known theorem), so target q0=9 fails. Literal quotient after rank jump generally dense, e.g. for k4,j2 begins19998000... and ends...199980002. No repeated rank gain established.

Independent root verified whole packet SHA and literal checker replay for all8 parameter pairs. No recurrence.
