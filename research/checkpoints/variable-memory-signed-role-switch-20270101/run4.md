# Run 4 — complete physical borrow-retention classification through full cap, and alternating clear rank-exit obstruction

2027-01-01. Paper proof, original decimal reverse-add throughout. Not Lean checked or an existence proof. Read current main README/check.py and run3.md, checked issue #506 (no accepted P196 solution), Serotine through event 22638 and current public MathWorld/OEIS. No enlargement of a finite search grid. Unlike run3, this treats ALL physical subtraction borrow tapes with cap a<Q, including terminal spill and loss of true width of the leading cap.

## 1. Exact global one-step recentering

Put Q=10^m, m>=2, K=aQ+D, 1<=a<Q, 0<=D<Q, n=(Q-1)(K+1), k=digits(a)<=m, p=10^k, b=rev_k(a), and t=v10(a). Let f_i in {0,1} be the actual outgoing borrow in the ordinary m-digit subtraction D-a, with f_-1=0. Set
 E=sum_(i=0)^(m-2) f_i 10^(m-2-i).
Define F=(a+p)Q+D-p rev_m(D)-b, with padded reversals used only in algebra for exact actual digit blocks.

Case I, D>=a: actual high-to-low blocks [a | D-a | Q-1-D], widths k,m,m. With f_(m-1)=0,
 rev_m(D-a)=rev_m(D)-(Q/p)b+99E.
 Hence original T(n)=(Q-1)(F+1)+99pE.

Case II, D<a and a not a power of ten: actual blocks [a-1 | Q+D-a | Q-1-D], widths k,m,m. Here f_(m-1)=1. Ordinary digit subtraction gives
 rev_m(Q+D-a)=rev_m(D)-(Q/p)b+99E+10,
and rev_k(a-1)-b=p-11*10^(k-1-t).
Consequently T(n)=(Q-1)(F+1)+99pE+11p-11*10^(k-1-t).
The +10 and the last two terms cannot be ignored: they are the true boundary borrow and recentering correction. Proof of reversal correction: for each digit, raw w_i=d_i-a_i=B_i-10f_i+f_(i-1). Reverse weighted sum gives rev(w)=rev(B)-99E-10f_(m-1). All borrows are uniquely fixed by the original digits.

Case III, D<a and a=10^(k-1): top block a-1 has width k-1 (zero width if a=1, necessarily D=0). The actual reversal multiplier is a, NOT p. B=Q-a+D has disjoint top nines and lower D; rev_m(B)=rev_m(D)+Q/a-1. Thus
 T(n)=(Q-1)(K'+1), K'=(2a-rev_(k-1)(D))Q+D+1.
This also holds at a=1,D=0 (empty reversal 0, source Q^2-1 is palindrome). This exact width-drop case always retains factor. For k>1 the source is not necessarily palindrome.

## 2. Complete classification of literal retention of Q-1

All cases below are iff statements for divisibility of the actual T(n). No claim that retention implies nonpalindromicity.

I (D>=a): Q-1 divides T(n) iff
 - all f_i=0, or
 - m even and f_i=1 for even i, 0 for odd i (alternating clear).
Indeed gcd(99,Q-1)=9 for m odd and 99 for m even. Since 0<=E< Q/90, in the odd case E<(Q-1)/9, so E=0. In the even case E<2(Q-1)/99, so E=0 or E=(Q-1)/99. The latter has the exact binary decimal expansion 101...01, corresponding to the stated tape. Each fresh initiation requires a nonzero cap digit. Thus alternating clear forces k>=m-1. For it, K'=F+p.

II (D<a, a not a power of 10): Q-1 divides T(n) iff
 - f_i=0 for i<t, f_i=1 for i>=t (unbroken terminal run), or
 - m even, t=0, k=m, and f_i=0 for even i, 1 for odd i (alternating spill).
Proof: cancel the power of 10 in the correction and then 11; exact congruence
 9E+1 = 10^(m-1-t) (mod M), M=(Q-1)/gcd(11,Q-1).
Let P=10^(m-1-t). Since 1<=9E+1<=Q/10, for odd m only equality P is possible. For even m, M=(Q-1)/11, so 9E+1=P+jM with j in {-1,0,1}. j=0 gives E=(P-1)/9 and terminal-run tape. j=1 with t=0 exceeds Q/10; with t>=1 it puts a 1 at leading digit of E (since E=(P-1)/9+(Q-1)/99, no digit carries), contrary to f_0=0 because a_0=0. j=-1 impossible for t>=1 since P<M. With t=0 it subtracts the alternating 101...01 from all ones, leaving 010...10, and f_(m-1)=1 gives alternating spill. A new borrow at m-1 requires k=m. In terminal run, correction=11*10^(k-1-t)(Q-1), so K'=F+11*10^(k-1-t). In alternating spill correction=(Q/10)(Q-1) (k=m, t=0), so K'=F+Q/10.

III always retains by direct width-corrected identity. Hence apart from precisely the above physical tapes, old rank is lost; there are no hidden signed-gauge retention cases up to cap width m.

## 3. Uniform cap growth through all retained cases

For every case with literal retention, let a',D'=divmod(K',Q). Then a'>=a, and every nonzero-borrow case has a'>a. Equality can never occur on two successive retained steps while 1<=a<Q.

Proof: for cases I/II write D=pX+L, R0=rev_(m-k)(X) (0 if k=m), F=(a+p-rev_k(L))Q+D-b-pR0. Thus a'=a+p-rev_k(L)+floor((D-b-pR0+c)/Q), with c=0,p,11*10^(k-1-t),Q/10 respectively in the four retained tape cases. Case I borrow-free: floor is -1 or 0 by D>=0, b<=p-1, pR0<=Q-p; equality forces L=p-1 and floor=-1. Then D' mod p=p-1-b<p-1, so equality cannot repeat on a retained next step (k unchanged). Case I alternating clear with k=m-1: p=Q/10, R0=X, remainder numerator p+L-b lies strictly between 0 and 2p, so floor=0, strict growth. With k=m, numerator D-b+Q>0, again strict. Case II: D<a<p, X=R0=0, L=D<=p-2, so a+p-rev_k(D)>=a+2. The correction c>=0 implies numerator D-b+c>-Q, floor>=-1, hence strict growth in both cases. Case III direct formula has a'>=a+1 and D+1<Q (since a<=Q/10). Thus in at most 2(Q-a) successive retained steps, either old factor is lost or a>=Q, i.e. a genuinely larger than m-digit cap enters. This extends run3 beyond borrow-free stock, and gives a complete exit dichotomy without bounded quotient assumption within the analyzed sector. Not all-time safety and not rank renewal.

## 4. New obstruction: near-full alternating-clear branch cannot amplify to either literal +1 signed rank

Assume m even >=4, k=m-1, p=10^k, Q=10p, D>=a, and actual alternating-clear tape. Write D=pX+L. All even indices i<k have L_i<a_i and odd indices have L_i>a_i (strict to clear an incoming borrow). In particular L's top digit l<=8 and a >=(l+1)p/10. The exact next quotient from sections 2–3 is
 T(n)=(Q-1)(A Q+Y+1), A=a+p-rev_k(L), Y=p+L-rev_k(a),
where 0<A<2p and 0<Y<2p.
Let u_i=a_i-L_(k-1-i), U=val(u), V=val(reverse(u)); then A=p+U, Y=p-V. The actual rank-retained output cannot simultaneously have either 10Q-1 or 10Q+1 as factor.

Minus target: gcd(Q-1,10Q-1)=9; since 10Q=1 modulo reduced M_-=(100p-1)/9, necessity is A+10(Y+1)=0 mod M_-. Its value is strictly positive and <2M_- (upper bound 22p-1), hence it equals M_-. Rearranging,
 U-10V=(p-1)/9-10.
The LHS is an anti-reflected signed coefficient tape on indices 0..k, each coefficient in [-18,18] (endpoints in [-9,9]). RHS is a digit tape with k-1 ones (all indices 0..k-1 except index1), coefficient sum k-1>0. For any such anti-reflected tape v of equal value to a tape y with |y_i|<=1, prefix carries c_i are integers with c_0=c_(k+1)=0, and |c_i|<=2 by v_i=y_i+10c_(i+1)-c_i. Reflection gives 10(c_(i+1)+c_(k+1-i))=c_i+c_(k-i)-y_i-y_(k-i), RHS abs<=6, hence all reflected carry sums vanish. Summing gives sum y=0, contradiction. This is an arithmetic proof, not a grid.

Plus target: gcd(Q-1,10Q+1)=11 (m even), M_+=(100p+1)/11. Necessity 10(Y+1)-A=0 mod M_+. Value >-2p; using L< (l+1)p/10, a >= (l+1)p/10, rev_k(a)>=1, rev_k(L)<=p-1,
 10(Y+1)-A <= 18.1p-11 < 2M_+.
Thus only 0 or M_+ possible.
- If 0, U+10V=9p+10, impossible modulo11: LHS is a symmetric signed tape of degree k odd, hence divisible11, RHS is 1 mod11.
- If M_+, U+10V=(109-p)/11. Even when this is divisible11 (k=10 mod11, so the modular test alone is insufficient), physical coefficient bounds exclude it. Negate the tape: v symmetric of degree k, each |v_i|<=18, endpoint |v_0|=|v_k|<=9. Its value would be positive B=(p-109)/11, ending in digits 81 and with padded digits at k-1,k both 0 since B<p/10. Normalize signed coefficients to canonical decimal digits d_i, outgoing signed c_i=floor((v_i+c_(i-1))/10), c_-1=0, c_k=0. Inductively -2<=c_i<=1. Top equation 0=v_k+c_(k-1) yields v_0=-c_(k-1) in [-1,2]; units d_0=1 forces v_0=1, c_0=0, c_(k-1)=-1. At index1, v_1=8+10c_1. At reflected index k-1, v_(k-1)=-10-c_(k-2) in [-11,-8]. These cannot agree: possible v_1 are -12,-2,8,18. Contradiction.
Thus even the unique long alternating clear tape at the penultimate cap width fails both direct higher-rank increment tests. Does not exclude higher increments, aliases with actual overlap, or delayed exits. No nonpalindrome claim about all rows in the classified sector.

## 5. Next task
Use exact case II terminal-spill and alternating-spill exit corrections at full cap k=m, or rank-losing nonuniform tapes, to build a controlled larger-stride renewal. At k=m the next cap may exceed Q, requiring a second independent high block rather than reusing a small-cap assumption. Need physical simultaneous factor acquisition or an actual same-next alias plus safe intermediate rows; literal rank retention alone is not an invariant. For near-full alternating clear, m+1 in both signs is now ruled out, so do not repeat that branch. Analyze m+2 or full-cap spill, and test whether the nonuniform carry residue can drive genuine higher-rank reembedding with independently growing quotient stock. Preserve all exact boundary terms and true center.

## Evidence
run4_check.py executed in Python 3: 14 selected physical classification cases plus 4 selected arbitrary-width alternating clear rank-exit controls (m=4,8,22,44). 18/18 PASS; no finite-grid enlargement or seed search. SHA256 cc312fb975419e14dbdaffca93e14afe45ba69f4ff1b41cc0f854cd7945955cf. No local Lean executable; no Lean kernel verification, no axioms audit, no solution claim.
