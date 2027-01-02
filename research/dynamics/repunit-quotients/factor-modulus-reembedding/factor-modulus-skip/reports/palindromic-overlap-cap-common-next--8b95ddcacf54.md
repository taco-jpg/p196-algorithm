# Arbitrary palindromic overlap cap: exact rank+j common-future bridge, and canonical first-contact scope

Let Q=10^r,r≥3. Let actual n=(Q−1)U with overlap U=uQ+v, 1≤u≤9,u<v<Q. Write D=v−1 padded to r digits. Literal n digits are u | M_r | L_r with M=v−u−1=D−u, L=Q−v=Q−1−D. True width2r+1. For R(D)=padded reversal across r digits,
rev(n)=10Q·(Q−1−R(D))+10R(D−u)+u.

If subtracting u from D needs no borrow, R(D−u)−R(D)=−u10^(r−1); hence f(n)=(Q−1)[(u+10)Q+v−10R(D)−u], exactly Φ(U−1)+1 times Q−1 (Φ cap reversal in true width r+1).
If borrow reaches position j≥1 (first nonzero higher digit), R(D−u)−R(D)=(11−u)10^(r−1)−11·10^(r−1−j). Hence
f(n)=(Q−1)A−11(10^(r−j)−1), A=(u+10)Q+v−10R(D)+11−u.
For r≥3 and 1≤j≤r−1, this residue is nonzero modulo Q−1 (if j≥2 it is strictly smaller; if j=1 equality11(10^(r−1)−1)=Q−1 only r=2, and magnitude <2(Q−1)). Thus factor retention precisely no borrow on this overlap.

## Positive common-next rank+j bridge
Suppose D=10T+(u−1) where T is a palindrome padded to r−1 digits (possibly zeros; borrow j must exist due v>u). Then R(D)=(u−1)10^(r−1)+T. Consequently A=11(Q+1), and f(n)=11Q²−11·10^(r−j). This is actual original literal numeric equality with no heuristic.

If j|r, B=10^j, Y=Q/B, then the canonical source
N_next=(BQ−1)·(Q−1)/(B−1)
is a plain positive repunit cap at new rank r+j. Its cap L0=(Q−1)/(B−1) decomposes as D0=L0−1=B(1+B+...+B^(r/j−2)), with padded reversal D0/B; true length D0 is r−j+1, and D0−rev D0=Y−1. In disjoint cap formula f((BQ−1)(D0+1))=(BQ−1)(10·Y+Y−1+1)=11Y(BQ−1)=11Q²−11Y. Thus sources have common literal next. Both sources truly nonpal: n has lead u and units10−u, so outer mismatch unless u=5. For u=5, n digits u | (10T−1)_r | (Q−u−10T)_r. High second digit is the first padded digit t of palindrome T (subtract1 from units-zero 10T cannot change that top digit, since r≥3; if T has leading zeros it remains0), low second digit is 9−t (complement of T units). They are unequal. Canonical N_next has lead1 and units9. Their common next need not be safe, so this is a coalescent role bridge, NOT a completed all-time renewal. Arbitrary pal T erased exactly, not a fixed collar search.

## Necessary/sufficient equal-width target criterion
For a proposed canonical shift g≥1 dividing r, target's next is 11Q²−11·10^(r−g). Factor-retaining source cannot match (target modulo Q−1 =−11(10^(r−g)−1) nonzero). For a borrow source above, equality of residues gives 11(10^(r−j)−10^(r−g)) ≡0 mod(Q−1). Both exponents in1..r−1, so if unequal, cancel the smaller power10 and get divisor of nonzero 11(10^a−1),1≤a≤r−2, strictly less Q−1. Therefore j=g. Equality then requires A=11(Q+1), equivalent to 10R(D)=D+(u−1)(Q−1); low units force D=10T+(u−1), and exact reversal gives T=rev_(r−1) T.

If v≤u, equal-folded with canonical target impossible: v0 has raw head<10, v>0 has leading u−1 and units10−v, so to match target q0=10 requires v=u−1. Then middle block Q−2 and last Q−(u−1) give second raw18, whereas target second raw9. True width and padding literal.

## Obstruction for approach through disjoint/retained Φ
At first overlap from D_prev width r, Φ(D_prev)=Q+D_prev−rev_r D_prev, so leading u1, tail D=D_prev−rev D_prev positive (zero gives n=Q²−1 pal). Desired tail D=10T with padded T palindrome length r−1 implies E reverse difference divisible10, forcing equal outer source digits. Divide10, remove matching outer source digits, while T has leading0 because remaining reverse-difference width≤r−2; palindrome forces trailing0. Repeatedly strip both symmetric zero padding and matching source outer pairs. This forces T=0 eventually, contradiction. Thus no positive desired cap at first overlap.

If previous overlapping cap remained factor-retaining, Phi at width r+1 is exact as above. Desired D_full=uQ+10T+(u−1) would be Φ(D_prev)=10Q+D_prev−rev D_prev below10Q. Positive reverse difference E=rev D_prev−D_prev=(10−u)Q−10T−(u−1). For u1, E units0 forces equal outer source digits, so E<Q contrary E≥8Q. For u≥2, units11−u imply raw last signed skew coefficient either11−u positive or1−u negative; positivity of E and antisymmetry require latter, since leading raw negative would dominate lower. Leading raw digit u−1 is normalized to u−1 or u−2 by borrow. Literal E leading at index r is9−u. Only equality u5 (2u=10; alternative2u=11 impossible). Then E digits 4 | complement(T)_(r−1) | 6. Actual signed subtraction has borrow bits b_i, b0=1 (raw low −4), b_(r−1)=0 (raw high4 and emitted4). Mirror-paired first interior emitted digits equal t. Their raw skew sums0, hence 2t=−(b0+b_(r−2))+10(b1+b_(r−1)). Parity forces b_(r−2)=1, nonnegative t forces b1=1,t=4. Thus T units5, borrow j1. In particular no g≥2 canonical equal-width first-loss recurrence through retained Φ.

For g1, take X=10^(n−1), Q=100X, plain source cap U_n=(10X−1)/9. Exact disjoint Φ sequence U_n→11X→11X+99→22X+88→44X+66→88X+22→176X−66 (first overlap), then retained 836X+363. At U=176X−66, u1,v=76X−66,D units3, no borrow, actual q0=7. At U=836X+363,u8,v=36X+363,D units2, borrow j1, actual q0=15. Both q0 not canonical target10, and latter actual growth exits equal-width window. These formulas use sufficiently large X (n≥4); finite smaller exceptions not needed for infinite rank renewal. Thus canonical first-loss equal-width ladder fails g1 too. No cross-width, delayed lost-factor recovery, or other source cap excluded.

This proof supplies an arbitrary pal-payload *positive coalescent bridge* and a scoped negative direct approach, not all-time existence.

Independent literal sanity (not proof): 73809 positive padded-pal T contact cases at r3..11, 41445 canonical j|r pairs; all source nonpal and all exact common-next equalities passed.
