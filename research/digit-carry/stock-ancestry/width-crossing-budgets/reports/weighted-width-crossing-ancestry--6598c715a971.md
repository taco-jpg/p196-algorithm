# Weighted width-crossing ancestry: exact deficit budget and growing-prefix losses

Status: **conditional existence criterion, exact paper arithmetic, reproducible finite exterior-language census. No decimal Lychrel witness.** The existing original Lean width and palindrome criteria are used; the new paper arguments and Python census have not received a Lean kernel replay. No unproved declaration or replacement of the original reverse-and-add operation is introduced.

## 1. Real width-crossing graph

Write L(n) for the canonical decimal digit length of a positive n, and q_i=d_i+d_(L-1-i), units first. The actual step uses c_0=0, c_(i+1)=floor((q_i+c_i)/10), s_i=(q_i+c_i) mod 10, with the leading carry appended if and only if it is 1. The true odd centre has q_m=2d_m; leading digit of n is nonzero.

The existing [DecimalWidthGrowth.width_lower_bound](../../../lean/P196/Foundations/LychrelDigitSums.lean) gives K+4L <= 4W+4 for the real width W after K steps. In particular every width is exited in at most five actual clocks, and width changes by 0 or 1 per clock. The stronger potential gives strictly increasing rank 4L-lowerPotential(q_0).

Define A_w to be the set of distinct **actual nonpalindromic growth arrivals** of width w: y=step(n), L(n)=w-1, L(y)=w, with n and y both nonpalindromic. Let T_w be the partial first-width-crossing map on A_w: execute the actual step until first width w+1, and leave it undefined if any intermediate state (including the arrival) is palindromic. Thus T_w is a deterministic partial function A_w -> A_(w+1), with one to five real steps. This is not a prescribed calendar. It checks the true centre, actual leading carry, and every intermediate state.

## 2. Positive weighted bounded-root criterion

Choose finite sets S_w contained in A_w for all w>=W, nonnegative rational weights p_w(x) supported on S_w, and write M_w=sum_x p_w(x). Restrict T_w to the chosen source and target sets. Define

    I_(w+1)(y) = sum_{x in S_w : T_w(x)=y} p_w(x)
    e_(w+1)(y) = max(0, p_(w+1)(y)-I_(w+1)(y))
    E_(w+1) = sum_{y in S_(w+1)} e_(w+1)(y).

**Theorem (deficit-budget sufficiency).** If there are arbitrarily large w with

    M_w > sum_{j=W+1}^w E_j,

then the original DecimalLychrelExistence holds, witnessed by a positive element of S_W.

Proof. Mark as rooted the states reached from S_W by successive defined restricted crossing maps. Let U_w be the total p_w weight of unmarked states. U_W=0. Every predecessor in S_w of an unmarked target is itself unmarked, and a predecessor has at most one target. Summing p_(w+1)(y)<=I_(w+1)(y)+e_(w+1)(y) over unmarked targets gives U_(w+1)<=U_w+E_(w+1). Induction bounds U_w by the cumulative deficit. A strict margin implies a marked endpoint. Its root belongs to the FIXED finite set S_W, is positive, and has a safe ordinary prefix of at least w-W clocks. Arbitrarily large marked widths imply one root has unbounded safe lifetime (otherwise take the maximum of the finitely many first-palindrome times). That root is an original Lychrel196.IsLychrel seed, including clock zero. QED.

The criterion does not require universal coverage; births can be paid out of a finite budget. With M_w=1, even a critical infinite sum of exactly 1 suffices if every finite partial sum is strictly less than 1. A strictly positive uniform margin would, however, force nonvanishing weight on at least one individual rooted endpoint, because at most |S_W| distinct endpoints are rooted at each width. One cannot infer such a margin from large entropy.

For a proposed regular weighted relation, positive parts can be avoided at the cost of a bound. For normalized M_(w+1)=1, let B=sum_y I(y) and V=sum_{y:p(y)>0}(p(y)-I(y))^2/p(y), with target support restricted to positive weights. Then

    E = (1-B+sum_y |p(y)-I(y)|)/2
      <= (1-B+sqrt(V))/2
      <= (1-B+(V/eta+eta)/2)/2       for eta>0.

The V expansion uses a target count, a single-source count, and a two-source/same-target collision count. When the unnormalized target weight and its reciprocal have a local rational-product representation, these counts can be obtained from finite weighted relation products; normalization factors must be treated exactly, not assumed rational in width automatically. This is a potential symbolic method for certifying the cumulative budget without pointwise inverse coverage. No passing weights are supplied.

## 3. Exact fixed-width inverse fiber

For a given actual output y and specified predecessor width L>=2, there is at most one symmetric coefficient vector q in [0,18]^L with y=sum_i q_i 10^i. In fact the low coefficient is determined modulo ten, and any difference of 10 in the two outer coefficients would change the outer contribution by 10(1+10^(L-1)); all differences in the interior together have absolute value at most 18 sum_{i=1}^{L-2}10^i, strictly smaller. Hence the outer coefficients agree. Subtract their contributions, divide by ten, and induct to the true empty or singleton centre. This proves injectivity of the numeric normalization for a fixed width, including overflow.

For any realizable q, the number of actual width-L digit representatives is

    P(q) = O(q_0) * product_{i=1}^{floor(L/2)-1} J(q_i)
    O(a) = min(9,a)-max(1,a-9)+1  (1<=a<=18)
    J(a) = 10-|a-9|               (0<=a<=18).

At an odd centre the one digit q_m/2 is forced, so its multiplicity is one. Subtract one from P(q) precisely when every q_i is even (the unique palindromic representative). This counts distinct actual inputs, not artificial orientations or decompositions.

For L=2m+epsilon, m>=1, let k=m-1. The exact number D_L of width-L nonpalindromic raw inputs whose actual step grows and is nonpalindromic is

    epsilon=0: D_L = (99*100^k-19*10^k)/2 - 8*9^k
    epsilon=1: D_L = 495*100^k - 8*9^k - 50*10^k.

Derivation: q_0>=10 forces growth, with outer split weight sum 45. If q_0=9 (outer weight 9), the first inward non-9 coefficient sets the high-side carry. The inner pair weights sum to 100, with weights 45 below 9, 10 at 9, and 45 above 9. At an even centre the all-9 case gives no growth, so the q_0=9 interior growth weight is (100^k-10^k)/2. At an odd centre its growth weight is 5*100^k, since five actual centre digits give a high carry. Subtract 8*9^k for the overflow-palindrome criterion q_0=11 and all other coefficients 0 or 11 (odd centre must be 0). Subtract 5*10^(k+epsilon) for palindromic growth inputs. The two exclusions are disjoint since 11 is odd. Thus D_L <= (99/200)*10^L for every L>=2.

The exact number of distinct safe arrivals is, by the same counting with unit coefficient weights and removal of coefficients having no nonpalindromic representative,

    |A_(2m+1)| = (19^m-1)/2 - 2^m
    |A_(2m+2)| = 5*19^m - 11*2^(m-1).

Indeed the counts of all growing coefficients are (19^m-1)/2 and 5*19^m. The palindromic outputs remove 2^(m-1). The coefficients with only a palindromic raw representative have q_0=18, every interior pair 0 or 18, and arbitrary true centre when odd; these remove 2^(m-1)*10^epsilon. The exact counts for L=2,3,4,5 were independently compared against ordinary integer reverse-and-add: D=32,437,4783,48928 and distinct arrival counts 7,84,176,1783, respectively.

## 4. Natural weight obstruction: genuine unreachable cylinders

Try the normalized digit-split measure on all A_w:

    p_(L+1)(y) = (# nonpal width-L raw inputs with step(n)=y)/D_L.

It is not a flat distribution on coefficient words. It has an explicit multiplicative fiber weight before the palindrome subtraction.

For a length-h exterior coefficient prefix Q=(q_0,...,q_(h-1)), compute low digits l_i using real incoming carry zero. Compute high digits r_i backwards from an arbitrary binary incoming high carry at the inner cut. The choice gives real outer growth bit g equal to the final high carry. The next prefix is l_i+r_i in F and l_i+r_(i-1) in G, where r_(-1)=1. Enumerate BOTH possible high cut carries independently at every clock, intentionally an overapproximation; no inner carry or centre completion is assumed. All actual prefixes occur in this relation whenever the source has at least h full exterior pairs.

Let H_h be all prefixes obtained by one G from any bounded prefix with positive q_0, followed by 0 through 4 F clocks. Let B_h be prefixes for which some high cut carry gives G, but which are not in H_h. If L>=2h+1, a pre-growth state of width L after a genuine previous width crossing cannot have a prefix in B_h. The lower width L-1 has at least h full pairs, including the parity-changing case, so the G prefix formula applies; subsequent flat clocks are bounded by four. This inference is universal over actual suffixes, exact centres, and all possible calendars.

At h=2 the exact missing prefixes are

    (11,16), (11,17), (11,18), (13,18),
    (15,14), (15,15), (15,16), (15,17), (15,18), (17,18).

For example, (15,15) has a short paper exclusion. A growth arrival with outer coefficient r<=9 has its second coefficient at most r+9: its leading digit is 1, the preceding input outer coefficient is r+9, and the second high digit is at most r. For an F predecessor of outer coefficient 15, the prior outer coefficient must be 7 and the high incoming carry to its outer digit must be 1 (outer update 2q_0+b). Since the low carry into the second coefficient is zero, the second output 15 then forces the preceding second coefficient to be 17. A growth arrival with outer coefficient 7 has second coefficient <=16. If instead another F produced 7, its predecessor has outer 3 and high carry 1; second output 17 forces second coefficient 18. An arrival with outer 3 has second <=12, and an F producing outer 3 has high carry 1 and cannot produce second 18 (its maximum is 17). Contradiction. The exact finite relation below checks all ten patterns, not merely this example.

Every listed prefix has odd outer coefficient (so every representative is nonpalindromic) and gives growth with a nonpalindromic result: q_0>=10, and if q_0=11 then q_1 is neither 0 nor 11. Every completion with actual digit pairs and actual centre is allowed. The total raw input count for these ten disjoint cylinders at width L is

    116*10^(L-4).

Here 116=sum (19-q_0)(19-q_1), the exact outer and second-pair splitting weights. Distinct fixed-width coefficient words have distinct numeric outputs by Section 3. If any T_L predecessor of such an output existed, the last pre-growth width-L state would have that same coefficient word, impossible by the prefix exclusion. Consequently these targets have ZERO incoming weight, even allowing all safe arrivals of the previous width. For every L>=5,

    E_(L+1) >= 116*10^(L-4)/D_L >= 58/2475.

This is a genuine all-width loss of at least 2.3434% per level for the specified normalized distribution. Its cumulative deficit diverges. The sufficient criterion in Section 2 therefore cannot certify existence with these weights.

## 5. Pivot: successive finite-prefix filtering also loses mass

Condition the same measure on pre-growth coefficients whose first h-1 symbols are in H_(h-1), using true realizable safe growth outputs (not arbitrary local words). Now take only those new missing h-prefixes in B_h whose first h-1 entries belong to H_(h-1), whose outer coefficient is odd and >=11, and which force nonpalindromic growth (if outer=11, some prefix coefficient is outside {0,11}). Call this set C_h. Every such prefix survives the preceding filter but is unreachable even from all actual arrivals. Because D_L bounds the smaller normalization denominator, the new conditioned distribution has a deficit per level of at least

    (200/(99*10^(2h))) * sum_{Q in C_h} (19-Q_0) product_{i=1}^{h-1} J(Q_i).

The exact finite prefix census yields:

| h | all missing B_h | new eligible C_h | raw split weight | lower bound for E per level L>=2h+1 |
|---|---:|---:|---:|---:|
| 2 | 10 | 10 | 116 | 58/2475 |
| 3 | 1012 | 293 | 49512 | 2063/20625 |
| 4 | 32617 | 5132 | 3751618 | 1875809/24750000 |

Thus even the natural measures after one-, two-, and three-prefix filtering fail the budget test by positive constants at every sufficiently large width. The h=3 and h=4 census is an exact finite computation of a necessary local relation, not a Lean-checked assertion, and not a finite-orbit simulation. It does not imply that every possible deeper filter or correlated measure fails.

## 6. Exact regular relation needed for the next constructive attempt

Encode actual decimal numerals outside-in by pairs (low digit, high digit) and an optional single true centre. Require positive first high digit. A one-clock paired relation guesses the high outgoing carry g at the outer end, starts low carry zero, checks both local carry recurrences, and for G stores the preceding high output digit (initially 1). For F the emitted pair is (l_i,r_i), for G it is (l_i,r_(i-1)). For an even input length 2m the two carry walks must meet at the same middle carry. In G the stored r_(m-1) is the new singleton centre; in F there is no new singleton. For odd input length 2m+1, check the actual central digit d via 2d+c_m=s+10c_(m+1). In F emit singleton s; in G emit pair (s,r_(m-1)). For the single-digit input, the initial stored high digit is 1; safety excludes that input anyway. Keep a flag for unequal output pairs, and require it at every safety-tested word. With terminal markers and at most one extra pair per G, these are finite-state padded relations. The width-crossing relation is the finite union F^j G, j=0,...,4, with every intermediate word tested safe. This is exactly the required arbitrary-clock weighted counting relation; a merely exterior path is not an accepting full-width path.

Next objective: synthesize a **correlated** weighted regular/context-free family using this exact relation, not the independent digit-split product measures tested above. Search for a certified cumulative deficit bound (including the critical equality case) or a bounded-root thin selection. Merely having nonempty H_h for unbounded h is not sufficient; the true centre and finite-root budget are essential. No actual witness or all-time proof is claimed.

## 7. Reproduction

Python script (standard library only). It checks the prefix language and the small-width count diagnostics independently; the all-width extension is the arithmetic argument above.

~~~python
from itertools import product
from math import prod
from fractions import Fraction

def prefix_edge(q, cut):
    low, high, c = [], [], 0
    for a in q:
        z = a + c
        low.append(z % 10)
        c = z // 10
    c = cut
    for a in reversed(q):
        z = a + c
        high.append(z % 10)
        c = z // 10
    high.reverse()
    if c:
        out = tuple(a+b for a,b in zip(low,[1]+high[:-1]))
    else:
        out = tuple(a+b for a,b in zip(low,high))
    return c, out

def census(h, prev):
    G, F, growth = set(), {}, set()
    for q in product(range(1,19), *([range(19)]*(h-1))):
        for cut in (0,1):
            g,y = prefix_edge(q,cut)
            if g:
                G.add(y)
                growth.add(q)
            else:
                F.setdefault(q,set()).add(y)
    H, front = set(G), G
    for _ in range(4):
        front = {y for q in front for y in F.get(q,())}
        H.update(front)
    B = growth-H
    C = [q for q in B if q[0]>=11 and q[0]%2==1
         and (q[0]!=11 or any(a not in (0,11) for a in q[1:]))
         and (prev is None or q[:-1] in prev)]
    weight = sum((19-q[0])*prod(10-abs(a-9) for a in q[1:]) for q in C)
    return H,B,len(C),weight

def counts(L):
    m,k = L//2,L//2-1
    if L%2==0:
        return ((99*100**k-19*10**k)//2-8*9**k,
                (19**m-1)//2-2**m)
    return (495*100**k-8*9**k-50*10**k,
            5*19**m-11*2**k)

if __name__=='__main__':
    expected = [(0,0,0),(10,10,116),(1012,293,49512),
                (32617,5132,3751618)]
    prev = None
    for h in range(1,5):
        H,B,c,w = census(h,prev)
        assert (len(B),c,w)==expected[h-1]
        print(h,len(B),c,w,Fraction(200*w,99*10**(2*h)))
        prev=H
    for L in range(2,6):
        a,c=set(),0
        for n in range(10**(L-1),10**L):
            s=str(n)
            if s==s[::-1]: continue
            y=n+int(s[::-1]); t=str(y)
            if len(t)==L+1 and t!=t[::-1]:
                a.add(y);c+=1
        assert (c,len(a))==counts(L)
        print(L,c,len(a))
~~~

All finite diagnostic outputs were checked during this research iteration. The new all-width results are paper proofs awaiting Lean 4.19 kernel formalization, not additions to the repository's verified-theorem inventory.
