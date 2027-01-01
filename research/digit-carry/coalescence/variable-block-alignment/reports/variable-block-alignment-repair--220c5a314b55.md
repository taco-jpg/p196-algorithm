# Variable block alignment: global repair bound and nonuniform signed-lag defect conversion

2027-01-01. Exact paper arguments and independent ordinary-integer diagnostics. **No decimal Lychrel witness, closed renewal, or kernel acceptance is claimed.** Original semantics throughout: `Lychrel196.step n = n + Lychrel196.reverse10 n`, canonical decimal width, actual carry from 0, no padded leading zero in the integer. The repository pins Lean 4.19.0 at `lean/lean-toolchain`; this environment has no Lean executable and cannot download it, so the paper results below are not registered as checked Lean theorems.

## 1. Arbitrary-clock obstruction to bounded boundary repair

Let L be the actual width of a positive integer, and let B be a set of cut coordinates in [0,L], including 0,L, with B=L-B. This models reflected block alignment; cuts can be unequal and may depend on every digit and carry. Let m=|B|-1, S=L-m, and K be the number of blocks of length at least two. For maximum tile length R>=2, K>=S/(R-1).

At a flat step F the natural inherited cut set is U=B. At an overflow G the smallest symmetric refinement containing all old cuts and both new endpoints is U=B union (B+1): reflection in width L+1 sends B to B+1. Each old block of length >=2 adds one new interior cut, and the new endpoint adds one. Thus |U|=|B|+1+K. For an arbitrary new symmetric cut set B', put D=|U minus B'| and I=|B' minus U| (boundary merges/deletions and new cuts, not assumptions about carries). The exact stock laws are

    F: S' = S + D - I
    G: S' = S - K + D - I.

In particular this accounts for a wholly new alignment, not just refinement. No digit-symbol assumptions are used.

**Width plateaus cannot defeat the repair charge.** If L stays fixed for k ordinary steps, any source with nonzero units digit has reversal >=10^(L-1). There can be at most eight such source steps: total increase is <9*10^(L-1). A zero units source has nonzero leading digit, hence the next units digit is that leading digit, so zero units sources cannot be consecutive. Thus k<=17. Width can rise by at most one each clock and grows infinitely often; between consecutive G's there are at most 17 F's.

Suppose D<=C at every ordinary step (arbitrary nonuniform calendar, arbitrarily chosen insertions I). At a G followed by j<=17 F's, the stock is at most

    (1-1/(R-1))*S + (j+1)*C.

Induction over true growth events (and their partial inter-event segments) gives, for every time,

    S <= max(S_initial + 17*C, 18*C*(R-1)).

Consequently a bounded number of end-local or other cut merges per clock, even with adaptive variable-time regrouping and tile lengths 1/2/3, **cannot maintain unbounded multi-digit tile stock**. It may retain O(1) larger tiles plus a growing singleton body; that case is not excluded.

Without the bounded-repair assumption, if S>=epsilon*L just before every one of g growth events, telescoping gives

    sum D >= S_final - S_initial
             + epsilon/(R-1)*(g*L_initial + g*(g-1)/2).

The necessary repair count is quadratic in growth count; the total ordinary clock count is <=18*g+17. A dense mixed-radix code needs genuinely distributed, unboundedly many merges, not a finite cap repair. This is not an obstruction to codes that do that.

## 2. Exact whole-number conversion: arbitrary binary orientation payload

Instead of retaining old cuts, start with k>=1 arbitrary orientation bits w[0..k-1], w[0]=1. Use LSD-first raw coefficients. On the low half set

    b[2j]=w[j], b[2j+1]=1-w[j],
    b[4k-1-i]=b[i],
    q[i]=8+2*b[i].

This is physically realizable with adjacent two-digit lag +/-1 tiles, independently at every j: select a_j in 1..9, take low pair (a_j,a_j-1) if w[j]=1, or (a_j-1,a_j) otherwise; set each reflected digit to q[i] minus its low counterpart. All high reflected pairs also have lag +/-1. Both ends are nonzero because w[0]=1. Choose some a_j !=5 for a nonpalindromic finite positive source. All splits for a fixed w have the same actual next integer.

Write L=4k. Since q is 8 or 10, physical carry c[0]=0 and c[i+1]=b[i] exactly, with final carry 1. Set b[-1]=0. The first output digits are

    d[i]=8*(1-b[i])+b[i-1]   (0<=i<L),
    d[L]=1.

There is no leading-zero or center convention to choose. At true width L+1 the next full raw sum is

    Q[0]=Q[L]=1,
    Q[i]=16-7*(b[i]+b[i-1])   (1<=i<L).

The folded positions 0..2k therefore consist of a head 1, neutral 9's, and defects at precisely

    p_1 < ... < p_r = 2k,
    {p_1,...,p_(r-1)}={2j : 1<=j<k, w[j]!=w[j-1]}.

Their values alternate 16,2,16,2,... starting high. The final defect is the actual singleton center, not an artificial duplicated pair. The gaps are arbitrary odd-length neutral runs.

### Exact next three flat clocks

The first three folded rows after the source have the same defect positions, with all unspecified positions equal to 9:

| clock | actual width | head | alternating defect values |
|---|---:|---:|---|
| 1 (G) | 4k+1 | 1 | 16,2 |
| 2 (F) | 4k+1 | 3 | 12,6 |
| 3 (F) | 4k+1 | 7 | 4,14 |

Proof: in a raw-9 interval, the carry is transmitted; a raw >=10 sets carry 1 and raw <=8 clears it. Between unlike nonneutral values the two reflected carries are opposite, so the next raw coefficient is 18+1-10=9. A high H surrounded by lows maps to 2H-20, a low A surrounded by highs to 2A+2, and an exterior low head h with first interior high maps to 2h+1. The identical rule at the unique center follows by doubling its actual single output digit. At clock 3 the first defect becomes low, so the next flat step consumes the first defect if r>=2:

    clock 4 head = 14,
    positions 1..p_1-1 = 18,
    position p_1 = 9,
    remaining defects p_2,...,p_r = 8,10,8,10,...,
    all other positions = 9.

Indeed both carry directions are zero on the exterior 9-run, and the first low 4 sees incoming carries 0 and 1, producing raw 9. Interior alternating lows/highs map to 10/8 respectively; the true center uses the same doubled digit. If r=1 there is no high at clock 3 and clock 4 is a palindrome.

### Exact physical safety through clock seven when r>=2

Clock 1 has leading 1 and units 0. A flat output with a carry is nonpalindromic: for a symmetric raw word of length M and carries c_0=c_M=0, direct digit reversal gives

    n_out - reverse10(n_out) = 99*sum_{i=1}^{M-1} c_i*10^(M-1-i).

Thus clocks 2,3,4 are safe (there is a high at each source). At clock 4 the prefix is 14,18,... with p_1>=2. Its overflow produces leading 1 and units 4, and raw head 5, second 14. Clock 5 is flat next, contains that high 14, and gives raw head 11 at clock 6. The second raw value at clock 6 is 8 if p_1=2 and 9 otherwise: clock-5 third coefficient is respectively 8 or 18, and the second coefficient 14 sees left carry zero and reflected incoming carry 0 or 1. In the following overflow the output leading and units digits are both 1, but the next low digit is 9 or 0 (respectively), while the next high digit is 1 or 2. So clock 7 is safe, with raw head 2. This proves a parameter-uniform GFFFGFG prefix, not a return. It permits arbitrary nonconstant orientation words and their true center.

The unresolved renewal obligation is to recode the new head and the shifted defect word at clock 7 into a fresh positive stock of orientation/defect symbols. The first defect was consumed and the exterior run gained length p_1-1. Longer gaps may create additional lag defects under the two shifts, so simply repeating a fixed macro or assuming shared carry is invalid. The analysis does not establish a replenishing head/center invariant.

## 3. Sharp wholesale-reblocking failure for constant orientation

For constant w=1, the arbitrary splits give 9^k sources, 9^k-1 nonpalindromic. The particular split with all a_j=4 is the integer with MSD string (65)^k(34)^k. With P=10^(2k), its ordinary orbit through the first palindrome is exactly

    n_0 = (65*P+34)*(P-1)/99
    n_1 = (12*P^2-2*P-10)/11
        = decimal string 1(09)^(k-1)08(90)^k
    n_2 = 2*P^2+7*P-9
        = 2 0^(2k-1) 6 9^(2k-1) 1
    n_3 = 4*P^2+3*P-7
        = 4 0^(2k-1) 2 9^(2k-1) 3
    n_4 = 8*P^2-5*P-3
        = 7 9^(2k-1) 4 9^(2k-1) 7.

The first equality follows by geometric sums; the next rows follow by the real reversal and the center carries 16,12,4. Leading zero of reverse(n_1) is discarded automatically.

In the MSD string of n_1 the only adjacent edges whose digit difference has absolute value <=1 are indices 0 and 2k (the pairs 10 and 89). Neither has its reflected edge good: reflection on edges is i -> 4k-1-i. Since the width is odd, there is no self-reflected two-digit tile. There are also no two consecutive good edges. Hence **even unlimited fresh symmetric reblocking cannot keep a single two-digit tight-lag tile** in this output; it cannot keep a three-digit tile requiring both adjacent lags <=1 either. Arbitrary unconstrained triple alphabets are not excluded. This whole-number collapse is not a search over caps, and applies to arbitrary split payloads at every k.

## Diagnostics and reproduction

Independent Python ordinary-integer checks: 10,452 constant-orientation split cases (all splits k<=4, 32 per k=5..100, seed 196), 381 symmetric cut partitions up to width 14, and 7,603 nonconstant orientation words (all w[0]=1 up to k=12, 40 per larger k through 100, seed 196) through the exact seven-clock safety prefix. Also checked 99,999 positive integers for the plateau bound (observed maximum 4, not a claim of sharpness). These finite runs corroborate the paper identities but do not replace the proofs or establish all-time existence.

Minimal independent physical replay for the orientation family:

```python
def seed(w, a):
    k = len(w)
    d = [0] * (4*k)
    for j, bit in enumerate(w):
        x = a[j]
        d[2*j:2*j+2] = [x,x-1] if bit else [x-1,x]
        for i, b in [(2*j,bit),(2*j+1,1-bit)]:
            d[4*k-1-i] = 8+2*b-d[i]
    return int(''.join(map(str,d[::-1])))

def step(n): return n + int(str(n)[::-1])
def pal(n): return str(n) == str(n)[::-1]
def raw(n):
    s = list(map(int,str(n)[::-1]))
    return [a+b for a,b in zip(s,s[::-1])]

def check(w,a):
    assert w[0]==1 and any(x!=5 for x in a)
    k=len(w)
    n=seed(w,a)
    p=[2*j for j in range(1,k) if w[j]!=w[j-1]]+[2*k]
    for h,H,A in [(1,16,2),(3,12,6),(7,4,14)]:
        n=step(n)
        f=[9]*(2*k+1);f[0]=h
        for j,i in enumerate(p):f[i]=H if j%2==0 else A
        assert raw(n)==f+f[-2::-1] and not pal(n)
    n=step(n)
    if len(p)==1:
        assert pal(n);return
    f=[9]*(2*k+1);f[0]=14
    f[1:p[0]]=[18]*(p[0]-1)
    for j,i in enumerate(p[1:]):f[i]=8 if j%2==0 else 10
    assert raw(n)==f+f[-2::-1] and not pal(n)
    for h in [5,11,2]:
        n=step(n);assert raw(n)[0]==h and not pal(n)
```

Next mathematical target: a distributed reblocking and defect-replenishing morphism that consumes this arbitrary orientation family with its actual odd center, accounting for the global cut-merge charge; or a genuinely different whole-number invariant. Do not promote the finite safe prefix or the negative constant-orientation family to an existence proof.
