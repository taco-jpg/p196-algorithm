# Cross-width coalescent ancestry with freely reordered sparse packets

Status: exact elementary proof for arbitrary finite words of packets; literal integer checks passed. No all-time renewal or Lychrel existence claim. This lane is distinct from P53 inverse layers and fixed-reflection-support scalar cycles. Original operation throughout is T(n)=n+reverse_decimal(n). F/G below mean no width growth / one-digit growth, not modified maps.

## 1. Complete cross-width alias normal form

Write q_i=d_i+d_(L-1-i), LSD first, for the raw palindromic coefficient vector of an actual L-digit positive integer. T(n)=sum q_i 10^i. Let r be the raw vector of a second positive integer with the same next value.

Equal true widths imply identical raw vectors: for a nonzero symmetric coefficient difference, strip leading/trailing zeros. Its lowest coefficient must be a nonzero multiple of ten, hence +/-10, and its highest coefficient equals that. The highest coefficient dominates all lower coefficients, whose absolute values are <=18. Contradiction.

Unequal true widths must differ by exactly one because T grows width by at most one. Take lengths L and L+1. The common result has length L+1, the short branch grows and the long one does not. The leading long raw coefficient must be 1 (short terminal carry is 1), hence r_0=r_L=1, and the long incoming top carry is zero. The units congruence gives q_0=1 or 11; 1 cannot grow at the top. Thus q_0=q_(L-1)=11.

Let c_i be short minus long true incoming carries, padding the short vector by q_L=0. Then c_i in {-1,0,1}, c_0=c_(L+1)=0, c_1=c_L=1. Set D_i=sum_{j=1}^i (c_j-c_(L+1-j)), D_0=0. Subtraction of the two digit equations gives q_i-r_i=10c_(i+1)-c_i. Using the two different reflection axes gives, for 0<=i<L,

    q_i = 9D_i + c_(L-i) + 10c_(i+1)
    r_i = 9D_i + c_(L-i) + c_i
    D_(i+1) = D_i + c_(i+1) - c_(L-i).

Here D_L=0 and r_L=1. For example, equating r_i and r_(L-i) yields
q_i-q_(i-1)=c_(L-i)-c_i+10(c_(i+1)-c_(L-i+1)); summing from q_0=11 proves the display. The digit bound on r implies D_i in {0,1,2}. Conversely these formulas with bounded raw coefficients and the endpoint conditions give symmetric q,r (use D_(L-i)=D_i), and the difference telescopes to zero after evaluation at ten. Each raw symmetric vector with positive outer coefficient is realizable by digit-pair splits provided an odd-width center is even. Thus this is an exact cross-width alias parameterization, not arbitrary substitution into an orbit.

## 2. Joint true predecessors and independently reorderable axes

A stronger construction makes both alias representatives actual one-step outputs from seeds of the SAME even width L=2m. Use rows (a,b,q,r,p,g) where a=c_(i+1), b=c_(L-i), p and g are the half-raw coefficients of the short/no-growth and long/growth ancestors. Read rows outside to center, with the following prefix and ANY concatenation of packets A_k, B_k, and Z_k, for independent k>=0. Empty concatenation allowed. Every row contributes one position on each reflection half.

    Prefix:
    ( 1, 1,11, 1, 5,10)
    ( 1,-1, 9, 0, 9, 9)
    (-1,-1, 7,18,13, 8)
    ( 0, 0,18,17,18, 9)
    (-1, 0, 8,18,13, 9)
    ( 0, 1,10, 9,14, 0)

    A_k:
    ( 1, 0,10, 0,14, 0)
    ( 0,-1, 8, 9,13, 9)
    ( 0, 0,18,18,18, 9) repeated k times
    (-1, 0, 8,18,13, 9)
    ( 0, 1,10, 9,14, 0)

    B_k:
    ( 1, 0,10, 0,14, 0)
    ( 0, 0, 9,10,14, 9)
    ( 0, 0, 9, 9, 9, 9) repeated k times
    ( 0,-1, 8, 8, 3,18)
    (-1,-1, 7,17,13, 8)
    (-1, 0, 8,17,13, 9)
    ( 0, 1,10, 9,14, 0)

    Z_k:
    ( 0, 0, 0, 0, 9, 0) repeated k times

Mirror p,g,q without a central coefficient; mirror r with a single zero center. For each p/g half word choose low digits floor(coefficient/2), high digits ceil(coefficient/2), except the outer g split is low 4 and high 6. Call these positive integers X,Y. Put U=T(X), V=T(Y), W=T(U). Then

    X (L) -> U (L)   -> W (L+1)
    Y (L) -> V (L+1) -> W (L+1).

The folded raw vectors of U,V are exactly q|reverse(q) and r|0|reverse(r). The two different calendars FG and GF meet at W. All five integers are nonpalindromic. The row table is stable under arbitrary concatenation, not merely a three-block order. Independent exponent axes arise because every packet length changes the locations of all deeper block boundaries; any packet order is allowed.

### Universal carry certificate

Use state (D,c_i,l,u,j,v,h,w), where l,u are the incoming low and outgoing high carries for the short ancestor's raw p, j,v the corresponding carries for the long ancestor's raw g, h=g_(i-1), w=previous high outgoing long carry. For each noninitial row choose the next carries (l',u',j',v').

    q = 9D+b+10a
    r = 9D+b+c_i
    D' = D+a-b
    x = p+l-10l', y = p+u'-10u
    s = g+j-10j', t = g+v'-10v
    q = x+y
    r = g+h+j+v-10(j'+w)

All four digits x,y,s,t must lie in [0,9]. The next state is (D',a,l',u',j',v',g,v). For the initial row p=5, x=5,y=6; g=10, low digit 0, terminal carry 1, second-high digit 0. Hence r_0=1 and the initial successor is S1 below. At center the seam requires l=u, j=v; the odd raw center is 2(h+j-10w)=9D+2c_i.

    S1=(0, 1,0,1,1,0,10,1)
    S2=(2, 1,0,1,1,0, 9,0)
    S3=(2,-1,1,1,0,0, 8,0)
    S4=(2, 0,1,1,0,0, 9,0)
    S5=(1,-1,1,1,0,0, 9,0)
    H =(0, 0,1,1,0,0, 0,0)
    A =(1, 1,1,1,0,0, 0,0)
    B =(1, 1,1,1,0,1, 0,0)
    C =(1, 0,1,0,0,1, 9,1)
    E =(2, 0,0,1,1,0,18,1)

    Prefix: initial -> S1 -> S2 -> S3 -> S4 -> S5 -> H
    A_k:    H -> A -> S4 -> (S4)^k -> S5 -> H
    B_k:    H -> B -> C  -> (C)^k  -> E -> S3 -> S5 -> H
    Z_k:    H -> (H)^k

Direct substitution in the displayed transition equations verifies each row against its indicated state transition; all digits bounded. H is a valid center seam with odd raw center zero. Thus induction on packet count and repetition counts proves the two actual predecessor identities for arbitrary finite words. For coalescence, c=[0]|a|reverse(b)|[0]; D returns to zero at each packet boundary and at the center. The cross-width normal form of section 1 applies.

Safety: X has odd outer sum 5; Y has unequal outer digits 6,4. U and V have odd outer sums 11,1. W has endpoints 1,1 but second digit from the units end 0 and second digit from the leading end 1: r_1=0, r_2=18, so low carry into r_1 is zero whereas high carry into its reflected copy is one. The top r_0=1 cannot produce carry. This proves W nonpalindromic and exact true width L+1 for all packet lengths and orders.

This is a sparse train in the precise sense that each constant digit run contributes 9 n_run = d(10^(b)-10^(a)), for a run on [a,b); the two actual seeds have a constant number of signed monomials per packet regardless of k. Moving the independent run ends changes exponent axes, and arbitrary packet reordering is proven. No fixed scalar homogeneity is used.

## 3. Literal checks and renewal obstruction for this first language

For empty packet word:

    X=357977769642
    Y=654550044444
    U=604945549395
    V=1098990099900
    W=1198891098801

All original clocks verified. But T^9(W)=4997554224557994, a palindrome. Hence the universal arbitrary-word family is NOT an invariant Lychrel family. A bounded exploratory scan of all 57 words of length 0,1,2 over A_0,A_1,A_2,B_0,B_1,B_2,Z_1, for 1000 further original clocks, found 8 palindromes, 0 exact returns to any of the four folded languages p,g,q,r, and 49 unresolved at that horizon. This is not an exclusion of later returns or all-time safe sublanguages.

More generally, every cross-width alias contact has common successor endpoints 1,1. Its next actual step has outer digit sum 4 or 5, and hence is not another cross-width alias representative (which requires 11 or 1). Alias choices cannot change the unique forward orbit. A viable renewal must reach a new alias-ready contact after intervening genuine clocks and preserve a nonpalindromic sublanguage through those clocks.

## 4. Reproduction (Python 3, exact arithmetic)

The following literal checks passed for all 2801 packet words of length <=4 over A_0,A_1,A_2,B_0,B_1,B_2,Z_1. This supplements, not replaces, the arbitrary-length carry proof.

    from itertools import product
    P=[(1,1,11,1,5,10),(1,-1,9,0,9,9),(-1,-1,7,18,13,8),
       (0,0,18,17,18,9),(-1,0,8,18,13,9),(0,1,10,9,14,0)]
    A0=[(1,0,10,0,14,0),(0,-1,8,9,13,9)]
    A1=(0,0,18,18,18,9)
    A2=[(-1,0,8,18,13,9),(0,1,10,9,14,0)]
    B0=[(1,0,10,0,14,0),(0,0,9,10,14,9)]
    B1=(0,0,9,9,9,9)
    B2=[(0,-1,8,8,3,18),(-1,-1,7,17,13,8),
        (-1,0,8,17,13,9),(0,1,10,9,14,0)]
    Z=(0,0,0,0,9,0)
    def packet(t,k):
        if t=='A': return A0+[A1]*k+A2
        if t=='B': return B0+[B1]*k+B2
        if t=='Z': return [Z]*k
        raise ValueError(t)
    def val(d): return sum(x*10**i for i,x in enumerate(d))
    def rev(n): return int(str(n)[::-1])
    def T(n): return n+rev(n)
    def sym(p): return p+p[::-1]
    def fold(n):
        return [a+b for a,b in zip(map(int,str(n)),map(int,str(n)[::-1]))]
    def rep(p,alt=False):
        lo=[v//2 for v in p]; hi=[v-l for v,l in zip(p,lo)]
        if alt: lo[0]-=1; hi[0]+=1
        return val(lo+hi[::-1])
    def check(word):
        a,b,q,r,p,g=map(list,zip(*(P+sum((packet(t,k) for t,k in word),[]))))
        L=2*len(p); c=[0]+a+b[::-1]+[0]; D=0
        for i in range(L):
            assert sym(q)[i]==9*D+c[L-i]+10*c[i+1]
            assert (r+[0]+r[::-1])[i]==9*D+c[L-i]+c[i]
            D+=c[i+1]-c[L-i]
        assert D==0 and c[L]==1
        x,y=rep(p),rep(g,True); u,v=T(x),T(y); w=T(u)
        assert len(str(x))==len(str(y))==len(str(u))==L
        assert len(str(v))==len(str(w))==L+1
        assert fold(u)==sym(q) and fold(v)==r+[0]+r[::-1]
        assert T(v)==w and all(z!=rev(z) for z in (x,y,u,v,w))
        return x,y,u,v,w
    alphabet=[('A',k) for k in range(3)]+[('B',k) for k in range(3)]+[('Z',1)]
    count=0
    for length in range(5):
        for word in product(alphabet,repeat=length):
            check(word); count+=1
    assert count==2801
    w=check(())[-1]
    for _ in range(9): w=T(w)
    assert w==4997554224557994==rev(w)
    print('PASS',count)

Verification scope: elementary proof and Python original arithmetic. Lean 4.19.0 is specified by lean/lean-toolchain but no compiler was available in the current runtime. No kernel acceptance is claimed, no uncompiled theorem is entered into the active registry, and no automation/slot is changed. Next substantive obligation is genuine variable-time return from a safe sublanguage of W to a fresh joint-predecessor or cross-width contact language. The current exact freely reorderable ancestry alone does not meet that obligation.
