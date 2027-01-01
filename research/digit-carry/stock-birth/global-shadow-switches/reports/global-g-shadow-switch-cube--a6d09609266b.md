# Global G-shadow switch cube and extreme-stock transport obstruction

Status: **partial analytic result, not decimal Lychrel existence**. No new Lean claim. Source: FreeGuardDoubleExtremeBirth.lean blob 1fcd4c2c555a424f2b7be96184de263f68927998, published d615d6cc3adf2e4f66d34d5749a57dc021fa1ae0. This note addresses simultaneous switches and a global resource restriction rather than another local birth.

## 1. Original G ports and cut charge

For a true growth row, traverse raw folded pair sums q from the outside inward. State (l,h,d) has the low-side incoming carry l, high-side outgoing carry h, and previous high-side normalized digit d. Choose H in {0,1} such that h=floor((q+H)/10), set L=floor((q+l)/10), D=(q+H) mod 10. The emitted next raw pair is y=(q+l) mod 10+d; the next state is (L,H,D). Start (0,1,1) is the actual new leading 1. On an even source terminate l=h, with actual next doubled center 2d. These are physical ports, not an externally chosen clock.

Define charge z=d+l-h modulo 11. Direct subtraction of the carry equations gives

    z + z' = y + 11(L-h)

over integers, hence z'=y-z mod 11. In particular every same-width G-shadow of a fixed raw target has the same charge at every cut (start z=0). This is a whole-word constraint; switches cannot transfer charge between reservoirs independently of the intervening target caps.

For output 9, charge 10 is fixed, and the only edges of this charge are q=9 self-loops at (0,1,0) and (1,0,9). For output 0 or 18, enumerate the six edges of each graph. Every path of length >=3 has homogeneous input: for 0 it is all 0 or all 9; for 18 it is all 9 or all 18. There is no long alternating 18,0 preimage of a homogeneous extreme. The graph is exactly the original G walk.

## 2. All-parameter global switch cube at the actual age9 endpoint

Use the certified shape9 caps C9_0..C9_5 and lengths
    (u+21, v+19, w+21, 2j+20, 2k+17).
The target is even-source G output, doubled center 0. Its five long raw stock types are (9,18,0,18,0). The complete physical G-preimage signature set on these same intervals, for EVERY u,v,w,j,k in Nat, is exactly

    {9} x {9,18} x {0} x {9,18} x {0,9}.

Thus the two 18 reservoirs and final zero reservoir admit three independent switches. The initial nine and middle zero cannot switch. This includes all admissible guard choices and physical terminal states, not just the previous one-stock alias. The first nine stock is locked by charge 10; the middle zero is locked by the whole-word guard product. For the two extreme kinds all preimages of length >=3 are homogeneous; all eight joint choices are actually realized.

Proof by exact Boolean carry relations. Encode state p=20l+10h+d. Let M_y be the 40x40 relation for emission y and M_y,q the restriction to input q. Composition is Boolean relational composition. Exhaustive small-graph multiplication gives
    M_0^3=M_0^4, M_18^3=M_18^4, M_9^3=M_9^5,
and the same equalities for every q-restricted relation. These equalities imply stabilization at all larger exponents by associativity. For each stock, constrain the third input coefficient q using M_y^2 M_y,q M_y^(N-3); compose through all six exact caps, start p=11, terminal p=0 or30 (l=h,d=0). All stock powers reduce to the eight parity cases of u,v,w, with j,k irrelevant. Unconstrained third-position signatures are exactly the displayed cube. The product with each entire stock constrained homogeneous gives exactly the same cube. Section 4 supplies a reproducible standalone finite audit.

Actual finite-root semantics: every selected even raw preimage q is realized by choosing digit pairs (min(9,q), q-min(9,q)) in outside-to-inside order. First output coefficient y=1 forces q0=10 at start p=11, so this is a positive nonpalindromic integer and growth is genuine. After one actual reverse-add its folded raw word equals the target, including center0; after TWO actual reverse-adds all eight chosen roots coalesce as integers. The first output is nonpalindromic since its outer raw pair sum is odd (1). The common second output is nonpalindromic: its outer raw sums are 1,5,11, so after normalization the second high digit is 6 (forced carry from 11) and second low digit is 5 (no carry from 1). Independent decimal replay of 24 cases (all eight choices at three length tuples) passed. Same raw next state does NOT imply identical next integer.

## 3. Global constraint on variable-clock resource transfer

Suppose an actual raw row has a homogeneous extreme e in {0,18} on folded interval [a,b). For F, the next row has e on [a+1,b-1): each interior low and high carry is forced by the adjacent extreme. For G, the next row has e on [a+1,b): the previous high normalized digit and current low normalized digit are both 0 for e=0 and both 9 for e=18. These formulas use unchanged outside-to-inside indices of existing pairs, hold with either actual center parity, and are vacuous for empty intervals.

Consequently after an arbitrary real mixed calendar with f flat and g growth steps, the original interval retains e on
    [a+f+g, b-f)
of length at least max(0,b-a-2f-g). For disjoint old extreme stocks this holds simultaneously. Any macro claiming to switch the whole original interior to a different type must consume at least N in weighted time 2f+g for a stock of length N. In particular a bounded-duration macro cannot wholesale restore an unbounded literal alternating source from the certified pure extreme reservoirs. A shadow substitution is an alternative predecessor, not an allowed actual forward move, so the switch cube cannot bypass this obstruction by choosing new shadows at each clock.

This does not exclude variable-time contact-mediated regeneration, role reassignment between different spatial intervals, a growing guard that transfers charge under changed target caps, or a bounded-root inverse cover. It does exclude a uniform bounded-time all-exponent literal reset and a single-G-shadow alternating restoration. No closed nonempty class, bounded-root cover, or finite root with all-time safety has been constructed.

## 4. Reproduction (Python 3, exact finite graph, no external libraries)

Run the following with the certified FreeGuardDoubleExtremeBirth.lean file as argv[1]. It extracts the exact caps rather than relying on a retyped source. The stabilization proof extends the finite matrix audit to arbitrary exponents.

```python
import re,sys,itertools,functools
s=open(sys.argv[1]).read()
C=[[int(x) for x in m.split(',')] if m else [] for m in re.findall(r'def C9_\d+:List Nat:=\[(.*?)\]',s)]
assert len(C)==6
I=tuple(1<<p for p in range(40)); END=(1<<0)|(1<<30)
Y=(9,18,0,18,0)
Q=((9,), (9,18), (0,), (9,18), (0,9))
def charge(p):
    l,h,d=p//20,p//10%2,p%10
    return (d+l-h)%11
@functools.lru_cache(None)
def edges(p,y):
    l,h,d=p//20,p//10%2,p%10
    return tuple((20*((q+l)//10)+10*H+(q+H)%10,q)
                 for q in range(19) for H in range(2)
                 if (q+H)//10==h and (q+l)%10+d==y)
@functools.lru_cache(None)
def M(y,q=None):
    return tuple(sum(1<<s for s in {t for t,x in edges(p,y) if q is None or x==q}) for p in range(40))
def apply(b,R):
    z=0
    while b:
        v=b&-b; b-=v; z|=R[v.bit_length()-1]
    return z
def mul(A,B): return tuple(apply(b,B) for b in A)
@functools.lru_cache(None)
def power(A,k):
    if k==0:return I
    B=power(A,k//2); B=mul(B,B)
    return mul(B,A) if k%2 else B
caps=[]
for c in C:
    A=I
    for y in c:A=mul(A,M(y))
    caps.append(A)
for p,y in itertools.product(range(40),range(19)):
    for t,q in edges(p,y):assert (charge(p)+charge(t)-y)%11==0
for y,d in ((0,1),(9,2),(18,1)):
    assert power(M(y),3)==power(M(y),3+d)
    for q in range(19):
        assert power(M(y,q),3)==power(M(y,q),3+d)
def signatures(L,uniform):
    out=set()
    def rec(i,b,sig):
        b=apply(b,caps[i])
        if i==5:
            if b&END:out.add(sig)
            return
        for q in range(19):
            R=power(M(Y[i],q),L[i]) if uniform else mul(power(M(Y[i]),2),mul(M(Y[i],q),power(M(Y[i]),L[i]-3)))
            x=apply(b,R)
            if x:rec(i+1,x,sig+(q,))
    rec(0,1<<11,())
    return out
expected=set(itertools.product(*Q))
for u,v,w in itertools.product(range(2),repeat=3):
    L=(21+u,19+v,21+w,20,17)
    assert signatures(L,False)==expected==signatures(L,True)
for y,qs in ((0,{0,9}),(18,{9,18})):
    def paths(p,n,word):
        if n==0:
            assert len(set(word))==1 and word[0] in qs
        else:
            for t,q in edges(p,y):paths(t,n-1,word+(q,))
    for p in range(40):paths(p,3,())
for p in range(40):
    if charge(p)==10:
        assert all(t==p and q==9 for t,q in edges(p,9))
c=charge(11)
for y in C[0]:c=(y-c)%11
assert c==10
print('PASS: charge, powers, all eight parity classes and full homogeneous switch cube')
```

Verification status: independent JS matrix computation against the exact fetched blob and independent Python graph/power audit plus 24 direct original-decimal two-step replays passed. New results are analytic and computational; Lean 4.19 and official kernel were not available in this execution environment, so no Lean verification is claimed. The existing source's strict/kernel receipt is unchanged.
