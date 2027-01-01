# Alternating-parity variable-reserve grammar

Status: exact analytic interior closure and an independently replayed finite physical bootstrap, NOT a decimal Lychrel existence theorem. Physical exterior and true-center renewal remain unproved. No new Lean certification is claimed. The newer packet hashes 4098a61fc9137f18434aadfdb50fceb35a4880ce and 33a5887ec5a6c354c6f18ae624324d7ee19ccbe8 were not retrievable as commits; the A3 bytes used here are from the accessible P53NeutralSplitRelay.lean, blob 8dcf9fb5be2cb8424b939463e9b9b7a8af4762d5. This is a distinct variable-gap grammar, not a fixed-duration cap collision scan.

## Exact carry grammar for arbitrary clocks and unequal gaps

Use original folded pair sums q in 0..18, low entering carry l_i, high entering carry h_(i+1), residues L_i=(q_i+l_i)%10 and H_i=(q_i+h_(i+1))%10. The physical folded interior update is F: L_i+H_i, G: L_i+H_(i-1). A non-nine q fixes the outgoing carry to s(q)=1 if q>9, else 0, independently of the entering carry. Nine transmits either carry unchanged. Write C(q)=18-q, RC=reverse complement.

Consider a periodic interior with arbitrary nonempty word V (first and last entries non-nine), repeating

    V 9^a RC(V) 9^b,   a,b >= 0, a+b odd.

There is no assumption that V remains symmetric or that a=b, and no prescribed calendar. For a non-nine-containing periodic word all carries are uniquely determined by the nearest non-nine in the appropriate direction. Across a nine gap the two carries are opposite, since the adjacent non-nine endpoints are complementary. The interior period P=2|V|+a+b is odd. The two distinct complementary-reflection axes persist under F, and both move half a cell on G. This immediately gives an odd-period fixed-cell marker, but the following explicit stock grammar also handles zero-width collisions and independent growth/release.

Compute a virtual isolated tile output with nine on each side, low incoming carry 1-s(V[0]) and high incoming carry 1-s(V[-1]); use the exact carry equations. On F this gives |V| cells, with possible leading/trailing nines; no adjacent gap cell changes. On G the virtual output occupies |V|+1 cells, from its old first position to one past its old last position. Both endpoints are non-nine: at an endpoint x<9 the relevant sum is x+10, and for x>9 it is x-10. Complement/reflection swaps the two residues and shifts the reflection axis under G. Thus the other tile is exactly RC of the new virtual tile, with reflected trim lengths.

**Exact zero-gap G gate.** If neighboring complementary endpoints x and 18-x are adjacent, let s=s(x). The actual output at the first position of the right tile is

    ((x+1-s)%10)+((18-x+s)%10)=9.

The two virtual expanded outputs would occupy the same position, with complementary non-nine values. Replace that overlap by 9, deleting the last virtual cell of the left tile and the first virtual cell of the right tile. This is exact for every endpoint x!=9; no cap-specific enumeration is required. On F even zero-width gaps are valid because the entering carry still comes from the complementary non-nine neighbor; no pending-digit shift occurs.

Consequently let i_a=[G and a=0], i_b=[G and b=0]. On G delete i_b cells at the first end of the virtual V output and i_a at its last end; on F neither. If the surviving output is nonempty with non-nine entries, trim r_L and r_R leading/trailing nines. The exact parameter map is

    w' = w + g - i_a - i_b - r_L - r_R,
    a' = a - g + 2 i_a + 2 r_R,
    b' = b - g + 2 i_b + 2 r_L.

Here g=0/1. All outputs are nonnegative. In particular the period 2w+a+b is invariant, and a-b stays odd. The newborn reserve may be one or zero; the next G at a zero reserve *creates* one nine at the seam, without any globally synchronized collision. F trim may increase a reserve by any even amount. The cap may be asymmetric and the two stocks can be at different stages of their release. The grammar is closed under any finite or infinite sequence of F/G, with period fixed and no lower bound on individual nonnegative reserve sizes. At every nondegenerate phase one of a,b is odd and hence at least one, giving a literal q=9 marker. All-nine output is a separate absorbing interior state **provided** subsequent physical ports stay opposite; the homogeneous ring itself admits those ports. An all-nine degeneration cannot be treated as an unconditional physical carry assertion.

This is stronger than merely observing growth of separated caps for 122 steps, and is an all-time *interior* stock invariant. The two alternating gaps need not exhaust at the same time. It is not a periodic-head wrap or a finite-integer construction. An actual finite region must have the two exact carry ports and the G pending residue at its ends, and an odd marker in that region; its physical leading boundary and true center still need a repeatable closure. At boundary mismatch the local update can change a tile, so arbitrarily many initial copies do not prove infinite physical survival. A finite seed must have a genuine birth/repair mechanism at the interfaces, or exact all-time matching. Do not equate arbitrary clocks in the interior with an externally selectable clock for an actual decimal integer.

## Physical finite-reserve bootstrap

The exact P53 phase-one cap is
    A=(1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2).
Set B=RC(A), X=B ++ [18] ++ C(A), Y=C(X)=RC(X). Both X,Y are palindromic length 105. Consider actual folded words
    A 9^u X 9^v Y 9^z B 18^k, odd center coefficient 18,
with u,v,z>=1 and k>=15. The source leading pair sum is positive; it can be realized as a finite positive integer by choosing high digit min(q,9), low digit q-high digit, and the true center digit 9.

An exact independent replay has 122 clocks (FFFG repeated 30 times, then FF) with actual leading carry, actual center, and a protected odd q in the exterior on each of 123 rows. The reference stocks 100,100,100,200 permit a canonical cut at each phase. Subtract 99,99,99,185 to obtain the minimal source 1,1,1,15. The same 122 physical transitions hold on this minimal source. All four stock insertions are valid independently at every clock (488 gates). In particular all three minimal nine reserves become ZERO at t=4, but the next clock is F; terminal reserve is zero at t=120,121, also both F. At every G before 122 the isolated internal tile width is <=105; at t=4 the sole width106 occurs. Final exact sizes are (u+28) of 18, (v+26) of 9, (z+28) of 0, (k-15) of 18, true center coefficient18. The 79-cell cap at the left is V_122 with its first entry changed 10->9; the right is C(V_122) with last entry changed 8->9. The release thus creates genuine boundary defects, not a cyclic return. Interior copies not adjacent to these extreme releases have the unmodified cap V_122 or RC(V_122), by the local grammar.

The proof of the 488 insertion gates is not extrapolation from sampled widths: at a cut i insert repeated s if floor((s+l_i)/10)=l_i and floor((s+h_i)/10)=h_i. This preserves all original carries including the leading and terminal ports. Let L,H be inserted residues. F inserts L+H at i. G inserts L+H at i when the old pending high digit equals H, or at i+1 when the original low digit at i equals L. These alternatives preserve all old output pairs and the physical center (for a terminal cut use the first alternative). Independent cuts may be pumped any number of times; the output cuts stay within their designated homogeneous runs including empty runs, so induction applies for every parameter tuple. Code checks the exact gate and direct arithmetic for the minimal row at each clock. This proves only the finite bootstrap, not its repeatability.

## Compact replay of the arbitrary-clock grammar

Standard Python, no solver. This is a check of the explicit symbolic proof above, including asymmetric tiles, unequal gaps, independently zero reserves, and degenerate outputs. Tested 4704 exact periodic transitions. The periodic simulation is only for interior algebra, not a claim about a physical finite head.

```python
from itertools import product
C=lambda x: tuple(18-v for v in x)
RC=lambda x:C(x)[::-1]
def periodic_step(q,g):
    n=len(q);L=[];H=[]
    for i,x in enumerate(q):
        l=next(int(q[(i-j)%n]>9) for j in range(1,n+1) if q[(i-j)%n]!=9)
        h=next(int(q[(i+j)%n]>9) for j in range(1,n+1) if q[(i+j)%n]!=9)
        L.append((x+l)%10);H.append((x+h)%10)
    return tuple(L[i]+H[(i-g)%n] for i in range(n))
def macro(x,a,b,g):
    left=int(x[0]>9);right=int(x[-1]>9)
    p=(9,)+x+(9,);L=[];H=[];l=1-left;h=1-right
    for z in p:l,d=divmod(z+l,10);L.append(d)
    for z in p[::-1]:h,d=divmod(z+h,10);H.append(d)
    H.reverse()
    if g:
        out=tuple(L[i]+H[i-1] for i in range(1,len(p)))
        assert out[0]!=9 and out[-1]!=9 and len(out)==len(x)+1
        leftcut=int(b==0);rightcut=int(a==0)
        v=out[leftcut:len(out)-rightcut]
        a=a-1+2*rightcut;b=b-1+2*leftcut
    else:
        v=tuple(L[i]+H[i] for i in range(1,len(p)-1));leftcut=0
    if all(z==9 for z in v):return (),None,None,0
    Ltrim=next(i for i,z in enumerate(v) if z!=9)
    Rtrim=next(i for i,z in enumerate(v[::-1]) if z!=9)
    return v[Ltrim:len(v)-Rtrim],a+2*Rtrim,b+2*Ltrim,leftcut+Ltrim
cnt=0
for w in (1,2,3):
    for x in product((0,4,8,9,10,14,18),repeat=w):
        if x[0]==9 or x[-1]==9:continue
        for a,b in product(range(4),repeat=2):
            if (a-b)%2==0:continue
            p=x+(9,)*a+RC(x)+(9,)*b
            for g in (0,1):
                y=periodic_step(p,g);v,a2,b2,shift=macro(x,a,b,g)
                assert 9 in y
                if not v:assert all(z==9 for z in y)
                else:
                    z=v+(9,)*a2+RC(v)+(9,)*b2
                    assert len(z)==len(p) and (a2-b2)%2==1
                    assert z==y[shift:]+y[:shift]
                cnt+=1
assert cnt==4704
print("PASS",cnt)
```

## Next exact gate

Seek a physical moving exterior/center interface to an odd-period alternating-gap body, using its variable-time local release rather than trying to restore one exact symmetric cap every H clocks. At a G zero reserve, the new seam is forced q=9 with actual complementary endpoint carries; this permits an interface to trade one cell of cap width for a new reserve. For a genuine finite renewal the two boundary defect caps from the bootstrap must be absorbed or regenerated with true leading carry, pending high digit and true center, preserving at least one full odd-period protected interval. The interior closure alone leaves that exact physical gate open. No Lean 4.19 executable or kernel replay was available in this session; Serotine registration was rejected at capacity. No new axioms or altered reverse/add definitions are proposed.
