# Forward decorated physical birth and extreme-anchor transport

Source: Recovery962DecoratedNineInverse.lean, exact blob c8c2d370fe43a836e2bb99dc3e78205fd27ba3c7, in this checkpoint directory. This independent result uses its elementary local formula, not an assumed infinite word as a physical seed. **Status: exact paper proof and executed integer regression; not Lean-kernel checked here; no Lychrel existence or all-time renewal proved.**

## A physical FGF birth for arbitrary decoration

Use exterior-to-center symmetric digit sums q_i (0..18), and an optional *actual* center digit. For a positive length-L input, its column coefficients from LSD to MSD are q ++ [2c if odd] ++ reverse(q). Starting carry 0, normalize each coefficient s by (outcarry,digit)=divmod(s+incarry,10). Append final carry exactly when it is 1. Thus this computes the original integer n+reverse10(n), including a true leading carry and true center, without padding the input. For folded position i, let l_i and h_i be its low and high output digits before adding a new leading digit. A flat clock emits l_i+h_i; a growth clock emits 1+l_0 at i=0 and l_i+h_(i-1) at ordinary interior positions. Both carry directions reset to 0 on q<=8, reset to 1 on q>=10, and transmit on 9.

Let u,v>=4 and even N>=4. Index H from -1 to N, with arbitrary binary interior and H_-1=H_0=H_1=H_(N-2)=H_(N-1)=H_N=1. For i=0,...,N-1 set
~~~
z_i = 3 if i even else 6
K_i = (9-z_i+H_(i-1)+H_(i+1)) mod 2
y_i = 9-z_i+9 K_i
D_i = (y_i+2 H_i-H_(i-1)-H_(i+1))/2 + 9 H_i.
~~~
The numerator is nonnegative and even; its quotient is in 1..8. Hence D_i is nonextreme and its outgoing carry in either direction is H_i. This is the decorated-nine formula at a fixed alternating phase. Take the genuine even source row
~~~
[5,14] 0^u D 0^v.
~~~
Every such row is realized by a positive finite number: choose high digits min(9,q_i) and low digits q_i-min(9,q_i), in reverse order on the low half. In particular its first and last digits are 5 and 0, so the seed is not a palindrome.

**Clock 1 (F).** In the decorated interior both carry directions are exactly H from the adjacent source columns. At the first and last decorated columns the adjoining zero stock forces one incoming carry 0 instead of the ideal 1. The frozen endpoint bits give y_0=6 and y_(N-1)=12. Therefore the whole next folded row is
~~~
[11,8,1] 0^(u-2) [1] [y_0-1,y_1,...,y_(N-2),y_(N-1)-1] [1] 0^(v-1)
~~~
with no center. This uses actual output leading digit 6 and trailing digit 5 (nonpalindrome); the leading sum 5+1<10 ensures no growth. The decorated intermediate columns are all nonextreme even after the endpoint reductions; their carry-reset bits are K_i.

**Clock 2 (G).** The exterior q_0=11 forces true leading carry 1. At ordinary interior decorated indices i=1,...,N-1, the new folded sum is the normalized low digit at i plus normalized high digit at i-1. Before the two endpoint reductions its value is
~~~
y_i + y_(i-1) + K_(i-1) + K_i - 10*(K_(i-1)+K_i) = 9,
~~~
because z_i+z_(i-1)=9. The endpoint reductions preserve K and subtract exactly one at i=1,N-1, so those two sums are 8. The adjacent zero and one columns fix the remaining endpoints. Direct normalization of the exterior and terminal columns gives the entire odd row
~~~
[2,10,9,1] 0^(u-3) [1,6,8] 9^(N-3) [8,3,1] 0^(v-2), center=0.
~~~
The actual second pair has low digit 9 and high digit 1, hence the output is not a palindrome. The terminal zero stock has enough columns to ensure the true new center is zero.

**Clock 3 (F).** q_0=2 and q_1=10 force actual exterior digits 2 and 3, with no leading carry. The nine stock is bracketed by 8 and 8, so both incoming carries through it are 0. Its output is uniform 18. Normalizing the remaining finite head and collars gives exactly
~~~
[5,0,9,3] 0^(u-3) [2,12,16] 18^(N-3) [16,6,2] 0^(v-2), center=0.
~~~
This proves a genuine arbitrary-width and arbitrary-interior physical birth, with all three outputs safe and an actual center. It also proves exact coalescence after two clocks: searching different internal H cannot produce different later orbits for fixed u,v,N. It is NOT an all-time construction.

## Exact extreme-anchor support law (arbitrary mixed clocks)

Consider an isolated finite defect between constant extreme tails x,y in {0,18}. Let a be the first index whose coefficient differs from x, and b the index just after the last coefficient differing from y. The case x!=y and a=b is the bare step interface. Exclude the entirely uniform row. The two local carry streams are determined exactly by the tails. In a finite physical row the argument applies until a true end or another defect reaches the collars: use genuine reset columns and do not apply the interior formula at the special leading pair or beyond the true center.

The transformation on the defect support satisfies
~~~
F: a' in {a-1,a}, b' in {b,b+1}
G: a'=a, b'=b+1.
~~~
Proof for left tail 0: q_a in 1..18. With low incoming carry zero, the low digit at a is q_a mod 10. The high digit at a-1 (a zero) is precisely the carry leaving q_a in the high-to-low direction. On G, their sum is q_a for q_a<=8, 9 or 10 for q_a=9, and q_a-9 for q_a>=10. It is strictly positive, and every earlier position is zero. On F the carry into a-1 is either 1, extending the support left by one, or 0, in which case q_a<=9 and the output at a is positive. There is no contraction or larger expansion.

For right tail 0: q_(b-1) in 1..18, high incoming carry zero. On G the new coefficient at b combines the low digit at the zero column b (the carry leaving q_(b-1)) with the high digit at b-1 (q_(b-1) mod 10). The same three cases give a strictly positive coefficient and all subsequent coefficients zero. On F either the low carry into b is 1, extending support, or it is zero and q_(b-1)<=9, so the high digit at b-1 is positive. For either tail 18, complement the coefficient q to 18-q and each carry c to 1-c; normalization complements each output digit to 9-d. This proves the same support laws at an 18 tail, independently of the other tail. The proof also covers equal extreme tails with a nonempty defect.

Hence an isolated support has width at least its initial width plus the number G of genuine growth clocks. No bounded-width or translated finite interface between extreme anchors can be an all-time regenerative writer, even with variable F/G schedules. If two such isolated defects bound a finite extreme stock, its intervening gap shrinks by at least one per G until contact. This does not exclude collision-induced creation of new extreme stock or interaction with the physical ends. A renewal must exploit those mechanisms.

## Exact leading-pair growth budget and neutral transport

For actual outer pair sum q in 1..18, let c in {0,1} be the incoming high carry. If q+c<=9, g=0 and q'=2q+c. Otherwise g=1 and q'=1+q mod 10. This graph has the following integer potentials, indexed q=1..18:
~~~
p = [0,-1,-1,-2,-2,-2,-2,-3,-3,-3,-3,-3,-3,-3,-3,-4,-4,-4]
r = [-3,-2,-2,-1,-1,-1,-1,-1,-1,-2,0,0,0,0,0,0,0,0]
~~~
For each of the 36 edges, 4g-1 >= p(q')-p(q) and 1-2g >= r(q')-r(q). Summing gives (T-4)/4 <= G <= (T+3)/2. The abstract cycles (1,2,5,10) and (8,17) attain 1/4 and 1/2 respectively; this does not assert that every graph cycle lifts to physical orbits.

A homogeneous block x in {0,9,18} on folded interval [a,b] preserves a homogeneous neutral interior on [a+1,b-1] after F and [a+1,b] after G. Indeed 0 and 18 reset the carry, and in the interior both digits are respectively 0 or 9. A 9 stock transmits constant carries and emits a uniform sum in {0,9,18}; under F all of [a,b] is preserved. Under G the high partner is at i-1. Induction gives a neutral core on [a+T,b-F] whenever nonempty. A decorated source has no neutral coefficients, so a reset on the original stock coordinates (or shifted by d between 0 and the increase of halfwidth) requires 2F+G>=N for a stock of width N. A bounded-time macro cannot regenerate arbitrary-width decoration in the same stock. This is an obstruction even when temporal clocks vary with phase.

For a centered extreme suffix of width w and compatible actual center (even, or odd center x/2), all coefficients from its outer boundary through the central full block are x. After normalization all digits except possibly the first coefficient of this block are x/2. Thus after T clocks the compatible centered suffix has at least w-T+floor((p0+G)/2) pairs whenever positive, p0=initial length parity. This bound keeps the actual center and does not assume a fictitious terminal port.

## Reproducible exact integer regression and forward search

The following Python is a standalone arithmetic reproduction of the physical macro. It is a regression, not the proof of arbitrary width. Executed results: 5,460 decorated births (all interior bits for even N=4..14 at four width pairs); 567 forward searches from the common phase-3 rows (u,v=4..12 and N=4,6,8,12,20,40,80) through clock 1000, all safe over that finite horizon and none returning to the input class. Independently, the extreme support law was tested over all four tail choices and every body of length 0..4 over 0..18, both clocks (1,100,468 cases), and the folded arithmetic was cross-checked with original integer reverse-and-add on 12,000 small physical rows.

~~~
from itertools import product

def step(q,c):
    s=q+([] if c is None else [2*c])+q[::-1]
    carry=0; digits=[]
    for x in s:
        carry,d=divmod(x+carry,10); digits.append(d)
    g=carry
    if g: digits.append(g)
    assert digits[-1]!=0
    m=len(digits)//2
    return ([digits[i]+digits[-1-i] for i in range(m)],
            digits[m] if len(digits)%2 else None, g,
            any(digits[i]!=digits[-1-i] for i in range(m)))

def D(H,i): # H list corresponds to indices -1..N
    z=3 if i%2==0 else 6
    l,h,b=H[i:i+3]
    k=(9-z+l+b)%2
    y=9-z+9*k
    return (y+2*h-l-b)//2+9*h

def birth(u,v,H):
    N=len(H)-2
    assert N>=4 and N%2==0 and min(u,v)>=4
    assert H[:3]==H[-3:]==[1]*3
    q=[5,14]+[0]*u+[D(H,i) for i in range(N)]+[0]*v
    q,c,g,s=step(q,None); assert (c,g,s)==(None,0,True)
    q,c,g,s=step(q,c); assert (c,g,s)==(0,1,True)
    assert q==[2,10,9,1]+[0]*(u-3)+[1,6,8]+[9]*(N-3)+[8,3,1]+[0]*(v-2)
    q,c,g,s=step(q,c); assert (c,g,s)==(0,0,True)
    assert q==[5,0,9,3]+[0]*(u-3)+[2,12,16]+[18]*(N-3)+[16,6,2]+[0]*(v-2)
    return q,c

def returns(q,c):
    if c is not None or q[:2]!=[5,14]: return False
    a=2
    while a<len(q) and q[a]==0: a+=1
    b=len(q)
    while b>a and q[b-1]==0: b-=1
    N=b-a
    if min(a-2,len(q)-b)<4 or N<4 or N%2:return False
    H=[1]+[int(x>=10) for x in q[a:b]]+[1]
    return H[:3]==H[-3:]==[1]*3 and q[a:b]==[D(H,i) for i in range(N)]

if __name__=='__main__':
    checked=0
    for N in range(4,15,2):
        for bits in product((0,1),repeat=N-4):
            for u,v in ((4,4),(4,7),(7,4),(10,11)):
                birth(u,v,[1]*3+list(bits)+[1]*3)
                checked+=1
    print('births',checked)
    tested=safe=0
    for u,v,N in product(range(4,13),range(4,13),(4,6,8,12,20,40,80)):
        q,c=birth(u,v,[1]*(N+2))
        for t in range(3,1001):
            if returns(q,c): raise AssertionError(('return',u,v,N,t))
            q,c,g,s=step(q,c)
            if not s:break
        else:safe+=1
        tested+=1
    print('tested, safe finite horizon',tested,safe)
~~~

Additional exploratory forward trials with 3,000 actual FGF seeds containing short decorated windows between independently selected neutral anchors (fixed random seed 196962), 500 clocks each, found no repeated compressed skeleton with nondecreasing neutral-stock widths. That is a bounded diagnostic, not an exclusion theorem.

## Implication for the constructive target

The arbitrary local decoration freedom can be physically used, with a tiny actual head and actual center, to create extreme stock. But it is consumed as information after F,G, and isolated extreme seams necessarily grow rather than returning. The remaining constructive task is an exact interaction of multiple defect fronts with one another or the true physical ends, producing a new decorated region with a synchronized variable-time return and safe head at every clock. The above proof neither establishes nor rules out that return. No unchanged original existence theorem has been instantiated. Lean 4.19 and the original checker were not available in this execution environment, so these results are explicitly not advertised as kernel-certified.
