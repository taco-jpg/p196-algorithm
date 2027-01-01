# Width-dependent complementary contact, alternating bridge and physical GF birth

Status: exact paper derivation plus executed arithmetic regression; the accompanying original CompleteStep Lean source candidate is NOT compiled or kernel-replayed in this session. No infinite renewal or decimal Lychrel seed is claimed.

Original definitions: lean/P196/FoldedCarryTransducer/Definitions.lean, especially State, Transition, emit, Terminal, terminalExtra and terminalCenter. Parent verified P53PureDoubleSplit blob 4e72bb7576c9309509328a6259682b77e25ebdc3 (commit 47697e6e93953e6e07af374e3b23a3f5cc5facdf).

## 1. Exact contact equations at every finite width

At exterior-to-center folded column i, q_i is the raw pair sum in 0..18, l_i forward carry and h_i backward carry (l_{i+1}=floor((q_i+l_i)/10), h_i=floor((q_i+h_{i+1})/10)). Write normalized digits x_i=q_i+l_i-10*l_{i+1} and y_i=q_i+h_{i+1}-10*h_i. Actual F emits x_i+y_i, G emits x_i+y_{i-1}, with initial delayed y_{-1}=1 at G. The true terminal rules are precisely the unchanged definitions.

Compare two translated blocks q,r of the same width d. Define e_i=q_i+r_i-18, A_i=l_i+L_i-1, B_i=h_i+H_i-1, U_i=x_i+X_i-9, V_i=y_i+Y_i-9. Capitals L,H,X,Y refer to r. Then EXACTLY
```
U_i=e_i+A_i-10*A_(i+1)
V_i=e_i+B_(i+1)-10*B_i
e'_i=U_i+V_i       (F)
e'_i=U_i+V_(i-1)   (G)
```
where V_-1=D is the sum of the two actual delayed digits minus 9. There is no assumption that the two blocks have independently selectable clocks. This works for every shared actual F/G, at every width and at contact, including off-complement defects. The outgoing delay mismatch at G is V_(d-1), not V_d.

For signed forward/reverse radix polynomials E=sum e_i*10^i, Erev=sum e_i*10^(d-1-i), exact telescoping yields
```
Uval=E+A_0-10^d*A_d
Vrev=Erev+B_d-10^d*B_0
E'_F=Uval+sum V_i*10^i
E'_G=Uval+D+10*sum V_i*10^i-10^d*V_(d-1)
```
These are coefficient-level signed radix identities, not standard decimal reversal of a signed integer. Width zero passes both carry ports and the delayed digit unchanged.

### Necessary AND sufficient one-clock complementary contact tests

Suppose e=0. Let A=A_0, B=B_d. A nine transmits both carries; any nonnine resets both carry directions to its sign (0 for <=8, 1 for >=10). Complementary nonnines reset the carry errors to zero. If j,k are the first and last nonnine indices, the exact error strips are
```
U_i = -9*A (i<j), A (i=j), 0 (i>j)
V_i = 0 (i<k), B (i=k), -9*B (i>k).
```
If the entire block is nine, U_i=-9*A and V_i=-9*B throughout.

For d>=2 and at least one nonnine, F preserves complement at every output column iff A=B=0. Proof: the two strips are disjoint except possibly at the single nonnine j=k. If j=k and d>=2, at least one outer nine forces its strip's mismatch to vanish, and the other mismatch must vanish at j. For d=1 and nonnine, F iff A+B=0. For all-nine of any positive width, F iff A+B=0.

For G and a nonnine, the exact necessary and sufficient conditions are
```
j=0: D=-A;     j>0: A=D=0;
k=d-1: B arbitrary;   k<d-1: B=0.
```
Proof: the shifted V strip begins at k+1, strictly after j, so it cannot cancel U. The only possible cancellation is at index zero against D. If the last column is a nonnine, B is invisible in this output block but exported to the next guard as delay mismatch B. Otherwise B is forced zero. For all-nine, G iff D=9*A and (d=1 or A+B=0).

This is the precise extra degree of freedom at complementary contact: a growth-only step can absorb one incoming carry mismatch against a delayed digit and export another as a unit delayed-digit mismatch, even when strict complemented ports fail. It is not legitimate to impose matched ports as a necessary G condition. At an F, a nontrivial nonnine cap of width >=2 has no such freedom.

## 2. A finite connecting guard with arbitrary specified ports

Let a guard b of length n between physical blocks have given forward input a and backward input c, and desired forward output L, backward output H, and final high normalized digit P. For n=0 it must simply pass both ports and the old delay. For n=1, b=10*H+P-c must lie in 0..18 and floor((b+a)/10)=L. These conditions are exact. For n>=3 any of the 2^4*10 combinations of a,c,L,H,P is achievable algebraically:
```
b[0]=18*H
b[n-2]=18*L
b[n-1]=(P-c) mod 10                if L=0
b[n-1]=9+((P-c-9) mod 10)          if L=1
```
Choose any digits 0..18 in intervening cells. First and penultimate cells reset the required carries; the last coefficient has the correct residue and lies in 0..9 or 9..18 with its incoming forward carry L. Thus it has precisely the required forward output and final high digit. This is a one-row bridge, NOT a license to choose the next guard independently.

For translated complementary blocks Q,comp Q, the bridge must satisfy the tests of section 1 with the actual outer and inner carries. On direct contact n=0 these ports can be read from the first/last nonnine of Q. With n=1 they can be solved by the displayed equality instead of a guard enumeration.

A homogeneous spacer q=9 with n>=1 and constant forward/backward carries l,h emits 9*(2-l-h) throughout on F. On G its first coefficient is 9*(1-l)+previous_high_digit and the remaining n-1 coefficients are 9*(2-l-h); it exports delay 9*(1-h). This includes n=1. A spacer E=0 or18 of positive width has normalized low digits [l,0,...] or [8+l,9,...], and normalized high digits [...,0,h] or [...,9,8+h], respectively. The same contact identities give exact first/last emissions even at n=1; no large-width approximation.

## 3. Alternating signed flux bridge and actual new stock

Take two same-width blocks with errors e_i=(-1)^i*e_0. If their coefficients reset opposite carries at every cell, with matched complementary incoming ports, then U_i=V_i=e_i exactly. A G with D=-e_0 annihilates every interior output error while exporting e_(n-1)=(-1)^(n-1)*e_0. The width parity therefore controls the sign of the transported delay error. An F doubles the errors as long as the opposite carry-reset condition holds. This is an exact variable-width algebraic error bridge; it is not an indefinitely valid F rule without that carry hypothesis.

A particularly simple choice also creates two homogeneous nine stocks: Q alternates a,18-a and R alternates 18-a+e_0,a-e_0, all nonnine, with low input and high terminal carries opposite the first and last coefficient's reset sign respectively. On G every ordinary interior emission is 9 in BOTH blocks (the two neighboring coefficients sum to 18 and the two normalized digits sum to 9). Choose each incoming delay to be 9 minus its first low digit; the first emissions are then 9 as well. The actual even or odd center must still be handled.

Here is an exact, physically realized example with independent N,M>=1, derived using a=4,e_0=2, not a numerical guard scout:
```
source: [10,14] (4,14)^N [2,17,2] (16,2)^M ; odd center SUM 16
G:      [1,6]   9^(2N)   [7,10,10] 9^(2M+1) ; even
F:      [2,12]  18^(2N)  [15,1,2]  0^(2M+1) ; even
```
The source is genuinely realizable by selecting high digits min(9,q_i), low digits max(0,q_i-9), and actual center digit 8. Its leading digit 9 and terminal digit 1 are distinct. The G is forced by q_0=10 and outputs leading digit1/terminal digit0. In the G Walk the state after [10,14] is (overflow,low,high,delay,started)=(1,1,0,4,true), and (4,14) is an exact loop to itself emitting [9,9]. The bridge traverses (1,0,1,3,true), (1,1,0,7,true), (1,0,1,3,true); (16,2) loops on the last state and emits [9,9]. The true center c=16 with low0 and high1 satisfies Terminal, and emits extra pair (16+0)%10+3=9 with no next center. The second clock is genuinely flat because the head is 1 followed by 6. The first nine stock is matched00 (neighbors 6 and 7); the second is matched11 (preceding 10 and true even terminal), so both new extreme stocks are born simultaneously. The bridge emits [15,1,2], witnessing nonpalindrome by its odd coefficient 15.

Original CompleteStep source candidate: ComplementaryContactGF.lean, commit 9d5f57741cba1fbdf1b13fabcc7a8331752c0fcf. It uses the original Walk, appendWalk, Terminal and CompleteStep, fixed local decisions and induction on tile counts. It has NOT been Lean-kernel checked in this execution environment. A true return from the target to a safe stock-growing family is not established.

## 4. Exact true center for a periodic complement body, and a head obstruction

Let a bi-infinite q_i have period p=2d and q_(i+d)=18-q_i, with a nonnine. There are unique two-sided carry streams, obtained by the nearest nonnine in each direction. Complemented translation complements both carry streams and both normalized digit streams. For arbitrary common F/G, the output remains anti-periodic (unless it becomes identically nine, in which case the next carry statement requires special treatment).

The true center is automatic if the periodic reference is reflection-symmetric about the physical full column axis a=L-1: q_i=q_(a-i). Then y_i=x_(a-i) by carry uniqueness. Both output maps q'_i=x_i+y_(i-g), g=0 or1, have exact reflection axis a+g. Hence the actual center moves by g/2, and for an odd output its central coefficient is twice the actual central digit. Restricting a long reference word to a real centered core is valid when actual boundary carries agree; a mismatched incoming low carry resets at the first nonnine. This accounts for the actual terminal rather than choosing a fictitious independent port.

In the pure P53 split let A=A3, W=reverse(comp A). Choose the three nine lengths equal U>=8, the interior extreme lengths equal V=2K+1 with K>=7, and the terminal high stock length K. The source parameters are u=U-8,y=z=U-5,v=V-4,w=V-5,k=K-7. The result is the prefix A 9^U W 18^V comp(A) 9^U reverse(A) 0^V A 9^U W 18^K with true center sum18. It lies on the exact ring T comp(T), T=A 9^U W 18^V. Reflection about the middle of the 18 run holds because reverse(W)=comp(A). Its full physical width is L=6d-V, where d=2*len(A)+U+V. This gives a genuine ring-centered initial row, not an all-time ring.

**No-go for guard-free exact periodic physical reflection (including the exceptional G cancellation).** Suppose at every clock a safe actual positive orbit's entire raw symmetric column word equals the length-L prefix of a periodic reference of a fixed period p, and the reference evolves by the shared F/G maps. Assume L sufficiently large (e.g. >=4p) so the first complete period is within the ordinary paired columns. If the reference ever becomes all9, odd L is impossible (the true center sum is even); even L gives an immediate all9 palindrome at the next arithmetic step. Otherwise the backward carry at the physical head agrees with the reference, as there is a nonnine before the center. At a G, call the reference forward carry at index0 A and its preceding normalized high digit P. If q0=9, A=1 would introduce a low error of one at the first subsequent nonnine, with no corresponding high error, so A=0. If q0!=9 the head low digit differs from the physical low digit by exactly A. Thus output agreement at the head requires A+P=1. If A=0, P=1 and h_0=1 give q_-1=0 or10; the forward carry A=0 excludes 10, so q_-1=0. If A=1, P=0 gives q_-1=9, and q0 cannot be9.

Physical width is unbounded, because each reverse-add increases the positive integer, and every step increases width by at most one. Eventually a genuine growth starts from L divisible by p. At this width physical reflection gives q_-1=q_(L-1)=q0>0. The case A=0 requires q_-1=0, contradiction; the case A=1 requires q0=q_-1=9, also contradiction. This excludes indefinite exact *guard-free* periodic reflection under any physical calendar, without assuming strict matched low ports at G. It does not exclude a finite/moving head guard. In the pure P53 example the critical alignment is reached after V growths, so a safe guard-free reference must cease to describe the physical orbit no later than the next growth. The failure could occur earlier.

A precise head-guard condition for a periodic core beginning at fixed cut h is obtained by comparing actual and reference carries. If the first core coefficient is nonnine, F requires actual forward input equal reference; G permits a difference if the actual preceding high digit plus actual forward carry equals the reference preceding high digit plus reference forward carry. If the first core coefficient is nine and a nonnine occurs later, G requires exact matching of both ports. At recurrent widths L=2h mod p, the ring's preceding coefficient equals its first coefficient and its backward carry at the cut equals its forward carry A. For first nonnine q, the required sum of actual preceding high digit and forward carry is q-8*sign(q), where sign(q)=0 for q<=8,1 for q>=10. This is a concrete port target on the real guard at the recurrent center alignment; a direct head with delayed digit1 and low0 cannot satisfy it throughout.

A sufficient all-time criterion is now explicit: a returning finite head guard (or moving-cut guard with verified width budget), a returning anti-periodic body with reflection at the actual growing center, exact F/G port tests at every clock, and actual unequal output digits at at least one pair each clock. A phase return must respect the growing reflection axis; if the ring has minimal period p and exactly returns, total growth over the return must be divisible by p. Then sufficiently many initial copies give a true finite seed by induction, not by compactness from arbitrary finite shields. No such returning guard has been constructed here. Merely having a high pair sum is not in itself a proof of nonpalindrome; an odd sum or an actual unequal digit pair suffices.

## 5. Executed independent arithmetic regression

120,824 complementary contact cases passed (all q of width 1..3, all 16 independent binary port quadruples, all delay sums -9..9; plus 5,000 longer random cases). 2,880 width/port bridge cases passed (lengths 3..20, all 160 port tuples). 625 physical GF births (N,M=1..25) and 200 direct whole-integer reverse-add comparisons passed. The proof is the exact formulas above, not the finite tests.

Minimal reproduction of physical checks:
```python
from itertools import product
def step(q,c):
    raw=q+([] if c is None else [c])+q[::-1]
    ds=[];carry=0
    for x in raw:
        carry,d=divmod(x+carry,10);ds.append(d)
    g=carry
    if g:ds.append(g)
    m=len(ds)//2
    return ([ds[i]+ds[-1-i] for i in range(m)],
            2*ds[m] if len(ds)%2 else None,g,
            any(ds[i]!=ds[-1-i] for i in range(m)))
for N,M in product(range(1,26),repeat=2):
    q=[10,14]+[4,14]*N+[2,17,2]+[16,2]*M
    z=step(q,16)
    assert z==([1,6]+[9]*(2*N)+[7,10,10]+[9]*(2*M+1),None,1,True)
    assert step(z[0],z[1])==([2,12]+[18]*(2*N)+[15,1,2]+[0]*(2*M+1),None,0,True)
```

The remaining mathematical blocker is the actual recurrent physical guard/reset, not center completion, one-row bridge feasibility or width-uniform local contact. The source candidate uses only original definitions and ordinary Lean proof tactics; no Lean executable or official checker was available locally, so no kernel result is asserted.
