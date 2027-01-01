# Immediate odd-to-even signed-factor renewal: complete classification and escape

Independent delayed-overlap / multicap lane, 2027-01-01. Source context: 066d457ec52fe9779876baf39f78146a28e4fecc, noncanonical-fg-rank-recovery.md. This is a mathematical draft, not a Lean-checked theorem or an existence proof.

## Definitions and main result

Write Q=10^p (p>=5), R=10Q, and rho_k for exactly k-digit padded reversal. F(n)=n+rev(n) uses the true, unpadded decimal reversal. A factored state at width L has Q=10^floor(L/2), and either Q-1 or Q+1 divides it. Consider a true odd-width 2p+1 factored n whose next state has true width 2p+2. If n is not a palindrome and F(n) is factored at the NEW rank, the only possibilities are:

* minus -> minus: F(n)=(R-1)*11*10^(p-1).
* plus -> plus: F(n)=(R+1)*11*10^(p-1), p odd.
* plus -> minus: F(n)=(R-1)*(Q+1), p odd.
* minus -> plus: impossible for safe n.

All three permitted endpoint families are attained by arbitrary payloads (conditions below). The result allows arbitrary actual head, digit borrows/carries, and both old divisibility chambers. In particular a retained old factor cannot be assumed when the true width increases. This is a one-clock classification, NOT a classification of the delayed recovery in #964.

## Exact odd-width chambers

Let n=a Q^2+u Q+v, 1<=a<=9, 0<=u,v<Q. Its exact unpadded reversal is 10Q rho_p(v)+10 rho_p(u)+a, even when v ends in zero.

Minus factor: a+u+v is Q-1 or 2(Q-1). In the low chamber n=(Q-1)(aQ+E+1), u=E-a, v=Q-1-E, a<=E<Q. Put e=E mod 10.

If e>=a, reversal preserves the old factor and F(n)=(Q-1) A, A=(a+10)Q+E-10 rho_p(E)+1-a. Actual growth requires A>=10Q+11, and A<= (a+11-e)Q-a, so e=a and A ends in 1, A<=11Q. New minus factor would require A divisible by (10Q-1)/9: the first multiple above the growth threshold is already >11Q. New plus factor requires divisibility by (10Q+1)/g with g=gcd(Q-1,11) (1 or 11). For g=1 no multiple fits; for g=11 only 12(10Q+1)/11 fits, ending in 2, contradiction.

If e<a, put d=a-e in 1..9, write E=10^t J+e where 1<=t<=p-1 is the borrow length, J units nonzero, W=10^(p-t), 0<J<W. (E>=a rules out E=e.) The exact carry correction is
F(n)=(Q-1) A+11(Q-W),
A=(10+d)Q+10^t J-10 rho_{p-t}(J)+1-d.
This follows by reversing the subtraction E-a: rho_p(E-a)-rho_p(E)=(11-a)Q/10-11W/10. The raw head is 9+d, hence genuine growth. Let H=rho_{p-t}(J).

For new minus, write F(n)=(R-1)B, Q<=B<=2Q. Reduction modulo Q-1 gives B=[k(Q-1)+11(1-W)]/9. Bounds imply 10<=k<=19. Substitution gives 9A=k(R-1)+11-110W and k=2-d mod10. Therefore
9(10^t J-10H)+110W=(10k-90-9d)Q+2-k+9d.
LHS strictly positive and <=20Q. Of the nine (d,k) candidates only (1,11),(6,16) survive (the other coefficients are <=-3 or >=35). For (1,11):
9(10^(t-1)J-H)=11(10^(t-1)-1)W.
If t>=2 the RHS is larger than 9*10^(t-1)*W, impossible. Thus t=1 and J=H. B=11W=11*10^(p-1). This family is genuine: choose any palindrome J of padded width p-1 with nonzero units, a=e+1, e in 0..8, exclude e=4 to guarantee unequal endpoint digits. The true next state is the stated minus cap. For (6,16), t>=2 impossible since LHS<=9Q+110W<=10.1Q <16Q+40. For t=1 the equation is 9(J-H)=5W+4. Its positive skew has LSD6, so outer signed difference must be 4 (the other possibility -6 cannot produce a positive skew); its magnitude is <0.5W, contradicting (5W+4)/9>0.5W.

For new plus, write F(n)=(R+1)B, Q<=B<2Q. Let g=gcd(Q-1,11). Then B=k(Q-1)/g+1-W, and A=k(R+1)/g-1-10W. Necessarily k=2-d mod10 and
g(10^t J+10(W-H))=(10k-g(10+d))Q+k+g(d-2).
Modulo 9 gives k=2g mod9. If g=1 only k=2 fits B, contradicting d>=1. If g=11, 12<=k<=23, so k=13 or 22. k=22 forces d=0 mod10; k=13 forces d=9, giving a strictly negative RHS. No solution.

Minus high chamber: let x=Q-1-u, y=Q-1-v, x+y=a. Direct reversal gives F(n)=(Q-1)((11+x)Q+11-x). For new minus the relevant modulus is (10Q-1)/9; multiplying the quotient by 10 leaves the small positive residue 121-9x, so impossible. For new plus the modulus is (10Q+1)/g; multiplying by 10 leaves 99-11x. Only x=9 can work, forcing a=9,y=0. The source is a string of 9s except the true central digit 0, a palindrome. Excluded.

Plus factor: a-u+v=0 or Q+1. In the low chamber n=(Q+1)(aQ+E), u=E+a, v=E, 0<=E<=Q-1-a. Put e=E mod10.

If a+e<=9, F(n)=(Q+1)A, A=aQ+E+10 rho_p(E)+a. Growth implies A>=10Q-9, while A<=(a+e+2)Q-11, so a+e=9. Then 10Q-9<=A<=11Q-11 and A ends in 9. New plus requires A divisible by R+1 (gcd(Q+1,R+1)=1); only R+1 fits and ends in 1, impossible. New minus requires A divisible by (R-1)/g, g=gcd(Q+1,11). For g=1 only R-1 fits; for g=11 only k=11,12 fit and A ending 9 forces k=11. Thus A=R-1. Write E=10J+e; then A=R-1 iff J+rho_{p-1}(J)=10^(p-1)-1. By uniqueness of symmetric raw-sum vectors (proved below), all paired sums are 9. This is possible precisely when p-1 is even, i.e. p odd, and permits arbitrary complementary J. Source head sum 9 proves nonpalindromicity. F(n)=(R-1)(Q+1) is the canonical minus power-of-ten cap, also safe.

If a+e>=10, put d=a+e-10 in 0..8. Write E=10^t(J+1)-10+e, with carry length 1<=t<=p-1 (E+a<Q), W=10^(p-t), 0<=J<W, J units <=8, H=rho_{p-t}(J). Then
F(n)=(Q+1)A-11(Q-W),
A=(11+d)Q+10^t(J+1)+d-10W+10H.
Indeed rho_p(E)=(e+1)Q/10-W+H, and reversal of E+a has the exact carry correction -11(Q-W). Raw head 10+d ensures true growth.

For new minus, B=F(n)/(R-1), g=gcd(Q+1,11); reduction gives B=k(Q+1)/g-1-W and A=k(R-1)/g+1-10W. Thus k=1-d mod10 and
g(10^t(J+1)+10H)=(10k-g(11+d))Q+g-k-gd.
If g=1, only k=2 fits B, forcing d=9, impossible. If g=11, 12<=k<=23. LHS positive and <=22Q; the only candidates are (d,k)=(4,17),(8,23), with coefficients 5,21 respectively (others <=-16 or >=26). For (4,17), 11(10^(t-1)(J+1)+H)=Q/2-5. If t>=2, the units of H must be 5 (reduce modulo 10); J then has padded leading 5, making 10^(t-1)(J+1)>=Q/20>Q/22. Impossible. For t=1, J+H=(5W-5)/11-1, where p odd, m=p-1 even >=4. This is the decimal word 4545...44. It cannot be a sum of m-digit padded reversals: outer raw sum 4, both outer carries zero; next raw sum 4 (14 would force outer high carry), so high incoming carry at that next pair must be 1 to produce high digit 5. If m=4 this contradicts the central matching carry. If m>=6, next low digit is 5 and high digit 4 with high outgoing carry 1, requiring raw sum 5 or 15 from low but 13 or 14 from high, impossible. For (8,23), t>=2 impossible by LHS<=11(Q+10W)<=12.1Q; t=1 gives J+H=(21W-21)/11. This starts with 1 and ends with 9; the outer raw sum must be 9, so J+H<1.1W, contradiction to (21W-21)/11>1.1W. The excluded p=3 case genuinely has an extra endpoint, hence p>=5 is essential here.

For new plus, B=F(n)/(R+1), then 9B=k(Q+1)-11(1+W), 10<=k<=19, 9A=k(R+1)-11-110W. Hence k=1-d mod10 and
9(10^t(J+1)+10H)+20W=(10k-99-9d)Q+k-11-9d.
LHS positive and <=20Q. Only (d,k)=(0,11),(5,16) survive. For d=0, t>=2 gives LHS<=9Q+110W<=10.1Q<11Q; t=1 gives J+H=W-1, so p odd and arbitrary complement pairs, J units <=8. Then B=11W. Choose a+e=10, a!=e to guarantee safety; e.g. a=1,e=9 with J units <=8. For d=5, t>=2 is impossible by the same bound; t=1 gives 9(J+H)=14W-13, impossible modulo9. The only plus->plus endpoint is thus the stated canonical cap.

Plus high chamber: u=x, v=Q-1-y, x+y=a-2, 0<=x,y<=7. Literal F(n)=(x+12)Q^2+(2x-9)Q+x+1. Multiplying by100 modulo R-1 and R+1 gives respectively 121x+22 and 81x+202, both positive and smaller than the modulus. No new factor.

## Canonical exits: global obstruction to continuously factored renewal

At rank r=p+1 let P=10^(r-2), Qr=100P. The three endpoint numerals are A=(Qr-1)(10P+1), B=(Qr-1)11P, C=(Qr+1)11P. The following rows give coefficients (alpha,beta,gamma) of the TRUE original iterates alpha P^2+beta P+gamma, not a padded virtual orbit. The rows follow by decimal normalization in base P (borrow a negative low block from the middle, a negative middle block from the high; reverse the three actual digit blocks, omitting padding on the high block). For r>=8, all listed high/middle/low coefficient magnitudes are <P, and each block has stable leading/trailing short constants separated by zeros or nines. For r=6,7 the same identities hold by literal verification.

A: (1000,90,-1); (11000,-110,0); (11000,9790,-99); (22000,8580,-88); (44000,6160,-66); (88000,1320,-22); (176000,-7370,66).
B: (1100,-11,0); (1100,9889,-99); (2200,8778,-88); (4400,6556,-66); (8800,2112,-22); (17600,-6776,66); (83600,35464,-363); (157300,-28083,275).
C: (1100,11,0); (1100,1111,11); (2200,2222,22); (4400,4444,44); (8800,8888,88); (17600,17776,176); (84700,85547,847); (159500,160105,1595).

Each final row has width 2r+2. Neither new factor 1000P-1 nor 1000P+1 divides it: multiply by 10^6 modulo either factor to obtain the constant alpha +/-1000 beta+10^6 gamma. All six constants are nonzero and have absolute magnitude below the modulus for r>=9; r=6,7,8 can be checked directly. This excludes a positive finite seed whose trajectory remains in the rank-aligned union of the two factors forever, once its width is at least 11 and at odd width: strict increase F(n)>n ensures an eventual odd-to-even growth, the classification forces one of the three caps, and its finite exact escape violates membership. More generally any eventually continuously factored orbit is impossible. This does NOT exclude an infinite orbit with repeated unfactored delays, precisely the remaining goal. Nor does it assert the canonical exits are palindromic.

## Time-skew coalescence, useful but not closed

For p>=5, P=10^(p-2), Q=100P, let D=10P+90 and D'=21P; n=(Q-1)(D+1), m=(Q-1)(D'+1). The skew E=D-rho_p(D)=P+89 and rho_p(E)=98P+10. The first overlap is F(n)=(Q-1)(Q+E+1). Its head1 tail0 means it is safe. The exact odd-width no-borrow identity gives
F^2(n)=(Q-1)(11Q+E-10rho_p(E))=(Q-1)(Q+21P-11)=F(m).
Both n and m are safe: n head1 tail9, m head2 tail9. For finite least palindrome hitting time h, h(n)=h(m)+1. This is genuine arbitrary-width positive time-skew, not an all-time recurrence: its fixed rank cannot supply an infinite descent and the target overlap has units8, not9.

Same-next rigidity: for two equal-width inputs their mirrored raw-sum vectors must coincide if F agrees. Indeed their symmetric difference polynomial has coefficients in [-18,18]; remove zero outer coefficients, then any nonzero outer coefficient is divisible by10 from the units equation. Its magnitude >=10 dominates the rest (<2 times its place value), contradiction. Across distinct true widths only adjacent widths can coalesce (F(n)<2*10^width); smaller predecessor grows, larger is flat. The larger raw outer sum is 1 since its next starts1, the smaller outer sum is 11 from the units congruence and genuine growth. Consequently #964's E3 overlap (outer sum7) cannot be made into an adjacent-width one-step alias; equal-width coalescence retains its raw outer sum. Disjoint plus and minus states of the same even width have respectively palindromic and anti-complement folded sums, so their only common raw row is all9, whose next is a palindrome. Low first-overlap minus and plus also cannot same-next at equal odd width: minus head raw sum plus true center digit is odd, plus is even (a=1). These restrictions motivate an unfactored intermediate, not merely a different representative of the same one-step fiber.

## Replay (diagnostics, not the proof)

Python 3 exact integers, no external dependencies. The exhaustive low-chamber census at p=3,4,5 produced:
p=3: minus->minus 81; plus->minus (head9) 90; plus->plus 81; plus->minus (head14) 25.
p=4: minus->minus 810 only.
p=5: minus->minus 810; plus->minus (head9) 900; plus->plus 810.
These counts include palindromic sources if present; the classification is a safe-source statement.

```python
from collections import Counter
def F(n): return n+int(str(n)[::-1])
for p in (3,4,5):
    Q=10**p; R=10*Q; C=Counter()
    for a in range(1,10):
        for E in range(a,Q):
            n=(Q-1)*(a*Q+E+1); z=F(n)
            if len(str(z))==2*p+2:
                for s in (-1,1):
                    if z%(R+s)==0: C['minus',s,a-E%10]+=1
        for E in range(Q-a):
            n=(Q+1)*(a*Q+E); z=F(n)
            if len(str(z))==2*p+2:
                for s in (-1,1):
                    if z%(R+s)==0: C['plus',s,a+E%10]+=1
    print(p,C)
tables=[
[(1000,90,-1),(11000,-110,0),(11000,9790,-99),(22000,8580,-88),(44000,6160,-66),(88000,1320,-22),(176000,-7370,66)],
[(1100,-11,0),(1100,9889,-99),(2200,8778,-88),(4400,6556,-66),(8800,2112,-22),(17600,-6776,66),(83600,35464,-363),(157300,-28083,275)],
[(1100,11,0),(1100,1111,11),(2200,2222,22),(4400,4444,44),(8800,8888,88),(17600,17776,176),(84700,85547,847),(159500,160105,1595)]]
for r in range(6,80):
    P=10**(r-2); Q=100*P
    starts=[(Q-1)*(10*P+1),(Q-1)*11*P,(Q+1)*11*P]
    for n,table in zip(starts,tables):
        for a,b,c in table:
            assert n==a*P*P+b*P+c
            last=n
            n=F(n)
        assert len(str(last))==2*r+2
        assert last%(10*Q-1) and last%(10*Q+1)
for p in range(5,80):
    P=10**(p-2); Q=100*P
    n=(Q-1)*(10*P+91); m=(Q-1)*(21*P+1)
    assert F(F(n))==F(m)
    assert all(str(x)!=str(x)[::-1] for x in (n,F(n),m))
print('PASS')
```

## Next distinct constructive obligation

The first even unfactored row after a genuine growth is essential. Seek a two-clock odd G -> even F (or a variable delayed even sequence) that restores a different rank-aligned cap, with a parameterized set of endpoint types and strictly positive time-skew meetings; do NOT rescan just b3 or treat old factor retention as sufficient. Use exact numeric inverse conditions on the NEW target quotient and the true even-width raw-sum row. Allow arbitrarily many unfactored clocks if necessary; a candidate closed class must demonstrate all-time safety and unbounded rank, not just another isolated bridge. No Lean compiler was available in this execution environment; no checked declaration or existence claim.
