# Odd P29 high selector and two-front resource budget

Status: parameter-uniform PAPER PROOF and exact arithmetic reproduction; source candidate for the original Lean 4.19 CompleteStep interface is published, NOT compiled or kernel-replayed in this session. No all-time decimal Lychrel seed is established. The current problem is composable physical reset, not finite safety.

## 1. Two new charge-neutral high births

Use the original [P29NeutralOddRelay](https://github.com/taco-jpg/p196-algorithm/blob/385480b54dd46dafbaca94b138d8706c7c31b472/research/checkpoints/centered-stock-relay/P29NeutralOddRelay.lean), exact blob 825dd6e6109a599758e75a52b43ffb4427d60883. Its A_i,B_i,C_i,D0 literals and physical outer transitions are unchanged. In this note z denotes the true middle digit, so the original Word.center is some (2*z).

For all independent u,v,w >= 0, choose (a,z)=(11,6) or (12,5), b=2a-19, s=4a-37, z1=2z-9, z2=2z1. The following two complete ordinary flat steps hold:
```
A0 9^(u+5) B0 18^(v+5) C0 [a] 9^(w+5) [4,4,14] ; z
A1 9^(u+13) B1 18^(v+5) C1 [9,9,9,10,b] 9^(w+8) ; z1
A2 9^(u+13) B2 18^(v+5) C2 [0,0,0,1,s] 18^(w+8) ; z2
```
The second row's terminal nine stock has matched00 ports (both carries zero); hence the third row has a fresh high stock while its old high and outer nine stocks survive. The high birth itself has matched00 input ports, and the resulting 18 block forces matched11 internal carries. All three row prefixes retain coefficients >9 other than 11. The first word has head 1 and is realizable as a nonpalindromic positive integer, for example by choosing high digits min(q,9) and low digits max(q-9,0).

**Exact local proof.** In the first F, C0 ends in [4,9,9,14,14]. The new selector a>=10 changes the high-side incoming carry at the last 14 from 0 to 1, so the last of the four former terminal nine emissions becomes 10 instead; preceding emissions are unaffected because that 14 forces the same backward carry 1 in both inputs. The selector sees low incoming 1 and high incoming 0, emits 2a-19 (3 or 5), and leaves the original nine stock opposed10. The terminal D0=[4,4,14] emits three nines: its low/high output digit pairs are (5,4),(4,5),(4,5). The low carry into the true odd center is 1 and the center carry out is 1 for both z=5,6, so the center becomes z1=2z-9. In the second F the three nines preceding 10 see matched11, emit zeros; 10 sees low incoming 1 and high incoming 0, emits 1. The low selector b<9 emits 2b+1=s and gives low carry 0 into the following terminal nine stock. The true center with z1=1 or 3 returns high carry 0. Thus the nine stock is matched00, emits 18 throughout, and the true center becomes z2=2z1. Unchanged head and old high stock give the genuine flat clock and both actual exterior carries. All three independent repeat cuts are [30,64,99], each lies within a physical self-loop on both transitions. No bounded-width inference is used for the arbitrary parameters.

Neutrality is exact: C0.sum=321, C1.sum=236, C2.sum=229. The inner masses, omitting stock multiples of 9, are respectively
```
321+a+22+z = 360
236+37+b+z1 = 279
229+1+s+z2 = 243
```
for both selectors. The old high and new high therefore carry a genuine neutral combined interior cap, not an independently neutral center. The new high stock is w+8 instead of the original low birth w+12. The resulting true center digits are 6 or 2, not 9.

The [source candidate](P29OddHighSelector.lean) imports the exact original module and uses its original Valid/CompleteStep and word construction. Exact source commit 93dbe95e1b6d42c938e0177a1f1229a8b7651510. Generation independently checked 114 explicit arithmetic assertions, including physical head/terminal, all repeated cut equalities, two complete folded rows and direct big-integer reverse-add for triples (0,0,0),(1,2,3),(19,5,7),(0,0,100), for both selectors. These are arithmetic checks, not a Lean acceptance. Suggested replay: extract the original multiwall dependencies as in the parent README, compile P29NeutralOddRelay, then this candidate with strict Lean 4.19.0 and official lean4checker; audit the printed axioms.

## 2. Universal physical extremal front (all calendars)

Write input digits low-to-high as x_i, width L, m=floor(L/2), q_i=x_i+x_(L-1-i) for paired columns. Let c_i be the actual forward carry (c_0=0), with c_(i+1)=floor((q_i+c_i)/10) on the full symmetric raw column list. For paired columns the low/high output digits are l_i=(q_i+c_i)%10, h_i=(q_i+c_(L-1-i))%10. Actual flat emissions are l_i+h_i. Actual growth emissions at interior pair i are l_i+h_(i-1); the head and true center use the actual extra digit/column.

For E=0 use rank a=q; for E=18 use a=18-q and complement every digit and carry. The latter is legitimate locally because
```
(9-y)+10*(1-c_out) = (18-q)+(1-c_in)
```
is exactly equivalent to y+10*c_out=q+c_in. The complemented head is not asserted to be an independent canonical numeral.

Let an extreme run E^r be bounded on the exterior side by the last nonextreme pair at j and on the interior side by the first nonextreme pair k, r=k-j-1. A nonextreme true odd center is permitted as a virtual inner boundary at k=m with rank a=2*abs(z-E/2). Assume r>=2 before each step, so the two front emissions cannot overwrite the same cell.

At either front let a in 1..18 be its nonextreme rank and c in {0,1} be the incoming (possibly complemented) carry on the nonextreme side, kappa=floor((a+c)/10). The carry from the extreme side is 0 in the chosen complement convention. In F: if kappa=0 the front stays and its new rank is 2a+c; if kappa=1 it advances one cell into the extreme run and its new rank is 1. In G: the exterior front advances one, the interior front stays at its original folded index; both new ranks are a%10+kappa. These are exact local physical rules, not loose bounds. For a virtual odd center c=0: F with kappa=1 creates a new paired rank 1; F with kappa=0 retains the virtual center with rank 2a; G makes the new actual paired column with rank a%10+kappa. The true center is therefore included without replacing it by a fictitious matched terminal port.

Use the potential p(1)=3, p(2)=p(3)=2, p(4..7)=1, p(8..18)=0. In every F transition, if d is advance,
```
4*d + p(a) - p(a') <= 1.
```
In every G transition p(a)<=p(a'), hence the exterior contributes at most 4 and the interior at most 0 to the same inequality. These inequalities follow directly from the displayed formulas: a=1, 2..3, 4..7 double into the next rank class when kappa=0; the F advance resets to rank1 with old rank at least9; G never lowers p. Telescoping, for P=p(a_outer)+p(a_inner),
```
4*(r0-rt) <= 2*F + 4*G + P_t-P_0 <= 2*F+4*G+6.
```
Also r0-rt>=G until first contact (each growth advances the exterior front). The estimate is valid through the first row with r<=1, including a transition from r=2 to r=0. Do not use the individual rank updates for two fronts attacking the same last cell.

For a genuinely centered extreme stock (all terminal pairs E and, when odd, true center digit E/2), there is only the exterior front. It keeps the true center extreme until the last pair disappears. Its rank advance sum is bounded by (F+4G+p_t-p_0)/4, while the total paired width increases by m_t-m_0. Thus
```
4*(r0-rt) <= F+4G-4*(m_t-m_0)+p_t-p_0 <= F+2G+5.
```
For 11-clock laps of 00001110001, or any rotation, F=7k,G=4k,m_t-m_0=2k, giving at most (15k+3)/4 single-front erosion, at least 2k. For two fronts the upper bound is (30k+6)/4, lower bound 4k. These are all-width and variable-calendar inequalities. The one-front relaxed asymptotic upper bound is attained by a four-lap rank cycle 1->9->4->2->1 with 23 absolute advances in 44 clocks (input carries are relaxed independently; this is not a physical orbit witness).

Original low relay at phase2: r0=w+12, outer rank 1 (last C2 coefficient), virtual inner rank 10, P0=3. Near-contact by k complete P29 laps requires
```
4*(w+11) <= 30*k+3.
```
The initial virtual inner rank10 is forced to become 1 in the very next clock. New high selectors: r0=w+8, P0=1 for both (outer/inner deficit ranks (11,6) or (7,14)), so near-contact requires
```
4*(w+7) <= 30*k+5.
```
These necessary budgets exclude an independently arbitrarily large terminal stock and fixed old stock from making a contact-based reset before that old stock is depleted under a fixed negative drift. If the old high stock really follows v+5-h*k at completed laps and reserve B is required, combine with h*k<=v+5-B. This is conditional on the actual timer continuing; the contact dynamics are not extrapolated. Conversely, the new high stock can be made an arbitrarily long physical shield by increasing w, independent of the actual future growth calendar. That is finite parameter-uniform protection, not infinity.

## 3. Global mass and signed carried charge across moving cuts

At paired cut i take the actual centered digit substring of old length ell=L-2*i. Let S be its digit mass, A its alternating sum starting positive at the low end; K=sum of its outgoing carries, T=their alternating sum, alpha=c_i, beta=c_(L-i). At fixed new cut i, write g for actual overflow and H for the high output digit included by growth (H=1 if i=0 and g=1). Exact identities are
```
S_new = 2*S - 9*K + alpha-beta + g*H
A_new = (1+(-1)^(ell-1))*A + alpha+(-1)^(ell-1)*beta -11*T
        + g*(-1)^ell*H .
```
If the cut advances by one, remove both new outer digits l,h: S_new becomes S_new-l-h and A_new becomes -A_new+l+(-1)^(ell+g-1)*h. This is a direct sum of the actual column equations, with reversal sign (-1)^(ell-1) and no assumed external clock. Apply equally to complemented digits/carries on a high stock, using the actual complemented newly included digit.

Track a cut at j+2 in an extreme spacer while at least two extreme pairs remain. In deficit/low convention both cut carries are zero. For F with exterior-front advance the removed output pair is still zero if r_new>=2; for F without advance no digits removed. For G the cut advances, removes its zero low output and exactly the newly included high digit. Consequently isolated inner digit mass modulo9 doubles every clock, even for nonperiodic growth. In the same window alternating charge modulo11 evolves by
```
A_next == (-1)^d * (1+(-1)^(ell-1))*A (mod 11),
```
where d is the cut advance (0 or1). It becomes zero after an even-length source clock and remains zero until communication. These statements concern the centered substring, not an assumed periodic folded charge.

There is also an exact positivity barrier: in the same zero-boundary convention, if X is the integer value of this substring with ell-digit padded reflection R_ell, then before trimming the output is X+R_ell(X). With fixed cut during F it is unchanged; with cut advance across zero boundaries it is divided by 10 (exact, since the removed low output is zero; the extra high output in G is discarded). Hence positive isolated defect cannot disappear, even if its mass is zero modulo9. Complementing a high stock proves the same statement for deficit. No claim about the leading digit of a complemented whole integer is needed.

In the original P29 low relay, C2 mass is 229 ==4 mod9 and the isolated center mass is 5 mod9; the total 234 is neutral. The center's isolated charge can never be neutral (5*2^t mod9), nor vanish, before communication. In the two new high selectors, isolated center deficit is 3 or7 modulo9, and the wall deficit supplies its compensating charge. Thus a complete neutral isolated terminal reset is impossible until the actual walls interact or the buffer disappears. This does not forbid new nine/high subruns coexisting with a charged cap.

## 4. Exact resource switch condition and remaining induction

A physical maximal nine run has constant forward carry L and backward carry R throughout: each is determined by the nearest non-nine on that side, or the actual head/center condition. Its output interior is uniformly 9*(2-L-R), with the entire run emitted in F and all but one pair in G. Hence matched00 creates fresh 18, opposed ports retain nine, matched11 creates zero. A nine run next to old 18 on its exterior side cannot make high until a real intervening wall forces low carry zero. Our selector achieves precisely this low-port flip, simultaneously satisfying true-center high carry zero and combined neutrality. The outer P29 nine and old 18 remain independent.

What is still missing: reach either selector entry (or another stock-growing inductive family) again after a real collision/variable-time exchange, with a spare physical high stock protected throughout. The two new selectors choose *initial caps*, not choices in one deterministic orbit. The mass/charge and two-front bounds give resource inequalities but neither produce nor certify a returning cap. Do not treat either finite family as a Lychrel proof.

## 5. Reproduction of scalar rank check

```python
from itertools import product
p=lambda a: 3 if a==1 else 2 if a<=3 else 1 if a<=7 else 0
for a,c,g,outer in product(range(1,19),range(2),range(2),(False,True)):
    k=(a+c)//10
    if g: b,d=a%10+k,int(outer)
    else: b,d=(1,1) if k else (2*a+c,0)
    assert 1<=b<=18
    assert 4*d+p(a)<=p(b)+(4*int(outer) if g else 1)
```
144 local arithmetic cases pass. Independent direct whole-integer reverse-add tests passed on 20,736 paired-front configurations, 2,592 virtual-center configurations, and 31,104 centered mass/alternating-charge cut identities (both 0 and 18, both parities, both carry directions). Those tests corroborate the all-width algebraic proof; they are not the proof's scope.


## 6. Four independent stocks: delayed second high birth

The one-selector construction can be strengthened without a contact scan. Insert an independent nine stock before a two-column gate [p,h], followed by another independent nine stock. Use (p,h,z)=(1,10,6), (1,11,5), or (2,10,5). Set p1=2p+2, h1=2h-20, p2=2p1+1, h2=2h1, z1=2z-9, z2=2z1. Define C2zero=C2.take(24)++[0]=comp(A2) exactly. For all u,v,x,w>=0 the genuine first two F transitions are:
```
A0 9^(u+5) B0 18^(v+5) C0 9^(x+5) [p,h] 9^(w+5) D0 ; z
A1 9^(u+13) B1 18^(v+5) C1 9^(x+9) [p1,h1] 9^(w+8) ; z1
A2 9^(u+13) B2 18^(v+5) C2zero 9^(x+9) [p2,h2] 18^(w+8) ; z2
```
At first F both inner nine stocks are opposed10: the low p forces high carry zero for X, and high h forces low carry one for Y. The gate emits p1,h1 with p1<=6,h1<=2. At second F X stays opposed10 and Y is matched00, giving the first high birth. The changed high port on the last 10 of C1 changes just its final output 1 to 0. The gate emits p2,h2 because its first coefficient sees incoming low carry one and high zero, its second sees both zero. The true center is included exactly as in section 1. Initial inner mass without stocks is 321+p+h+22+z=360; at the next two rows it is 236+p1+h1+z1=243 and 228+p2+h2+z2=243. Both independent resources retain charge-neutral combined interior.

The third F now has low carry zero for X because C2zero ends in zero. For the first two gates p2=9 and h2=0 or4, so its high carry is also zero: X becomes a second fresh 18 stock. For the third gate p2=13, the high carry is one and X remains nine on this clock; the next flat changes the gate to allow a delayed second high birth. Y and the old high stock stay protected. Exact repeated cuts [30,64,98,105] validate all four initial P29 flat transitions at arbitrary independent parameters. The maximal runs containing these cuts at the last three clocks are:
```
gate         t   outer9   old18   X          Y         center digit
(1,10,6)     2   u+13     v+5     9:x+10     18:w+8    6
             3   u+13     v+5     18:x+10    18:w+7    3
             4   u+13     v+5     18:x+8     18:w+6    7
(1,11,5)     2   u+13     v+5     9:x+10     18:w+8    2
             3   u+13     v+5     18:x+10    18:w+6    5
             4   u+13     v+5     18:x+9     18:w+6    1
(2,10,5)     2   u+13     v+5     9:x+9      18:w+8    2
             3   u+13     v+5     9:x+9      18:w+6    5
             4   u+13     v+5     18:x+9     18:w+6    1
```
The next actual clock is G in each case. The table counts maximal runs, not disjoint symbolic cuts that accidentally overlap. The two fresh high stocks remain separated by nonextreme gate coefficients. Source candidate [P29FourStockOddSelector.lean](P29FourStockOddSelector.lean), exact commit c9e23a7fdd44d229df19ca72a8819a488545a0c6, uses original CompleteStep/Valid for each of the four edges and exact center coefficients. 288 arithmetic assertions independently passed, including actual big-integer orbits for four different parameter quadruples, both physical exits, all four repeat cuts, all three gates and the next G guard. The Lean source is not yet compiled/replayed.

This supplies an all-parameter sequential birth of two fresh high stocks, with an independent retained nine stock at intermediate stages and the original outer nine throughout. It is a genuine spare-reservoir supplier, not an infinite exchange: no actual variable-time return from its output to any selector entry is established. The next obligation is a contact-induced wall/center reset that restores at least one nine supplier before the independent old and fresh high stocks are all exhausted.
