# Odd-tail GF rigidity and a three-pair head obstruction

Status: mathematical obstruction, not a decimal Lychrel witness. No Lean kernel check claimed. This note uses actual decimal column carries; the finite arithmetic table below is independent of a simulated orbit or a guessed center. The hypothesis is strict chronological G,F (growth, then no growth), with an odd folded pair at index 2 at both phases. Arbitrary variable calendars or longer exceptional collars are not ruled out.

## 1. Original carry conventions

For width L, write digits from the low end, and let q_i=a_i+a_{L-1-i} for ordinary folded pairs. Let c_j in {0,1} be the carry entering column j, with c_0=0 and c_L the actual growth bit. Put l_i=c_i, h_i=c_{L-i}. The low and high output digits of pair i are

u_i=q_i+l_i-10 l_{i+1},  v_i=q_i+h_{i+1}-10 h_i.

Thus F (no growth) gives q'_i=u_i+v_i. G (growth) gives q'_0=1+u_0 and q'_i=u_i+v_{i-1} at every retained ordinary pair i>=1. The formulas at indices 0,1,2 are exact for L>=6, regardless of even/odd width or the true center. They use physical incoming/outgoing carries, not a free fictitious terminal. In particular q_i odd implies a nonpalindrome.

## 2. Exact head obstruction with arbitrary second pair

**Theorem.** No infinite genuine strict GF orbit (after reaching width >=6) has q_2 odd at every G-source and every F-source. In particular the odd-tail proposal cannot work with only the first two folded positions exceptional, even when q_1 is unrestricted.

Proof. Let p=q_0 at the G-source. Since the leading digit is nonzero, p>=1. Growth requires p>=9. If p=9, G makes the new head sum 10, precluding F. Otherwise p>=10 and G makes the new head sum p-9. At the following F, if this is at most 8, the head sum becomes 2(p-9)+h'_1; if it is 9, F forces h'_1=0 and the head sum is 18. Here primes on carries refer to the F-source. Consequently p never increases; p<=16 strictly decreases, and dropping from 17 to 16 is fatal to an infinite strict GF calendar. An infinite orbit must have head 17 at all macro sources, or head 18 at all macro sources.

Head 18 gives F-source head 9, so h'_1=0. Write a=q_1. The next pair after G has sum a+9 for a<=8, 8+h_1 for a=9, and a for a>=10. Only a=0 or a=9 can give h'_1=0. F then gives next a in {16,17,18}, which makes another strict GF with head18 impossible. Hence the only possible infinite head is 17, with F-source head8 and h'_1=1.

Now write a=q_1 and b=q_2 at G-source. Since b was produced by an odd-preserving F from an odd sum, b belongs to B={3,7,9,11,15}: opposite incoming carries and the outgoing carry rule give these five possible values. We may discard the initial macro to ensure the previous F exists. Head17 gives l_1=1, h_0=1. Its G-update at q_1 is

u = a+8 if a<=8; 7+h_1 if a=9; a-1 if a>=10.

Because h'_1=1, u>=9. If u=9, F produces a'=9, which gives u<=8 at the next macro, impossible. Thus u>=10 and a belongs to A={2,...,8,11,...,18}. At the F-source the low carry entering the second pair is 0 and the low carry entering the third pair is 1.

Put s=[a>=10], h=(a+s) mod 2. Since a is never 9, l_2=h_1=s. Oddness of the G-output q'_2 forces h_2=h. If b!=9, this also requires h=[b>9]. The low carry leaving b is j=[b+s>=10]. Consequently the G-output third pair is exactly

v = a+b+h-9s-10j.

It must be odd in 1..17. F on this third pair must again produce an odd sum; since its incoming low carry is 1, the incoming high carry must be 0. Thus its outgoing high carry is k=[v>9] (including v=9 giving k=0), and the outgoing low carry is [v+1>=10]. Both next G-source pairs are now uniquely determined:

a' = 2u-20+k,
b' = 2v+1-10([v+1>=10]+k).

In particular there is no free deeper carry left in these formulas. A necessary graph on A x B (75 states) keeps the transition only if the parity and carry tests above pass and (a',b') is in A x B. Its entire adjacency table is below; dashes mean no edge.

| a / b | 3 | 7 | 9 | 11 | 15 |
|---|---|---|---|---|---|
| 2 | — | — | — | — | — |
| 3 | — | — | (3,7) | (2,11) | (2,9) |
| 4 | (4,15) | (5,3) | (5,7) | — | — |
| 5 | — | — | (7,11) | (6,15) | (7,3) |
| 6 | (8,9) | — | — | — | — |
| 7 | — | — | (11,15) | — | (11,7) |
| 8 | (13,3) | (13,11) | (13,15) | — | — |
| 11 | — | — | — | — | — |
| 12 | — | — | (2,7) | (2,11) | (2,9) |
| 13 | (4,15) | (5,3) | (4,7) | — | — |
| 14 | — | — | (6,11) | (6,15) | (7,3) |
| 15 | (8,9) | — | (8,11) | — | — |
| 16 | — | — | — | — | (11,7) |
| 17 | (13,3) | (13,11) | (12,15) | — | — |
| 18 | — | — | (14,9) | (15,3) | (15,11) |

An explicit decreasing rank: rank 3 at (18,11); rank 2 at (6,3),(8,3),(13,9),(15,3),(17,3),(17,9),(18,9); rank 1 at all other nonempty table cells; rank 0 at every empty cell. Every retained edge decreases rank strictly. There are 33 edges, maximal path length 3. Therefore the graph cannot contain an infinite actual orbit. QED.

This is a necessary condition even if the true center could choose any carry consistent with the original arithmetic. It makes no assumption about the center, head cap beyond indices 0,1, or the rest of the digits. For a strict GF construction, at least q_2 must sometimes be even at one of the two phases; this does not require q_2 to be permanently even.

Reproducible exhaustive arithmetic verification (Python 3; no decimal orbit simulation):

```python
A = list(range(2,9)) + list(range(11,19))
B = [3,7,9,11,15]
S = {(a,b) for a in A for b in B}
def step(a,b):
    s = int(a >= 10)
    h = (a+s) % 2
    if b != 9 and h != int(b > 9):
        return None
    j = int(b+s >= 10)
    u = a+8 if a < 9 else a-1
    v = a+b+h-9*s-10*j
    if v not in range(1,18,2):
        return None
    k = int(v > 9)
    t = (2*u-20+k, 2*v+1-10*(int(v+1>=10)+k))
    return t if t in S else None
D = {p:step(*p) for p in S}
R2 = {(6,3),(8,3),(13,9),(15,3),(17,3),(17,9),(18,9)}
def rank(p):
    return 3 if p == (18,11) else 2 if p in R2 else int(D[p] is not None)
assert len(S)==75
assert sum(t is not None for t in D.values())==33
assert all(t is None or rank(t)<rank(p) for p,t in D.items())
assert D[18,11]==(15,3) and D[15,3]==(8,9)
assert D[8,9]==(13,15) and D[13,15] is None
```

## 3. Exact local odd-tail rules, not just mod 5

In an ordinary interior with odd q=9+2x, x in [-4,4], the carry through q=9 propagates its incoming bit; at x!=0 both outgoing physical carries equal s(x)=[x>0]. For F to preserve oddness, l_i+h_{i+1}=1, giving

f(x)=2x-5 sign(x) for x!=0, f(0)=0.

For G to preserve oddness, l_i+h_i=1 at each retained cut between old pair i-1 and i. Direct substitution of the carries yields

y_i=t(x_{i-1})+t(x_i), t(x)=x-5 sign(x) (x!=0), t(0)=0.

The G-source nonzero signs must alternate in order: at a cut entering a nonzero, the low carry is the preceding nonzero sign-bit, carried through intervening q=9, and the high carry is the current sign-bit. This also applies across a finite zero gap with both ends in the ordinary bulk.

After F, every nonzero x is in {+1,-1,+3,-3}; these are the unique odd representatives of the four nonzero residues mod 5. For GF after a previous F, y is even, so y in {0,+2,-2,+4,-4}. F sends |y|=2 to |x'|=1 with reversed sign and |y|=4 to |x'|=3 with unchanged sign.

For three successive nonzero y's, at the middle one the F parity condition requires that the signs of the first and third be opposite. If the resulting x'=f(y) is also G-compatible, its first and third signs agree. Therefore the magnitudes of the first and third x' are different. The ordered nonzero magnitude word alternates in the sense m_{j+2}=4-m_j, hence consists of rotations of 1,1,3,3. This argument is local; the indicated nonzero positions and cuts must stay ordinary interior, not cross an exceptional collar.

## 4. Bulk rigidity: the only persistent dense odd GF body is period five

Consider a region guarded by sufficiently many ordinary nonzero coefficients on both sides, at successive GF macros, so all the preceding relations apply there. Write D for a boundary between successive nonzero x's of different magnitudes, E1 for equal magnitudes 1, E3 for equal magnitudes 3. The magnitude-word relation gives the cyclic boundary pattern E1,D,E3,D.

At D, the two x's must be adjacent: otherwise their gap produces two consecutive nonzeros f(t(x_left)), f(t(x_right)) at its endpoints, with the same sign, violating the next G compatibility. An adjacent D produces exactly one output nonzero of magnitude 1. At E1 or E3, an adjacent pair cancels; a gap instead produces two consecutive nonzeros of magnitude 3 or 1 respectively. These claims follow from alternating source signs, t(±1)=∓4, t(±3)=∓2, and the explicit f table.

E3 cannot have a gap when its flanking D boundaries are ordinary: its two output 1's plus the flanking D outputs give four successive 1's, violating the output magnitude word. E1 must have a gap when its two flanking D and the next D across an E3 are ordinary: omitting that gap gives at least three successive output 1's. Finally the E1 gap must be exactly one zero when its two output 3's and their flanking D outputs are guarded into the following macro: the two output 3's occupy positions left+1 and right, and form an E3 boundary in the next word, which must be adjacent. This proves the forced pattern within any region satisfying these explicit guards, not a statement about exceptional endpoints with too few nonzeros.

The resulting body is a rotation/sign reversal of
x=(1,-3,3,-1,0) repeated, equivalently q=(11,3,15,7,9) repeated.
Its GF image is (-3,1,0,-1,3), the negative of the two-place left rotation. In two macros it moves right one pair. This matches the mean advance of the true folded center under two growths, but is not a physical center match or an existence certificate. The argument rules out a freely varying dense nonregular interior in this strict odd GF lane; it does not control arbitrarily long zero gaps adjacent to exceptional caps or variable-clock calendars.

## 5. Independent homogeneous polynomial obstruction (Frobenius)

Suppose a nonzero finite-support polynomial P_0(z) over F5 describes a zero-extended ordinary odd tail, and every macro is homogeneous GF with no head/center injection or truncation. Then P_t=2^t(1+z)^t P_0 by the exact local maps above. Assume every required carry and oddness condition holds and that this is an infinite such trajectory.

Factor P_0=(1+z)^r Q with Q(-1)!=0; let d=deg Q. For N=5^k>r+d+4 take t=N-1-r, positive. In F5[z],

(1+z)^{N-1} = sum_{j=0}^{N-1} (-z)^j.

Therefore the coefficient of z^i in P_t, for d<=i<=N-1, is 2^t (-1)^i Q(-1), nonzero. These residues alternate with constant absolute magnitude after the unique odd lift forced by F. A run of three successive nonzero x's of equal magnitude contradicts the local magnitude-word relation in section 3. Thus no nonzero homogeneous finite-support polynomial tail satisfies all the odd GF constraints forever.

This rules out the naive binomial-polynomial construction even before boundary/center matching. It does not apply to P_{t+1}=2(1+z)P_t+E_t(z) with cap forcing or moving truncation, which can destroy the homogeneous factorization. A genuine strict GF candidate requires a wider exceptional head and the p5 bulk constraints above; variable clocks with wider collars remain open.

No positive seed, all-time palindrome avoidance, or original Lean existence theorem is established here.
