# Strict-GF ternary tape rigidity and transparent-boundary inverse

Status: exact paper derivations plus independently executed finite Python checks; no Lean kernel replay, no complete decimal witness. Original reverse-and-add only. Do not treat a formal tape or an isolated head as a real orbit.

## 1. Exact interior update, not just congruence

Use the full symmetric pair-sum word q_i=d_i+d_(N-1-i) indexed from the least significant end. Incoming carries c_0=0, c_(i+1)=floor((q_i+c_i)/10). G means an actual one-digit growth; F means an actual no-growth step. At G start use the alphabet q=10,4,16, represented respectively by u=0,1,2. For q != 9 let H(q)=[q>=10], s(q)=q-9H(q). On a structured interior, s(q)=1+3u. Actual G gives intermediate pair sum B_i=s(q_(i-1))+s(q_i)=2+3(u_(i-1)+u_i). Thus B in {2,5,8,11,14}, never 9. On three consecutive interior B cells the F output is
    qnew_i=2B_i-20h_i+h_(i-1)+h_(i+1), h_i=[B_i>=10].
If qnew is again in {4,10,16}, reduction modulo 3 gives h_(i-1)+h_i+h_(i+1)=0 mod 3. Since these are bits they must all be equal. Consequently any connected structured interior with these hypotheses has a uniform category h. In that case qnew_i=2B_i-18h, exactly, and u_new_i=(1-u_(i-1)-u_i) mod 3. This is a necessary physical carry condition and an exact update under the stated ports. It is not licensed across a defective edge.

## 2. Finite rigidity: six rows, ten sites

On a finite ternary word define T(w)_i=(1-w_i-w_(i+1)) mod 3 (a translation of the preceding indexing). Call a row uniform if its adjacent integer sums are all <=2 or all >=3; empty/singleton rows are vacuous. Let R(w) require uniformity on w,Tw,...,T^5w.

Exact exhaustive enumeration of all 3^10=59049 words: the only R words of length 10 are the restrictions of these periodic necklaces, including every rotation:
    0, 1, 2, 01, 02, 12, 001, 002, 011, 122.
There are 21 oriented patterns. Counts for widths 1..10:
    3,9,19,31,40,42,33,25,22,21.
Distinct oriented patterns have a common period dividing 6 and disagree in some position in every length-6 interval. Therefore overlapping length-10 windows (overlap 9) identify the same infinite periodic tape. Any width >=10 satisfying R is the restriction of just one of these tapes. In a physical triangular patch, this applies only when the six rows really have the stated structured carries; no uncontrolled end or centre is included.

This eliminates arbitrary information-bearing ternary tapes in a closed strict-GF region, at a fixed finite depth. No spatial-width limit is assumed. The alternating period-2 cases go to constants in one step; all the others are period <=3 and form recurrent orbits.

Independent analytic infinite-tape proof: L means all adjacent sums <=2, H means all >=3. Two successive L rows exclude a 2 in the first: it must have two 0 neighbours, which creates adjacent 2s in the next. Five successive L rows then imply that rows 0..2 have no 11 and rows 0..1 have no 000. A 101 in row 0 gives 000 in row 1 (use the preceding 0), so all gaps between 1s have length 3. Thus the row is a rotation of 100. For an H row, write u=2-b where b is binary with no 11. Then v=Tu=b_i+b_(i+1) is L. If b is zero the tape is constant. Otherwise v contains 11. If T v is H then v cannot contain a 01 or 10 transition; it is all 1, and b alternates. If Tv is L, it contains 2, so T^3 u must be H. The row Tv cannot contain a 1 (a 1 in an L->H row forces both neighbours to be 1, hence the whole row is 1). Therefore v has no 00, implying b has no 000. A gap 2 in b creates three successive 1s in v, hence forbidden adjacent 2s in Tv. Every gap in b has length 3. This gives the H necklace 122. Pull back using the exact inverse table below.

## 3. Width-decreasing body inverse, including true centre

For the physical convention v_i=1-u_(i-1)-u_i mod 3, reconstruct u_i=1-v_i-u_(i-1) mod 3 from one symbol. For a bi-infinite periodic target of period <=3 each initial symbol determines a preimage of period dividing 6. Filtering by exact integer uniformity gives these predecessor necklaces (rotations aligned by the recurrence):
    target constant 0: constant 2 or alternating 01
    target constant 1: constant 0 or alternating 12
    target constant 2: constant 1 or alternating 02
    target 001: rotation of 001
    target 002: rotation of 011
    target 011: rotation of 122
    target 122: rotation of 002
    target alternating 01,02,12: none.
For recurrent period-3 tapes the predecessor is unique among admissible tapes and is period 3. For a recurrent constant target the constant predecessor is unique among recurrent tapes.

For a G-start full body of length N, a G,F macro makes width N+1; its interior equation is v_i=1-u_(i-1)-u_i mod 3. Given a reflected periodic target v, choose the unique recurrent periodic predecessor and restrict to the N sites. Reflection about the predecessor's true centre follows from uniqueness: reflecting u about (N-1)/2 gives the same reflected v about N/2. The q values 4,10,16 are even, so an odd-length G-start centre is physically realizable. If the G half-step creates an odd centre, its adjacent two source values coincide by reflection, hence B=2s(q) is even. Uniform F preserves this. This is an exact shrinking body operation, with true centre conditional on the stated periodic region and actual carries; it does NOT automatically reconstruct an exterior.

## 4. Transparent-boundary necessity (exact alias peeling)

Fix a left cut m. Suppose q_m onward agrees with a recurrent periodic tape, and at least three body cells in the G half-step and next G-start are available at the cut (in particular B_(m+1), B_(m+2) are genuine uniform category h). Let B be the ideal G half-step at m and D the actual one. Matching the F output at m+1 forces the incoming carry from D to be h, since that incoming bit is the sole possible difference from the ideal formula at m+1. Let e be the incoming F carry at m and f=floor((D+h)/10) the reflected outgoing F carry. Matching at m requires
    2D+e+h-10(h+f)=2B-18h,
    floor((D+e)/10)=h.
Parity gives e=h; hence f=h and D=B. Both first-body G sum and its left F port are forced, not merely congruent.

Write b=q_m in {4,10,16}, a=q_(m-1), and a* for the ideal periodic ghost. In actual G,
    D=(b+floor((a+k)/10)) mod 10 + (a+H(b)) mod 10,
where k is the incoming G carry at a. If a!=9, D=s(b)+s(a). If a=9, D=s(b)+k+9-10H(b), whose added term is in {-1,0,9,10}, never s(a*) in {1,4,7}. Therefore a!=9 and s(a)=s(a*). The ONLY choices are
    ghost 10: actual 10 or 1
    ghost 4: actual 4 or 13
    ghost 16: actual 16 or 7.
This is an exact signed-9 alias relation, and it holds at every transparent macro.

One more outward cell: at the G half-step at m-1, call its actual sum E and incoming F bit e'. The reflected incoming bit and forward outgoing bit are h, by transparency. If the next G-start value at m-1 equals its even ghost, parity forces e'=h and E=ideal. If it equals the odd alias, e'=1-h. The entire allowed half-step table is
    ideal B*=2,5,8 (h=0): odd alias requires E=6,0,3 respectively;
    ideal B*=11,14 (h=1): odd alias requires E=16,10 respectively.
For the all-low 100 tape B* is 2 or 5. If B*=5 and the current ghost is 4, E=0 is impossible: even the exceptional preceding q=9 can lower s(current)=4 by at most 1. If B*=5 and current ghost is 10, E=0 requires actual current 10, actual previous 9, and its incoming G bit 0. Thus the odd alias cannot be an arbitrary phase variable. This supplies a lateral backward constraint, independent of a fixed-width cap enumeration. It does not yet show all aliases vanish or reach an actual exterior.

## 5. Real head safety and bounded roots

For a genuine strict G,F orbit, outer pair sum x at G start is >=10: x=9 with growth would create next outer pair sum 10, contradicting F. G produces outer pair x-9; F produces next outer pair x'=2(x-9)+e, e a bit from the reflected interior. Let d=18-x. Then d'=2d-e. An indefinitely bounded d in [0,8] must have d in {0,1}; d=0 forces e=0, d=1 forces e=1. Thus the mature head is 18 or 17 and is constant. This is also a finite-depth bound: if after three macros the next strict G,F is possible, d_start<=1+7/8, so x_start is already 17 or 18.

In particular x=17 supplies safety from the true end digits alone. Before G the outer digits must be 8,9 in some order; after G the end digits are 1,7; after F returning x'=17 they are 8,9 (in some order). All are nonpalindromic. A fixed actual x=17 strict-GF family would therefore not need any body-high requirement at the F phases. x=18 needs an independent F safety witness. This uses actual carry equations and does not establish the infinite strict clock itself.

Any symmetric finite q in [0,18] with even odd-centre and outer sum 17 has a positive canonical decimal realization: choose outer digits 8,9, split each inner q into min(q,9) and q-min(q,9), and halve the centre. Ordinary reverse-add successor depends only on q, so a physical pair-sum path starting there is a genuine orbit. If for every k a physical strict-GF path of k macros with outer 17 can be reconstructed from one of finitely many bounded-width roots, infinite pigeonhole yields one actual root with every finite safe depth, hence an actual Lychrel seed. The missing part is precisely arbitrary-depth exterior reconstruction or a forward closed emitter; the body inverse by itself cannot establish this.

## 6. Reproduction (executed Python 3 exact checks)

```python
from itertools import product
P=[(0,),(1,),(2,),(0,1),(0,2),(1,2),
   (0,0,1),(0,0,2),(0,1,1),(1,2,2)]
def good(w,d=6):
    for _ in range(d):
        s=[a+b for a,b in zip(w,w[1:])]
        if any(x<=2 for x in s) and any(x>=3 for x in s):
            return False
        w=tuple((1-x)%3 for x in s)
    return True
for n in range(1,11):
    valid={w for w in product(range(3),repeat=n) if good(w)}
    print(n,len(valid))
    if n==10:
        expected={tuple(p[(i+r)%len(p)] for i in range(n))
                  for p in P for r in range(len(p))}
        assert valid==expected
for v in P:
    print('target',v)
    for a0 in range(3):
        a=[a0]
        for i in range(6):
            a.append((1-v[i%len(v)]-a[-1])%3)
        assert a[-1]==a0
        b=tuple(a[:-1])
        s=[b[i]+b[(i+1)%6] for i in range(6)]
        if max(s)<=2 or min(s)>=3:
            print('  predecessor',b)
cnt=0
for D,B,e,h in product(range(19),(2,5,8,11,14),range(2),range(2)):
    if (B>=10)!=bool(h) or (D+e)//10!=h: continue
    f=(D+h)//10
    if 2*D+e+h-10*(h+f)==2*B-18*h:
        assert (D,e)==(B,h)
        cnt+=1
assert cnt==5
cnt=0
s=lambda q:q-9*int(q>=10)
for a,b,g,k in product(range(19),(4,10,16),(4,10,16),range(2)):
    c=(a+k)//10
    h=int(b>=10)
    D=(b+c)%10+(a+h)%10
    if D==s(b)+s(g):
        assert a!=9 and s(a)==s(g)
        cnt+=1
assert cnt==36
```

The direct length-10 check and an independent incremental triangular-prefix enumeration agree. The carry checks validate finite local algebra; neither is a kernel proof.

## 7. Lean 4.19 candidate for the finite tape table (uncompiled)

This is intentionally not registered as an accepted theorem. The host had no lean/lake executable. The finite computation can use ordinary kernel decide; the mathematical overlap and original-orbit bridges still require formal proofs.

```lean
import Std

namespace StrictGFTernary

def sums (w : List Nat) : List Nat := List.zipWith (· + ·) w w.tail
def uniform (w : List Nat) : Bool :=
  (sums w).all (fun x => x <= 2) || (sums w).all (fun x => 3 <= x)
def update (w : List Nat) : List Nat :=
  (sums w).map (fun x => (4 - x) % 3)
def good : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, w => uniform w && good n (update w)
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => ((words n).flatMap (fun w => [0,1,2].map (fun a => w ++ [a]))).filter (good 6)
def patterns : List (List Nat) :=
  [[0],[1],[2],[0,1],[1,0],[0,2],[2,0],[1,2],[2,1],
   [0,0,1],[0,1,0],[1,0,0],[0,0,2],[0,2,0],[2,0,0],
   [0,1,1],[1,0,1],[1,1,0],[1,2,2],[2,1,2],[2,2,1]]
def repeat10 (p : List Nat) : List Nat :=
  (List.range 10).map (fun i => (p[i % p.length]?).getD 0)
def expected : List (List Nat) := patterns.map repeat10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count : (words 10).length = 21 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_forward : (words 10).all (fun w => expected.contains w) = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_backward : expected.all (fun w => (words 10).contains w) = true := by decide
#print axioms count
#print axioms table_forward
#print axioms table_backward
end StrictGFTernary
```

Prefix pruning is complete because every adjacent-sum row of a prefix is a prefix of the corresponding row of the extended word; uniformity is inherited by prefixes. Formalize this lemma separately if using the pruned generator as a universal theorem.

Next distinct analytic target: propagate the signed-9 alias constraints laterally through successive boundary columns, keeping their exact incoming-bit histories, until a width-decreasing physical root or a recurrent exterior of outer sum 17 is constructed. Do not treat the finite body classification as an exclusion of moving defects, other alphabets, or variable calendars.
