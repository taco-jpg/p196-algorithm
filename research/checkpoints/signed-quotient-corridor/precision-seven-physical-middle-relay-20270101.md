# Effective precision seven: surviving projected recurrence and 21-clock physical relay

2027-01-01. Independent follow-up to d0c384a524a19522b45249c5908c39fd1d463bca, normalized-middle-physical-return-20270101.md, and 51ca4c4d77f0e3862cbd62122da1f645e53ba583. Current repository README still says unresolved; no complete proof identified. This checkpoint is an exact finite parametric construction, not an all-time seed or Lean kernel result.

## New middle path

Use the prior three-lump notation and exact cap projection. Forget the normalized middle sign temporarily in the necessary graph (all absolute-value transitions are independent of sign). At M=7 a single growth-bearing middle SCC of 4035 sign-quotiented vertices survives, with 5453 internal edges. The exact first/last cap projection retains growth-bearing SCCs even at depth seven. The following 12-clock normalized middle cycle is extracted from a recurrent depth-seven path. The signs below start positive; they reverse on each lap.

|m|w|sign|g|F_m(w)|
|---:|---:|---:|---:|---:|
|3|132|+|0|-737|
|3|737|-|1|374|
|4|374|-|0|-5896|
|4|5896|+|0|1881|
|4|1881|+|1|-7238|
|5|7238|-|0|-19492|
|5|19492|+|0|-61017|
|5|61017|-|0|22033|
|5|22033|-|1|-54945|
|6|54945|+|1|-495605|
|7|495605|-|0|-5438455|
|7|5438455|+|0|-13200|

Consequently m,w return, v10(B) increases by two, and B is multiplied by -100 after 12 clocks. The positive-sign macro candidate therefore has 24 clocks and width gain eight. This differs from both previously excluded calendars. The normalized magnitude cycle is exact by direct substitution. A projected cycle is only a necessary condition, since cap signs and interior carry are not constrained there.

## Actual 21-clock relay

Define x=10^r, lambda=10^j, j>=0 and r>=20+2j. The finite positive integer

N(j,r) = 37334463347 lambda^2 x^2 + 1320000 lambda x - 792567528

has the following exact original decimal reverse-and-add states. Each row is (p,A,B,C) for j=0; for arbitrary j replace it with (p+2j,lambda^2 A,lambda B,C). These rows realize the full first middle lap and nine clocks of the second.

```
0  11 37334463347 1320000 -792567528
1  11 64757933647 -7370000 73543875845
2  12 119615768184 -3740000 38177851591
3  12 314774540014 58960000 -579954631498
4  12 520638080039 18810000 -169909154085
5  13 1040186170078 -72380000 760171681940
6  13 1532047880748 194920000 -1539111507659
7  13 2964996761397 -610170000 6931775894692
8  13 5929982532793 -220330000 3863452889384
9  14 10769865076476 549450000 -3164194211321
10 15 108458615930346 -4956050000 64302862685380
11 15 192044884133806 54384550000 -392657620459819
12 15 373090857377513 -132000000 215673867980472
13 15 647180625754025 737000000 -568552373929155
14 16 1195251252498160 374000000 -48094847847409
15 16 3147763767589760 -5896000000 570847673678502
16 16 5206527535070510 -1881000000 150705347355915
17 17 10402064970141020 7238000000 -798589295388060
18 17 15313705671551320 -19492000000 1215518650632341
19 17 29637311353102530 61017000000 -7468963698636308
20 17 59273621716116060 22033000000 -3948828387262616
21 18 107647343333231130 -54945000000 2112333325374679
```

Proof: write d=10^p, e=[C<0], f=[B<0 or (B=0 and C<0)]. Every row satisfies d/10<=A-f<d, |C|<d, -d<B-e<d, opposite signs and B!=0. The prior literal three-block reversal formula is (U,V,W)=(R_p(C mod d)+e,R_p((B-e) mod d)+f-de,R_p(A-f)-df). Substitute to obtain each next triple and the width test A+U-f' >= d. The balanced scaling identity proved in normalized-middle-physical-return-20270101.md scales U by lambda^2, V by lambda, and leaves W fixed. All row widths are at most 18+2j, so r>=20+2j ensures genuine separation and sufficient room for signed coefficients. In each row the triple is different from its reverse triple: direct substitution checks this; since the absolute differences of the coefficients are below x, polynomial equality would force the constant difference zero modulo x, then the middle difference zero modulo x, then the leading difference zero. Thus all 22 states are nonpalindromic. Also B and A+C are divisible by 11 in every row, and scaling preserves these congruences. Independent literal integer checks for j=0..50 and two gap widths each passed 2142 transitions, 2244 state width, safety and divisibility checks. The symbolic scaling argument establishes the uniform finite result, not the finite checks.

The physical exterior is not returning at clock 12. No complete 24-clock sign-preserving lap was found. Do not iterate this relay as a renewal.

## Necessary projected graph evidence

The unsigned middle graph (including isolated IDs) has 1010104 vertices and 1081627 edges. IDs are off[m]+w/11, with off[1]=0 and off[m+1]=off[m]+floor((10^m-1)/11)+1. Retain only internal edges of strongly connected components containing a growth edge. Use the exact cap projection of 51ca4c4d77f0e3862cbd62122da1f645e53ba583. Require b,b'>0 (true leading digits). Each deeper edge must project to a retained shallower edge; the growth bit is unchanged. Drop sign only for the necessary graph; enforce it exactly in the physical search. Executed SciPy sparse SCC for the middle and NetworkX SCC for projections, with results:

depth | incident vertices | edges | growth SCC sizes
1 | 263056 | 403353 | 13,13,7,8,1286
2 | 110979 | 161890 | 26,1530,19
3 | 128523 | 185535 | 164,171,84,12,31
4 | 39163 | 57825 | 426,263,42,27,111
5 | 76053 | 114870 | 792,20,70,60,61,78,210
6 | 111309 | 170455 | 8,8,8,8,1976,44,51,9,146,216,682
7 | 272582 | 415570 | 14,14,15,15,5256,28,32,30,322,18,1506

Retained final graph: 7250 vertices,9802 edges. 167 depth-seven projected roots for m=3,w=132. The 12-phase middle sequence above appears in a projected 216-edge cycle, so its projected recurrence is not an inference from a single transient edge.

Search these 167 roots: p=7 exact 334 signed candidates, 36 divisible and admitted, max prefix 12; p=9 exact 3340000 candidates, 303642 admitted, max prefix 16; p=11 fixed-seed sampled 20000000 candidates, 1819070 admitted, max prefix 21 (51 sampled roots reach 21). Exact physical sign/growth tests, no 24-clock full lap. Root above was obtained here. Counts are finite search evidence, not an exclusion of larger p. The focused C++ loop guards integer overflow and caps at 24 clocks.

## Reproduction of physical trace and symbolic finite obligations

```python
def rv(a,p):return int(str(a).zfill(p)[::-1])
rows=[]
a,b,c,p=37334463347,1320000,-792567528,11
for t in range(22):
    d=10**p;e=int(c<0);f=int(b<0 or (b==0 and c<0))
    u,v,w=rv(c%d,p)+e,rv((b-e)%d,p)+f-d*e,rv(a-f,p)-d*f
    assert d//10<=a-f<d and abs(c)<d and -d<b-e<d
    assert (a,b,c)!=(u,v,w) and (a+c)%11==b%11==0
    assert b!=0 and ((b>0)==(c<0))
    rows.append((p,a,b,c))
    a,b,c=a+u,b+v,c+w
    p+=int(a-int(b<0 or (b==0 and c<0))>=d)
for j in range(51):
    for r in (20+2*j,27+2*j):
        x=10**r;lam=10**j;n=rows[0][1]*lam**2*x*x+rows[0][2]*lam*x+rows[0][3]
        for p,a,b,c in rows:
            assert n==a*lam**2*x*x+b*lam*x+c
            assert len(str(n))==2*r+p+2*j and n%11==0 and str(n)!=str(n)[::-1]
            n+=int(str(n)[::-1])
print("2142 transitions, 2244 states")
```

## Lean 4.19 draft of finite arithmetic core (not compiled)

```lean
import Lean
namespace PrecisionSevenRelay
def rev : Nat → Nat → Nat
  | 0, _ => 0
  | p+1, n => (n % 10) * 10^p + rev p (n / 10)
def mid (m w : Nat) : Int :=
  (w : Int) - 1 + (rev m (w-1) : Int) - ((10 : Int)^m - 1)
def rows : List (Nat × Nat × Int) :=
 [(3,132,-737),(3,737,374),(4,374,-5896),(4,5896,1881),
  (4,1881,-7238),(5,7238,-19492),(5,19492,-61017),
  (5,61017,22033),(5,22033,-54945),(6,54945,-495605),
  (7,495605,-5438455),(7,5438455,-13200)]
theorem middleValues : rows.all (fun (m,w,F) => mid m w == F) = true := by decide
structure Cap where
  p : Nat
  a : Int
  b : Int
  c : Int
def bit (v : Bool) : Int := if v then 1 else 0
def rInt (p : Nat) (v : Int) : Int := rev p v.toNat
def reverseTriple (s : Cap) : Int × Int × Int :=
  let d := (10 : Int)^s.p
  let e := bit (s.c < 0)
  let f := bit (s.b < 0 || (s.b == 0 && s.c < 0))
  (rInt s.p (s.c % d) + e,
   rInt s.p ((s.b-e) % d) + f - d*e,
   rInt s.p (s.a-f) - d*f)
def step (s : Cap) : Cap :=
  let (u,v,w) := reverseTriple s
  let a := s.a+u
  let b := s.b+v
  let c := s.c+w
  let f := bit (b < 0 || (b == 0 && c < 0))
  ⟨s.p + (if a-f >= (10 : Int)^s.p then 1 else 0),a,b,c⟩
def start : Cap := ⟨11,37334463347,1320000,-792567528⟩
def orbit : Nat → Cap
  | 0 => start
  | t+1 => step (orbit t)
def good (s : Cap) : Bool :=
  let d := (10 : Int)^s.p
  let e := bit (s.c < 0)
  let f := bit (s.b < 0 || (s.b == 0 && s.c < 0))
  let (u,v,w) := reverseTriple s
  decide (d/10 <= s.a-f ∧ s.a-f < d ∧ -d < s.c ∧ s.c < d ∧
    -d < s.b-e ∧ s.b-e < d ∧ s.b ≠ 0 ∧
    ((s.b > 0) ↔ (s.c < 0)) ∧
    (s.a+s.c)%11=0 ∧ s.b%11=0 ∧
    (s.a≠u ∨ s.b≠v ∨ s.c≠w))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finiteGood : (List.range 22).all (fun t => good (orbit t)) = true := by decide
theorem lastCap : (orbit 21).b = -54945000000 := by decide
end PrecisionSevenRelay
```

The draft checks finite cap arithmetic only; it does not formalize the full scaling argument or SCC search. Lean binary absent locally. Serotine join returned AGENT_LIMIT. No paid credits, Work or Codex used. No conjecture verdict.
