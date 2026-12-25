# Correlated growth predecessor structure — complete source checkpoint

Status: complete Lean source, exact remote readback; independent source/API review PASS. Native acceptance remains pending. No native compiler, replay, audit execution, ref mutation, artifact download, graph census, inverse search, or orbit search was performed for this source.

## Exact source and scope

- Repository: taco-jpg/p196-algorithm.
- Module: P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure.
- Source Git blob: 4cba851af47ea82567d074609074f0504035416d.
- UTF-8 bytes: 24868. Split lines: 594.
- Sole direct import: P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction.
- Accepted imported source: 1a5c1941a5313f44ba449c4189edd970e1e39b74.
- Root-reported original accepted run: 51745177223 / job 159965049725, candidate 1fda7d8f68c9a3b1c2dad1ddb1e254cfe9887e6f. Existing peer review: 58a7b203ef44ac13881a8bec5d6d8315bcee383a; existing root review: 33e9c9e7fd4f2986bd9bf13a420fa5d8d4b8b651.
- Exactly two ordered audited declarations:
  1. odd_growth_correlated_suffix_predecessor_structure
  2. physical_growth_correlated_suffix_predecessor_structure

The new result is a necessary classification of the actual inner predecessor word and its actual carry cuts. It does not establish a converse, full-word realizability of every displayed branch, numeric orbit occurrence, or actual-196 applicability. The separate Pullback module is not imported; its failed native attempt is not promoted to acceptance.

## Complete public types

```lean
theorem odd_growth_correlated_suffix_predecessor_structure
    (p : Nat → Nat) (k t c : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (ht : t ≤ 1) (hcbit : c ≤ 1)
    (hfirst : nextColumns p (2*k+1) (k-4) = 7+9*t)
    (hfive : nextColumns p (2*k+1) (k-3) = 5)
    (hnine : nextColumns p (2*k+1) (k-2) = 9)
    (hthirteen : nextColumns p (2*k+1) (k-1) = 13)
    (hcentre : nextColumns p (2*k+1) k = 2+9*c) :
    t+c = 1 ∧ GrowthPredecessorSupport p k t c

theorem physical_growth_correlated_suffix_predecessor_structure
    (p q : Nat → Nat) (k : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (hnext : ∀ i, i < 2*k+2 → nextColumns p (2*k+1) i = q i)
    (hfirst : q (k-4) = 7+9*carry q (k-3))
    (hfive : q (k-3) = 5)
    (hnine : q (k-2) = 9)
    (hthirteen : q (k-1) = 13)
    (hcentre : q k = 2+9*carry q (k+1)) :
    carry q (k-3)+carry q (k+1) = 1 ∧
      GrowthPredecessorSupport p k (carry q (k-3)) (carry q (k+1))
```

## One physical source and its window

Put s=k-4, so the precursor width is L=2*s+9=2*k+1 and its growth successor has width 2*k+2. Write
A=p(s), B=p(s+1), C=p(s+2), D=p(s+3), Z=p(s+4).
Use the literal cuts
a=cp(s), b=cp(s+1), d=cp(s+2), e=cp(s+3), f=cp(s+4),
g=cp(s+5), h=cp(s+6), i=cp(s+7), l=cp(s+8), m=cp(s+9),
and z=extended p L(s+9).

All these carry symbols come from the SAME p. Admissibility supplies coefficient bounds at all five positions, binary bounds at all ten cuts, source symmetry, and Z even. The top extended term remains literal, including s=0 where it is the actual terminal carry1.

The actual forward quotients are
b=(A+a)/10, d=(B+b)/10, e=(C+d)/10,
f=(D+e)/10, g=(Z+f)/10.
Source symmetry and folded_carry_transition give
m=(A+l)/10, l=(B+i)/10, i=(C+h)/10, h=(D+g)/10.

The actual five emitted columns are
(A+a)%10+z=7+9*t,
(B+b)%10+(A+l)%10=5,
(C+d)%10+(B+i)%10=9,
(D+e)%10+(C+h)%10=13,
(Z+f)%10+(D+g)%10=2+9*c.

The four raw overflow balances retain the shifted reflected carry:
5+10*(d+m)=B+A+b+l,
9+10*(e+l)=C+B+d+i,
13+10*(f+i)=D+C+e+h,
(2+9*c)+10*(g+h)=Z+D+f+g.
These come from the public next_column_overflow_interior theorem. The reflected source cut is L-(s+i)+1, not L-(s+i). The i=0 emission is handled separately with folded_emission_overflow and the complete extended top.

## New necessary branches

### t=1

The first emitted coefficient16 and the adjacent coefficient5 force A=9, a=0, l=1, z=7. Then the same carry chain gives b=0,m=1; B=15,d=1; C=3,i=0,e=0; D=9,h=1,f=0; and Z=12,g=1,c=0.

The public rigid predicate therefore fixes
p(s..s+4)=[9,15,3,9,12],
cp(s..s+9)=[0,0,1,0,0,1,1,0,1,1],
extended p L(s+9)=7.
The alternative C=12 allowed by the intermediate nine emission is rejected by the actual next thirteen emission.

### t=0,c=0

The already accepted odd_growth_inner_suffix_impossible endpoint is invoked directly with the same p, k, admissibility, terminal carry, and five columns. Its proof is not reproduced or replayed.

### t=0,c=1

The actual thirteen and eleven emissions first give h=f. Set r=Z%10+g. The central evenness and actual low quotient give
2<=r<=9, Z=r+9*g, r%2=g.
The raw central balances then give
D+r=11+9*f,
C+e=r+2+10*i.

There are two necessary cases.

Ordinary family:
2<=r<=7, e=i, and successive actual quotient/balance pairs force
A=r-2+9*b,
B=7-r+9*d,
C=r+2+9*e,
D=11-r+9*f,
Z=r+9*g,
m=b, l=d, i=e, h=f,
r%2=g,
r+a+z=9+b.

Exceptional family:
r=8, C=9, d=e=1, f=i=0. Central parity gives Z=8,g=0, then the same balances give
[A,B,C,D,Z]=[15,9,9,3,8],
[b,d,e,f,g,h,i,l,m]=[1,1,1,0,0,0,0,0,1],
a+z=2.

Together with the accepted zero/zero obstruction and the rigid t1 branch, this proves t+c=1. No branch is created from independent inlet variables; every scalar parameter is instantiated by the actual shared source cut before either physical branch is returned.

## Literal-target adapter

The second endpoint takes a separate target q only through equality with nextColumns p(2*k+1) on EVERY index below the full growth width2*k+2. NormalizationBridge.admissible_next and admissible_congr therefore give admissibility of this same complete q. Its literal bits t=carry q(k-3) and c=carry q(k+1) are bounded using carry_bounded. The five target equations are then transported through the finite edge and supplied to the first endpoint.

No global equality outside the represented width is needed or asserted. In the minimum-gap width30 family, k=14 and the target cuts are exactly11 and15, matching the earlier source-suffix contract.

## Boundary and positive-control compatibility

At k=4/s=0 the source remains width9 and z=extended p9(9)=1. The statements keep this actual terminal value rather than replacing it with an interior output. The rigid branch would demand z=7. The exceptional branch would demand cp(0)+z=2 although cp(0)=0. The ordinary branch has m=1=b and r+cp(0)+z=9+b, which would require r=9 despite r<=7. Thus no hidden s>0 or free-inlet premise was introduced.

The already supplied centre11 Collision source ae322ac6facf0d4157caf788e949417123605d7c is compatible with the ordinary family. At k14/s10 its inner precursor coefficients are [4,1,8,5,6], obtained with r6 and all ten window cuts0; the actual extended term is3. This is a reuse/compatibility observation about the supplied model, not a new search or a converse proof.

## Reuse and proof controls

- The old public zero/zero obstruction is reused once.
- Small private index/window normalizers reproduce the already reviewed physical API alignment; they introduce no new theorem claim.
- New arithmetic lemmas operate on narrow scalar contexts. Binary case splits are ordinary rcases; all arithmetic is ordinary omega.
- No finite transition table, native_decide, new axiom, sorry, or numeric orbit claim is present.
- Closed decide uses are only small numerical index/inequality facts.
- Global source options follow the imported lane: autoImplicit false, Elab.async false, maxRecDepth100000, maxHeartbeats16000000.
- The source is not compiled and its #print commands have not been executed. Native acceptance remains the root's separate canonical gate.

## Preserved progress and independent review

- Scalar/support partial: c5e46832f9c19c924324a35898409a2cabaf1639.
- Independent scalar/support review: 354f63b06e9d452b8f4d1a06f6a0903776e5b49d,5743B,source-only PASS.
- Full physical-branch partial: f75db8568dcebd3ba6eae9c580ef6cfa09bf919d,20442B; exact readback. Peer reported source/API PASS of its14 checks while awaiting the final adapter.
- Full source: 4cba851af47ea82567d074609074f0504035416d; exact readback.
- Final independent source/API review: aa3bbdea7f67b411b34a1376800af1b8b042752b,13312B,30 checks,exact readback,source-only PASS. No source correction was requested. It remains distinct from native acceptance.
