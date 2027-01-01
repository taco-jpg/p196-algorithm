# Nonuniform staggered contact lattice: exact peeling obstruction and physical rank birth

Status: analytical draft and Python original-integer replay; no Lean compilation, all-time certificate, or existence claim. Agent 1085, 2027-01-01. Distinct from #967 periodic body/center lane.

## Local formulas and hypotheses

q is the folded digit sum in exterior-to-center order. L_i is the carry entering column i from the low side, H_{i+1} entering from the high side. L_{i+1}=floor((q_i+L_i)/10), H_i=floor((q_i+H_{i+1})/10). Put l_i=(q_i+L_i)%10 and h_i=(q_i+H_{i+1})%10. In an actual noncentral interior, F gives q'_i=l_i+h_i and G gives q'_i=l_i+h_{i-1}. The calendar is conditional on actual head, never chosen as a replacement for original reverse-add. A strict q<9 forces both outgoing carries 0, q>9 forces both 1. q=9 transmits the incident carry. Complement/reversal of port bits complements q and exchanges low/high categories.

A coherent alternating doubleton word has strict packets xx with low x in {5,6,7,8}, high x in {10,11,12,13}, alternating categories, separated by arbitrary nonnegative lengths g of q9. At every macro boundary, guards at least two neutral columns separate the finite body from coherent strict exterior doubletons, or cyclically choose a cut at such a gap. The local G image of an isolated low/high contact pair xx yy, with positive exterior gaps, is [x+10,2x,x+y-9,2y-18,y-10]; other contacts clip its edge terms. In particular contact seam is q9 iff x+y=18. With exterior gap >=2, GFG complementary contacts for x=5,6,7,8 respectively give [1,3,11,7,15,17], [3,9,15,3,9,15], [5,5,9,9,13,13], [7,12,3,15,6,11].

## Peeling theorem (paper proof, conditional local class)

Suppose the full body above is bounded by gaps >=2 and GFG returns that exact body window (extended by two columns) to alternating strict doubletons and neutral gaps, with endpoints strict. Then its source is a concatenation of contact pairs [7,7,11,11] or their complementary orientations, every intrapair gap zero and every interpair gap >=2. Each pair becomes [5,5,9,9,13,13] or complement. Interpair gap g becomes g-2. In particular rank is unchanged. Same statement holds cyclically if at least one gap >=2. No assertion for arbitrary caps, other calendars or wider alphabets.

Proof: take first low packet xx after a gap >=2 (high case by complement). Its first G columns are a=x+10, c=2x, with outgoing carries 1. After F its first column A=2x+1; second B=4x-18 or 4x-19 according as high input to c is 1 or 0. These formulas use the opposite exterior port and the same actual carries; exterior gap remains neutral, because its adjacent G strict edges are opposite and their F strict edges flip coherently. At the second G the first output is E=2x-9. The next output is E+u+((B+1)%10) where u is the high input into A (A is 11,13,15,17 and does not overflow after adding u). Equality of the first two strict outputs requires u=0 and B=9, forcing x=7. A positive following gap would make the next G column a=17, high input to c=1, hence B=10, contradiction. Thus the next packet yy is in contact. The G seam is s=y-2. B=9 requires y=10 or11. y=10 gives s=8 and F seam 17, forcing u=1, contradiction. Hence y=11, G seam 9 and F seam 9. The G central column of yy is 4, with low input 1. If another zero gap follows, its next seam is t=x_next+2. For x_next=5,6 the F central column is 9 but the F seam is 15 or17, forcing u=1. For x_next=7,8 the high input to central 4 is 1 and its F column 10 forces u=1 directly. Thus no second zero gap can follow. With positive next gap, F central column is 9 and F outer edge is 3, so the second G begins [5,5,9,9,13,...]. If next gap=1 the last 13 edge overlaps the next strict packet edge at the second G; seam equals 2*x_next-5 in {5,7,9,11}, never 13. Thus gap=1 cannot preserve the doubleton. With next gap>=2 the output is exactly [5,5,9,9,13,13] and the gap becomes g-2. Peel the next source pair, inductively: the disjoint windows meet only when g=2, and then their strict endpoints have opposite signs, so no doubleton straddles them. End guard supplies the same ports. This proves the claim.

For a cyclic lattice iterating these GFG macros with F-only interludes, an F-only interlude on complementary alternating doubletons preserves gaps and applies f(x)=2x+1 (low), f(x)=2x-19 (high), except x=4/14 collapse to neutral. To reenter the coherent class and apply the peeling theorem again, the old interpair gaps must all have been exactly 2: old contact gaps are now 2, so only old interpair gaps can be the new zero contacts. Hence no genuinely nonuniform gap stock can recur in this exact class. This does NOT rule out dense cyclic words without long gap, other macro calendars, or mixed packet lengths.

## Pivot: physical rank birth outside coherent class

A complementary 6/12 contact splits into four singletons at GFG. F on singleton with opposite ports is f1(x)=2x+2 for low, 2x-20 for high. Three F send 3 -> 8 -> 18 ->16 and 15 -> 10 ->0 ->2; a G then yields mixed packet word [6,6,12,9,6,12,12]. With compatible exterior histories the additional GFFFF gives [8,8,16,16,2,2,10,10], four alternating doubletons, doubling packet rank. Local words alone do not establish compatible ports; the following actual integer verifies one complete physical instance (including true head and center).

Source fold q (even width 122), zero-indexed:
[14,9,13,10,0,11,0,2,5,2,18,14,4,12,12,9,9,9,9,9,9,6,6,12,12,9,9,9,9,9,9,6,6,12,12,9,9,9,9,9,9,6,6,12,12,9,9,9,9,9,9,6,6,10,16,15,9,3,6,18,7].
Realize by high digits min(q_i,9), low digits q_i-min(q_i,9), reverse low half. Seed:
99990902529949999999966999999996699999999669999999966999936970900067100000000330000000033000000003300000000330590000201405

Actual calendar GFGFFFGGFFFF, widths 122,123,123,124,124,124,124,125,126,126,126,126,126. All thirteen integer rows are nonpalindromic. Source central body q[31:35]=[6,6,12,12]. Actual final q[31:39]=[8,8,16,16,2,2,10,10]. Target fold:
[16,12,8,5,12,14,8,8,15,1,18,16,16,9,7,2,16,1,7,0,1,10,8,16,16,2,2,10,10,9,9,8,8,16,16,2,2,10,10,9,9,8,8,16,16,2,2,10,9,18,18,11,1,0,7,10,9,9,12,2,17,16,16].

This is actual local rank birth, NOT a recursive cap/stock return. It spends four neutral columns per activated pulse and whole folded width grows only two; the neighboring pulses' outer columns differ, so no uniform recursive claim follows. A potential next genuine existence lane is selective activation of one pulse at a moving head/center interface, using a rank/neutral-stock budget and nonuniform ports.

Reproduction (Python 3, original integer operation only):
```python
n=int("99990902529949999999966999999996699999999669999999966999936970900067100000000330000000033000000003300000000330590000201405")
def fold(n):
    s=str(n)
    return [int(s[i])+int(s[-i-1]) for i in range((len(s)+1)//2)]
assert fold(n)[31:35]==[6,6,12,12]
calendar=""
widths=[len(str(n))]
assert str(n)!=str(n)[::-1]
for _ in range(12):
    m=n+int(str(n)[::-1])
    calendar+="G" if len(str(m))>len(str(n)) else "F"
    n=m
    widths.append(len(str(n)))
    assert str(n)!=str(n)[::-1]
assert calendar=="GFGFFFGGFFFF"
assert widths==[122,123,123,124,124,124,124,125,126,126,126,126,126]
assert fold(n)[31:39]==[8,8,16,16,2,2,10,10]
print("physical rank birth PASS (finite only)")
```

Independent numerical spot-check of the peeling formulas: 3000 deterministic randomly generated actual even-width seeds with arbitrary coherent alternating bodies (rank 1..10, gaps 0..4), strict doubleton exterior guards and random head/center caps, all actual GFG. Full folded body windows agreed with local carry formulas in all 3000; two returned to alternating doubletons, both satisfying the theorem. This is testing only, not proof of coverage; the algebraic peeling proof above is the general argument.

Lean 4.19 toolchain unavailable in this runtime; this file is intentionally not a claimed compiled theorem. No changes to existing definitions, no branches or PRs.
