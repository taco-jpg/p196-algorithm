# Whole Task30 mathematical/source/API review

The supplied source supports the four stated source-level conclusions. The complete source, expanded audit, direct supplier interfaces 和 retained actual histories were inspected. Native execution remains pending.

## Exact current pair

Source core: `f29f68e27175b4a3fd823970faae2830ba448ec4`.
Source: `sources/TenThirteenEightReturnObstruction.lean.txt`, 24,986 bytes.
Audit: `sources/ImportedAudit.lean.txt`, 3,433 bytes.
Author-final: `c759a467585cf14db9853a02775bb33c991585f3`.

## Terminal physical lower bound

For output [1,6,13], outer1 rules out nongrowth. The growing head gives source outer10 和 low carry1. Write a,b,r for the actual reflected carry ports. The second source column is 5+9a, with low carry a at the third position.

The third equation is
`13=(x+a)%10+(5+9a+b)%10`, with `b=(x+r)/10`, `x≤18` 和 binary a,b,r.
The reflected term is `5−a+b`, so `(x+a)%10=8+a−b`.
For b=0, the high quotient gives x+r≤9. The wrap x+a=10 cannot satisfy the displayed remainder, hence x=8.
For b=1, x+r≥10 implies x≥9. The unwrapped possibility is inconsistent with the required remainder; the wrapped equation gives x=17.
Consequently x=8+9b 和 the next low carry is b.

The reflected contribution in the fourth output is then `(8+9b+r)%10`: 8/9 for b=0 or7/8 for b=1. It is at least7. The other summand is a natural-number remainder, so the entire fourth output is at least7. This proves a lower bound; it does not claim an actual row attaining it.

## Nongrowing cells 和 preserved wraps

The full cell equations are
`a=(x+lo)/10`, `hi=(x+b)/10`, `Y+10(a+hi)=2x+lo+b`,
with x≤18 和 both outgoing carries at most1.

| Input cell (lo,hi,Y) | Source x | Outgoing (a,b) |
|---|---:|---|
| (0,1,8) | 14 | (1,0) |
| (1,0,14) | 6 | (0,1) |
| (1,0,1+9c) | 4c | (0,c) |
| (0,1,4c) | 10+2c | (1,0) |
| (1,0,10+2c) | 4+c | (0,1) |

For high0/low1, x+b≤9. If the low quotient is1, x=9,b=0 和 the emitted value is9; this branch conflicts with each requested output above. Otherwise the low quotient is0 和 the displayed values follow from the linear emission equation, including its parity.
For high1/low0, the alternative x=9 requires b=1 和 low quotient0, again emitting9. For x≥10 the low quotient is1; the linear equation then gives the displayed values. Both c cases are retained.

These are necessary cell identities inside one admissible source. They are not a declaration that separately listed cells can all be physically realized.

## Exact actual-history chain

| Row | Clock | Width | Exterior | Low carries | Reflected carries |
|---|---|---|---|---|---|
| d | k | W | [10,13,8,1+9c] | supplied current row | supplied current row |
| p | k−1 | W | [5,6,14,4c] | [0,0,0,1,0] | [0,0,1,0,c] |
| q | (k−1)−1 | W | [2,13,6,10+2c] | [0,0,1,0,1] | [0,1,0,1,0] |
| r | ((k−1)−1)−1 | W | [1,6,13,4+c] | [0,0,0,1,0] | [0,0,1,0,1] |

At each stage the canonical predecessor is selected first. Its whole forward join supplies the four required outputs. The applicable growth alternative is excluded; terminal carry0 then makes its own nextWidth equality preserve W. The accepted width estimate applied to each retained actual row supplies the next positive clock.

The terminal actual lower bound is applied to SAME r. It yields fourth≥7, while the exact retained fourth is4+c≤5. All stages retain c≤1, including c=0 和 c=1. The internal reflected carry used to prove the terminal bound is a separate binder.

## Complete parent selector

Task29's genuinely reviewed endpoint supplies SAME p@(k−1),widthW−1 with [10,4+9a,8+9b,1+9c], both full carry vectors, full canonical/admissibility evidence, overflow, nextWidth 和 pointwise join. W≥8 ensures widthW−1≥5.

Under a=1,b=0, this p matches the new obstruction. Therefore a=1 implies b=1. The exact22-byte type insertion leaves the entire1203-byte parent otherwise literal. All21 returned parent tuple fields remain; no caller assumption is added. The remaining a=0 cases 和 high/high a=b=1 cases are unchanged.

## Findings

### F01

The four endpoints have distinct scopes: one physical incoming bound for Admissible L p with L≥4, its actual orbit196 lift at W≥5, the actual [10,13,8,1+9c] obstruction for c≤1, 和 a same-predecessor selector extending Task29. None asserts occurrence of a local prefix or a global orbit invariant.

### F02

All 31 declaration bodies were read: 27 private declarations 和 four public proofs. Eighteen private declarations are byte-literal reuse from the complete Task24, Task21 和 Task27 donor sources. Twelve utilities, five existing obstruction/scalar helpers 和 the one-six second scalar receive no new credit. Only Foundation, PrefixObstruction 和 Task29 are Lean imports.

### F03

The current direct Task29 supplier is covered by Root's complete genuine 59/0 at source34b1fd2a. Its source, original audit 和 all four API maps match the consumed parent. The candidate's older PENDING metadata is retained as historical; the current review binds the actual edeb6806 genuine explicitly. Task24 genuine123 和 Task21 genuine102 are separate literal-donor authorities.

### F04

The actual_predecessor helper selects a canonical representation of orbit196(k−1). Accepted representation_next, decimal-length uniqueness 和 bounded-digit value_injective supply the exact nextWidth equality 和 every pointwise nextColumns join to the supplied current d. It does not replace the actual predecessor with an arbitrary admissible vector.

### F05

The accepted width estimate gives 2W≤k+7 for the supplied canonical row. At W≥5 it gives a positive clock. This is applied again to the SAME p 和 q before choosing further predecessors, so nested subtraction is never used as a substitute for a missing predecessor-existence argument.

### F06

For a physical output with outer1, the nongrowing alternative contradicts the accepted outer coefficient≥2 theorem. Terminal carry bounded by1 then forces growth. GrowingHead gives source outer10 和 low carry1. The reflected carries a,b,c remain the actual ports at L−1,L−2,L−3.

### F07

The literal one-six second relation gives source second5+9a 和 low carry2=a. In the new third relation, the reflected summand (5+9a+b)%10 equals5−a+b for binary a,b. Hence the first remainder equals8+a−b. Combining it with b=(x+c)/10 和 x≤18 gives x=8 when b=0 和 x=17 when b=1. Both values of the next reflected bit remain.

### F08

The derived low carry3 is b. The fourth growing emission is (p3+b)%10+(8+9b+c)%10. Its reflected contribution is8 or9 when b=0 和7 or8 when b=1, hence at least7. The other summand is nonnegative. The physical lower bound uses no fourth-column premise, 和 its internal reflected bit c is distinct from the correlated parameter c in the later actual chain.

### F09

The first actual lift applies the physical bound to columnSum p L of its retained canonical predecessor. Columns0,1,2 use the exact forward join, 和 the fourth bound is rewritten through that SAME join. W≥5 supplies L≥4; boundary reflected-port overlap is allowed, never treated as independence.

### F10

Each of the three incoming profiles excludes its growing alternative separately. A growing output [10,13] would have second column p1%10≤9. A growing [5,6] output has third≤11, contradicting14. A growing output [2,13] has second≤11. Admissibility bounds the terminal carry, so the remaining branch is exactly nongrowth.

### F11

The new nongrowing cell lemmas retain both quotient equations, the full emitted-column equation 和 both outgoing carry bounds. In the high0/low1 port, the exceptional x=9 low-carry wrap emits9; the requested outputs1/10,14,10/12 do not silently discard it. The high1/low0 x=9 wrap also emits9, distinct from outputs8 or0/4. Determining x first, then explicitly normalizing the low quotient, yields the complete outgoing carries.

### F12

The first SAME nongrowing profile takes [10,13,8,1+9c] to [5,6,14,4c], low[0,0,0,1,0], reflected[0,0,1,0,c]. The next takes it to [2,13,6,10+2c], low[0,0,1,0,1], reflected[0,1,0,1,0]. The third gives [1,6,13,4+c], low[0,0,0,1,0], reflected[0,0,1,0,1]. The same external bit c is used throughout; both c=0 和 c=1 survive every necessary local profile.

### F13

The actual obstruction applies these profiles to canonical p at k−1, q at (k−1)−1 和 r at ((k−1)−1)−1. Each profile's terminal carry0, combined with its own nextWidth equation, proves L=W, M=W or N=W. All four column equations are transported through the corresponding full actual join. No clock or width is borrowed from another row.

### F14

The terminal actual bound is applied to that exact r at the third preceding clock 和 unchanged widthW≥5. It gives fourth≥7, while the retained last column is4+c≤5. This contradiction covers both fourth choices of the initial row. The bound internally selects its own legitimate actual predecessor; it never asserts local feasibility as orbit membership.

### F15

The selector invokes the complete Task29 endpoint once, returning the SAME p,a,b,c,t 和 all original 21 tuple fields unchanged. Under a=1 和 b≠1, the existing bit bound forces b=0, producing actual p=[10,13,8,1+9c] at k−1,widthW−1. Task29's W≥8 gives the required predecessor width≥5. The obstruction applies to this SAME p, giving only a=1→b=1.

### F16

Removing the unique22-byte guard insertion recovers the entire1203-byte Task29 public type from the current1225-byte type. All nine caller assumptions remain literal. The a=1,b=1 arm, every a=0 alternative, both c values 和 t remain in the full conclusion. This is not a universal a=0 theorem or a completed original-frontier attachment.

### F17

The four complete source types match the imported examples byte-for-byte: raw197/211/244/1225, trimmed191/205/238/1219, callers7/8/11/9. Both files request all four fully qualified axioms; explicit_imported_types is numeric4. All four raw/expanded maps 和 original source/audit origins are retained.

### F18

Root's earlier bounded third-cell consultation 和 Task31's copied-scalar inspection are disclosed as narrower scopes. Author98/0 和 its saved six scalar implication groups were read as author evidence; neither author runner nor scalar census was replayed. The present whole-module review requests no source correction. Lean elaboration, imported-type execution 和 native acceptance remain pending; P196 remains UNDECIDED.

## Reproduction boundary

The saved independent runner checks exact source/API/proof-obligation bindings against complete ordinary UTF-8 references. It does not execute the author scalar suite, Lean, a native verifier, any original log/parser, archive or opaque object body. Reproduction of these bindings is distinct from kernel acceptance of the Lean module.
