# StrictGF variable-cap substitution, terminal lock, and physical bridges
2026-12-31 Pacific. **UNRESOLVED: no decimal Lychrel existence proof; no new Lean kernel verification.** This is an independent nonstationary-cap route, not a rerun of #963's stationary/helical head graph. Source graph blob 82e373474082b08ebb419d0d8077763e2acca684 and conditional GrowingHelicalTerminal source blob fb52a8a9d1e3b321ac29f7d188688b85845d969e retrieved directly. Original FoldedCarryTransducer/Definitions.lean unchanged.

## 1. Exact four-clock cap transducer
Use the ordinary folded pair q in 0..18, indexed exterior to center, and the actual even terminal. At each column use low carry l, incoming high-side carry h, chosen inward high carry b in {0,1}, and (on growth) pending actual high digit d. Require floor((q+b)/10)=h. Put A=(q+l)%10, B=(q+b)%10, l'=(q+l)/10, h'=b, d'=B on growth. F emits A+B; G emits A+d. This is exactly Transition/emit. Pack state as 20*l+10*h+d on G, and 20*l+10*h on F (the actual Lean F delay remains -1). Across GF GF compose the four ordinary-column transitions, passing each emitted q to the next row. State is a 4-tuple, true left initial (11,0,11,0), first pair positive in each physical row. An edge records phase-zero input q and phase-four output q. This is an unrestricted four-clock transducer: no q4=q0 spatial shift, no temporal repeat of the cap, no cap width bound in its definition.

For even width, each true terminal target T with ledger ending even after 4 clocks appends one pair a. A cap path from the true initial to T spells input w, output v, with actual next folded word C_T(w)=v ++ [a]. Exact terminalExtra/terminalCenter determine the appended pair; no free padding. C_T is a partial function because the mirrored symmetric raw coefficient word and its true center uniquely determine all actual decimal carries. A cap can change shape arbitrarily and grows one pair per macro.

For the two new p5 SCCs:
T_L=(1,0,25,10), a_L=1; T_H=(38,30,14,20), a_H=17.
Each has a five-column loop with the following complete packed port vectors, in exterior-to-center order, and phase q rows:
L ports (including repeated final gate):
(1,0,25,10), (12,0,15,30), (25,10,25,20), (15,30,1,0), (25,20,12,0), (1,0,25,10).
L rows:
q0=(1,15,4,15,1)
q1=(2,7,10,10,7)
q2=(4,15,1,1,15)
q3=(10,10,7,2,7)
q4=(1,1,15,4,15).
The terminal ledger is center none,2,4,none,none; at clock 2 extra q=10, at clock 3 its emitted q=1. H is the exact interior complement (q->18-q, carries->1-carry, G delay->9-delay) of L:
H ports (38,30,14,20), (27,30,24,0), (14,20,14,10), (24,0,38,30), (14,10,27,30), (38,30,14,20).
H rows:
q0=(17,3,14,3,17)
q1=(16,11,8,8,11)
q2=(14,3,17,17,3)
q3=(8,8,11,16,11)
q4=(17,17,3,14,3).
H center ledger none,16,14,none,none; extra q=8 then q=17. Complement symmetry is interior only: it does NOT preserve the actual initial head.

Writing W for the corresponding q0 five-letter stock, loop output is [a] ++ dropLast(W) and final terminal appends a=last(W). Thus for *any* accepted cap w, the actual four-clock transform of w ++ W is C_T(w) ++ W. Every phase row of W contains an odd q, hence every corresponding actual integer is nonpalindromic. No separate high-head hypothesis is necessary for this paper-level safety argument: an odd sum of mirrored actual digits proves inequality. All q are realizable by low=floor(q/2), high=ceil(q/2); first positive q gives a positive canonical integer. For any number of copies W^j, j>=1, the same concatenation identity holds. The missing construction is one cap root whose sequence of C_T iterates remains in its domain, not a stationary or fixed-length head.

### Exact bounded-root reverse-cover criterion
A nonempty unbounded-length language L contained in dom(C_T), with
for all w in L, |w|>B -> exists u in L with C_T(u)=w,
suffices for existence. Indeed |u|=|w|-1. Starting from arbitrarily long words, descend to the finite set of roots of width <=B. One root supports arbitrarily long forward chains by finite pigeonhole, and determinism makes them the same forward chain. Attach W to that finite root as above; every clock is original and safe. This does not require a bounded cap or a periodic head. L may be given by a regular grammar. Its image under the finite transducer plus terminal letter is regular, so the required inclusion L intersect {length>B} subset C_T(L) is a finite automata inclusion test. One must actually exhibit L and prove this inclusion; we have not done so. Merely finding nonempty finite-depth preimages without uniformly bounded roots is insufficient.

## 2. All six distinct new even-center gates are directly locked
For an even input and a G step, let q be its final folded pair, l the carry entering its low column, e the actual common low/high carry at center, and d the pending high digit at center. Then
e=floor((q+l)/10), d=(q+e)%10, q<=18, l,e in {0,1}.
If e=0 then q<=9 and d=q; if e=1 then q>=9 and d=q-9. In both cases q=d+9e. This is a true-center identity, independent of exterior length or profile.
The six new even gates have:
| packed T | required last q=d+9e | appended a |
|---|---:|---:|
| (1,0,25,10) | 1 | 1 |
| (3,20,17,10) | 3 | 3 |
| (5,30,29,10) | 5 | 5 |
| (34,0,10,20) | 13 | 13 |
| (36,10,22,20) | 15 | 15 |
| (38,30,14,20) | 17 | 17 |
If one macro ends at one of these gates and the next macro ends at another, then the next macro's input last pair is the first gate's appended a, whereas its terminal phase-zero port requires its own q. Distinct gates require distinct a. Hence **no direct switch between distinct gates**, for every possible finite cap width. This does not exclude a bridge via a nonhelical intermediate gate, or a different odd-center architecture.

## 3. Actual two-macro bridges in both directions (intermediate gate essential)
The following roots are actual finite positive decimal integers realized by the floor/ceil split. Every integer clock through 12 is nonpalindromic, with actual GF GF repeated three times, independently verified by n += int(str(n)[::-1]). The destination gate is checked by the third macro, not just guessed from a raw endpoint.
L to H, seed 935531034528:
w0=(17,5,10,9,6,1), gate L;
w4=(17,9,1,11,9,9,1), intermediate gate (1,20,2,20);
w8=(15,6,18,9,1,6,3,17), gate H;
w12=(8,18,15,3,3,9,14,6,17).
H to L, seed 9222981228:
w0=(17,4,4,3,17), gate H;
w4=(17,5,6,9,9,17), intermediate gate (38,10,37,10);
w8=(17,11,3,17,8,15,1), gate L;
w12=(16,16,6,12,16,10,13,1).
These are finite true bridges, not a repeatable two-stock renewal; cap shapes do not match, and direct addition of the fixed periodic tail prevents a gate switch. A collision or moving-stock law is needed to use these bridges.

## 4. Exact computational controls and failed renewal tests
Four-clock unrestricted transducer reachable from true initial: 12,300 packed states and 235,664 ordinary-column edges (first-column positivity imposed separately; full exact terminal ledger on accepted words). Both p5 even gate domains were enumerated for every cap width 1..7. Each path was checked by complete symmetric-column normalization with true center and true growth. The per-width numbers of accepted words for L are 0,0,2,63,1136,21632,410800; for H 0,0,4,60,1136,21622,410804. Because terminal and input determine carries, accepted paths are unique. Among these roots, the longest successive fixed-gate recurrence is 3 macros for both. This is a bounded test, not an all-width exclusion.
Relaxing the requirement that later macros hit those same gates, enumerate starting cap widths <=7 in all six even gate domains; keep genuine GF GF and all actual nonpalindromic outputs. Counts of roots/longest complete safe macros:
1: 433633/27; 3: 81588/25; 5: 52368/20; 13: 52347/15; 15: 81577/32; 17: 433626/23.
The longest root (17,8,4,4,8,9,15), integer 94224587442248, has 130 initial safe strictGF clocks (32 full macros); it is not an infinite witness.
For each distinct-gate bridge reached in these runs, search for a nonempty ordinary-column interval [i,j), 1<=i<j<=initial cap width, with equal actual packed ports at i,j on every clock through the full destination macro. Such an interval can be inserted simultaneously in every row any number of times, by concatenating genuine local transitions; this preserves terminal ledger and all original mismatch witnesses outside/inside the duplicated block. This exact pumping test would give a uniform variable-stock bridge, with the input block U transformed to its output block V at the destination. No bridge in the tested widths passed the equal-port test. This is not an exclusion of larger caps or multiple correlated moving cuts.

## 5. Status and next target
No actual all-time seed. No newly compiled Lean theorem: Lean/lake absent from this execution environment. The simple center-lock arithmetic draft is supplied separately; do not treat it as checked. The existing conditional GrowingHelicalTerminal source is not a completed existence proof. The constructive target is a regular bounded-root reverse cover for C_T, or a parametric intermediate-gate bridge with a regenerative nonstationary cap language. Do not rerun the width<=7 fixed-gate or bridge pump searches.
