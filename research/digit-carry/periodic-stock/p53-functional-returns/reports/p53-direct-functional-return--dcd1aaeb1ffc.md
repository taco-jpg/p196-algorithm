# Direct P53 center: deterministic arbitrary-period return (2027-01-01 UTC)

**OPEN; paper reduction and computation, not Lean-verified. No existence witness.** Main README and recent commits through 0041b992786e8df77b82797b5602c2ab37a01895 checked before this run: no accepted existence proof identified. Read the free-calendar-periodic-quotient-20261231 checkpoint and previous P53/R16 collar checkpoint. Unlike the 24-clock fixed-point graph, this exact partial functional graph includes every temporal multiple of 24 at each examined fixed cap width, without requiring identical blocks.

## Physical regenerative criterion

Use the original symmetric coefficient row in units-first order
`H_t ++ 9^k ++ C ++ 9^k ++ reverse(H_t)`,
with the stationary 53-column head H_t from check.py, k>=1, and a true symmetric cap C of length 2w+eps, eps in {0,1}; its center is even when eps=1. The head is 12-periodic, with growth g=1 precisely at t=0 mod 4. Low inward carry p=L[t mod 12] and high outward carry 1-p are fixed by the actual head. Each raw9 stock loops its incoming carry; the emitted digits are a=9(1-p) on the low side and b=9p on the high side. Normalize C from incoming p to its entire emitted digit word D; require actual outgoing carry 1-p. The new physical head is the next H_t.

At flat phases strip the two heads, then strip k paired stock digits: the remaining digit word is D. At growth, the actual appended overflow 1 pairs with the first low head digit; the innermost displaced high head digit is b (checked on all three growth phases). After stripping the two next heads, the remaining digit word is a^k ++ D ++ b^(k+1). Therefore:

* F: next cap is fold(D); parity and reserve unchanged.
* G, eps=0: next cap is fold(D ++ [b]); eps'=1, k'=k.
* G, eps=1: require D[0]=a (equivalent to first cap coefficient 9); then next cap is fold(D[1:]); eps'=0, k'=k+1.

Here fold(E)=E+reverse(E) pointwise, on the actual full digit word, including its true center. These formulas are exact for every k>=1, not finite interpolation. The cap width w never changes. Both parity classes are covered by choosing an odd-growth root phase 0 or 4. At that root the first coefficient must be 9; width zero is impossible because its center would have to be odd. The remaining w-1 pair coefficients range independently over 0..18 and the true center over 0,2,...,18. Thus the finite domain has 10*19^(w-1) elements. The deterministic 24-step partial return map is exact: each edge increases the actual reserve by three. A directed cycle of m edges would give a concrete finite regenerative family with gain 3m, allowing different caps in all the constituent 24-blocks. The search tests directed cycles, not just fixed points. Any infinite execution in this direct fixed-width architecture must eventually give a cycle.

All-phase safety follows directly: at growth the head's first coefficient is 10, so the first normalized digit is 0 while the leading overflow is 1. At flat phases the head has a coefficient >=10. For a symmetric raw row and no overflow, palindrome equality would imply c_i=c_(n-1-i) and c_(i+1)=c_(n-i), since differences of binary carries have magnitude <=1. Hence c_(i+1)=c_(i-1), and c_0=c_1=0 imply all carries are zero, contradicting a high coefficient. The first ordinary normalized image of any initial row on a cycle would be a positive Lychrel seed: realize each mirrored coefficient by two decimal digits summing to it, choose the more significant end digit nonzero, and realize any even center by its half. Induct on the physical cap cycle and reserve gain. This is a sufficient paper argument, not a new Lean theorem.

## Executed evidence

Compile/run:
```
g++ -O3 -std=c++17 cap.cpp -o cap
./cap 6
g++ -O3 -std=c++17 scout.cpp -o scout
./scout 4000
python3 check.py
```

Exhaustive root enumeration (all periods, both parity classes):

| w | root states per phase | edges phase 0 | edges phase 4 | cycles |
|---:|---:|---:|---:|---:|
|1|10|0|0|0|
|2|190|0|0|0|
|3|3610|0|0|0|
|4|68590|0|0|0|
|5|1303210|16|0|0|
|6|24760990|166|32|0|

52,273,200 root states total, 214 guarded block edges, no cycles. Width 7 was attempted but interrupted before either phase completed; no result at width 7. The adaptive cycle scout with insertion and mutation performed 262,400 trials across widths 5..30, roots 0 and 4; no cycle, maximum accepted duration 30 clocks. This is heuristic and not an exclusion beyond width 6. The C++ scout compile emitted a warning because the included main is renamed to exhaustive_main and has no explicit return; that function is not called by the scout.

Independent check.py normalized/rebuilt the actual whole decimal integer at every accepted control, tested true center, head, growth and palindrome safety: 12 exact head phases; 23,323 successful integer comparisons; 26,677 randomly generated inputs rejected by the boundary guards (not arithmetic failures). These controls are not universal formal verification.

Exact published Git blobs (verified against local executed sources):
- cap.cpp 6f434009da71cb2bbe80bf87e596a72dbe8d43bf
- scout.cpp 224d6bf662f0c49a8a1e4e15d5cb10ef687dac6b
- check.py 842aef104689225fe65a0b7bfe0ad547f4b46a89

Serotine status authenticated but no slot availability disclosed; no agent joined or displaced. Lean executable absent locally. No proof of decimal existence or global exclusion. Next target: invert the deterministic full-cap map in blocks and propagate exact preimages at arbitrary width, or vary the external head/stock with physical stock-birth macros; do not repeat finite-period searches at widths <=6.
