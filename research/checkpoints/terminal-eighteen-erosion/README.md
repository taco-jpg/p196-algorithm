# Genuine terminal-18 stock erosion under arbitrary actual clocks

Status: exact paper proof using the original folded carry transducer; the 72 local cases plus the initial cases were independently executed in Python. NOT a Lean kernel result or a Lychrel existence proof. No assumption of a fixed calendar, stationary collar, center digit, or hypothetical carry.

Reference: [original folded transducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean) (use repository path `lean/P196/FoldedCarryTransducer/Definitions.lean`), definitions `initial`, `Transition`, `emit`, `Terminal`, `terminalExtra`, `terminalCenter`.

## Theorem

For an actual folded coefficient word with p pairs and optional true center, let k>0 be the length of its maximal terminal run of 18 pairs, and let k' be that of its actual successor. Write g=0 for a flat step F, g=1 for a growth step G, and e=1 if the input has a center (odd decimal width), e=0 otherwise. Then

    F: k' <= k.
    G: k' <= k - 1 + e.

In particular a terminal 18 stock that remains continuously nonempty cannot survive k initial even-source growth clocks. Every positive finite ordinary reverse-and-add orbit has infinitely many growth clocks, alternating the input width parity, so the stock must disappear at a finite time. A later newly born 18 stock is not excluded; this is specifically an obstruction to an uninterrupted terminal-18 shield, not to arbitrary multiwall renewals.

## Proof

Let i=p-k be the first index of the maximal terminal stock. The exact digit emissions are x_j=(q_j+l_j) mod 10, y_j=(q_j+h_{j+1}) mod 10, where l_{j+1}=floor((q_j+l_j)/10) and h_j=floor((q_j+h_{j+1})/10). Carries are bits. F emits x_j+y_j; G emits x_j+y_{j-1}, with true initial delay y_{-1}=1. In particular q_i=18 forces h_i=1 independently of the true terminal.

If i=0, l_0=0. F at index zero emits at most 8+9=17, and G emits 8+1=9.

Otherwise q=q_{i-1}<18 by maximality. Under F, if the preceding emitted pair is not 18 then the new terminal stock cannot extend past index i. If it is 18, both emitted digits are 9. Since h_i=1, (q+1) mod 10=9 forces q=8 (the other possibility q=18 is excluded). Then l_{i-1}=1 and l_i=floor((8+1)/10)=0. Thus the first old 18 emits at most 17 and the new terminal stock is shorter. F adds no pair, proving k'<=k.

Under G, the first old 18 emits 8+l_i+(q+1) mod 10. Equality to 18 would force l_i=1 and q=8, but q=8 forces l_i=0. Hence this column emits less than 18 under G in every case. The original terminal rule appends a pair precisely for a growth step with an odd input width. Therefore k'<=k-1+e. This proof uses the original high carry from the first old 18, including when the stock meets the actual center; it imposes no independent terminal carry.

For the all-time consequence, an initially positive decimal integer increases strictly at each ordinary step because its decimal reversal is positive. Thus its values and lengths are unbounded. Each step adds at most one digit; each growth flips width parity. If k stays positive, the above inequalities may be iterated; after k even-input growth clocks the upper bound reaches zero, a contradiction. A renewal which passes through k=0 is not covered. QED.

## Exact local arithmetic reproduction

Run with Python 3:

```python
from itertools import product

for q, a, b in product(range(18), range(2), range(2)):
    l = (q+a)//10
    before_F = (q+a)%10 + (q+1)%10
    first_F = (18+l)%10 + (18+b)%10
    first_G = (18+l)%10 + (q+1)%10
    assert before_F != 18 or first_F != 18
    assert first_G != 18

for b in range(2):
    assert 18%10 + (18+b)%10 != 18
assert 18%10 + 1 != 18
print("PASS: 72 noninitial cases and all initial cases")
```

## Implication for construction

The indefinitely stable uniform-18 *ring* is not itself a durable true finite terminal stock. To use it in a finite positive seed, a construction must regenerate the stock after extinction, transfer the witness to a different protected body, or use an internal stock whose two moving boundaries are accounted for. The verified neutral singleton relay does not by itself supply such an all-time composition. This proof is a scoped obstruction; the main existence question remains open.
