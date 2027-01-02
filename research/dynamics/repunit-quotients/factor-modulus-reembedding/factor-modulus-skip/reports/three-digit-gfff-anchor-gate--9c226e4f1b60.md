# Exact nineteen-form three-digit GFFF anchor gate

This is a narrow structural negative, not a general GFFF exclusion. The signed outer anchors are a positive three-digit top A and signed low D of absolute value <1000; a middle block supplies an incoming top borrow b in {0,1}. The actual high normalized anchor A-b must lie in [100,999]. The normalized candidate head is leading(A-b) + (D mod 10).

The separated three-digit anchor update, as obtained from the mixed-width signed reversal identity, is
```
X = A + sign(D) R3(|D|) + [D<0] K3(|D|)
Y = D + R3(A) - b K3(A).
```
Here K3(c)=1000+R3(c)-R3(c-1), and R3 is padded 3-digit reversal. The projection permits either borrow bit independently and omits all further constraints of the actual middle. No actual center path is asserted by this gate.

For a head-10 growing step within the exact fixed-anchor absorption architecture with nonzero-unit source caps, the algebra forces the normalized post-G form A=110+d, D=10d with -9<=d<=9. Starting from these 19 forms, the gate permits the head sequence 1,2,5,10, with three literal flat-size anchor steps and then one high-anchor shift only if X is divisible by ten and 1000<=X<10000. Every step requires the actual top width and bounded low amplitude. There is no cap widening or discarded residual. If X is not divisible by ten, emission of a new residual is a different architecture, not covered by this gate.

Of the 304 forced start/borrow tapes, the only successful returns have d=5 and terminal A=110, D in {0,110,-110}. The same-family terminal is solely d=0, and no second renewal is possible. The other terminal values are outside the specified nineteen-form family; this theorem does not rule out other variable-calendar or variable-precision continuations.

## Verification
Exact [ThreeDigitGFFFAnchorGate.lean](ThreeDigitGFFFAnchorGate.lean) blob 16dfe30e48b07fc7da8e70f19c386184fe175724, independently strict Lean4.19 and official lean4checker PASS. finite_gate is axiom-free; no_two_renewals uses propext and Quot.sound only. The finite certificate is a necessary projected model, not an assertion of literal center realizability. No sorry/admit/native_decide and no Lychrel existence claim.
