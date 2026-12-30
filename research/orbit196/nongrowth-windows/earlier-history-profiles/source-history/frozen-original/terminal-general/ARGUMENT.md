# Terminal100 third restriction without an outer-head premise

## Checked statement

For the same admissible folded column function G of width N>=3, assume G1=9 and the three physical steps have growth flags100. Write E=nextColumns(G,N), Q=nextColumns(E,N+1), D=nextColumns(Q,N+1). If D2<=9, then G2 is not3,8,12 or17. There is no premise about G0 or D0.

## Argument

The accepted physical OuterStep relations imply 10<=G0<=13, E0<=4 and Q0<=9. Indeed G0=9 would produce E0=10, incompatible with the next nongrowing step; the two nongrowing steps force E0<=4. Consequently the low carries of G through indices1 and2 equal1.

The G1=9 emission equation bounds E1 by4. Its low carries through index2 are zero. The next nongrowing emission bounds Q1 by9, giving the same zero low carries in Q. The reflected G carry at N-1 equals that at N-2 because the reflected coefficient is9. With a=carry(G,N-2) and b=carry(G,N-3), the third relation is exactly

    a = (G2+b)/10
    E2 + 10*((G2+1)/10+a) = G2+10+a.

The unchanged accepted growing_bad_values lemma sends G2 in {3,8,12,17} to E2 in {3,8,13,18}. The two subsequent nongrowing equations, with their exact reflected carry quotients, satisfy the unchanged two_flat_bad_values lemma. It forces D2>=12, contradicting D2<=9.

This generalizes the previously checked head11 result without changing that provider. It applies even when the preceding arrival into G is nongrowing; no earlier clock is assumed.

## Verification and boundaries

Lean4.19 compilation, official replay of the same emitted object, and a separate complete nine-input imported contract/axiom audit all pass. The existing scalar and outer-step providers were reused with zero native reruns. Independent specification review is retained with its provider-authorship disclosure. All three exact stage receipts, logs, source, object and audit are preserved. No failed native attempt occurred.

This is a necessary terminal restriction, not a physical realization, a complete finite certificate, an original-frontier closure, or a resolution of P196. The no-head supplied canonical G/D wrapper is a separate current obligation.
