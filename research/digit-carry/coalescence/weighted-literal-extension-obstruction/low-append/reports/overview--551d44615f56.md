# Literal whole-integer low-append obstruction

This is a scoped all-width result, not an exclusion of arbitrary decimal orbits and not a solution of the Lychrel problem. It concerns the proposed renewal (n\mapsto10n+d) at **successive actual width-increasing reverse-add steps** (with all intervening width-preserving steps included). The number of intervening flats may vary by epoch; the appended digit may depend on the entire current word.

Suppose this relation held forever for some positive finite integer. Width increases by one at each such step, so we can discard a finite initial segment and assume width at least four, all epoch numbers have leading digit 1, and the first three leading digits are fixed `1,a,b`. Write the units and tens digits of the current epoch number as `u,v`. At an actual growth step let `q` be the outer pair sum in the input and `h` the carry from the next inner digit into the high outer digit. The leading output digits are `1,q+h-10`, and the units digit is `q mod 10`. The append relation therefore gives `d = a-h mod 10`. After two append epochs we necessarily have both `u,v` in `{a,(a+9) mod 10}`.

At an intermediate clock let the two leading digits be `A=[A0,A1]`, and the two trailing digits, units first, be `B=[B0,B1]`. Put `qi=Ai+Bi`, and let `h2` be the actual (unknown) high carry from the rest of the number. The genuine carry equations are
```
l1 = [q0 >= 10], l2 = [q1+l1 >= 10]
h1 = [q1+h2 >= 10], g = [q0+h1 >= 10]
C = [q0+h1-10g, q1+h2-10h1]
D = [q0-10l1, q1+l1-10l2]
```
Here C are the old leading positions of the sum, D the low positions, and a new leading 1 is prepended iff g=1. This is exact even when the true middle digits affect h2: the graph allows both h2 bits independently, so it only overapproximates possible physical trajectories. Width remains at least four throughout, so no middle-cell overlap can invalidate the projection. On a flat step the outer pair sum changes from q0 to 2q0+h1; because q0>=1, at most four consecutive flats are possible before growth. Thus every next-growth macro is covered by enumerating 0..4 actual flats followed by actual growth using these equations, without imposing a clock schedule.

Start each macro with `A=[1,a], B=[u,v]`. At growth the append condition implies `C=[a,b], D=[d,u]`. It gives an edge from state `(a,b,u,v)` to `(a,b,d,u)`. Across all 400 states, exactly these four edges meet the necessary conditions:

| source | target | flat count |
|---|---|---:|
| (3,1,2,2) | (3,1,3,2) | 2 |
| (3,2,2,2) | (3,2,3,2) | 2 |
| (7,6,7,6) | (7,6,7,7) | 1 |
| (7,7,7,6) | (7,7,7,7) | 1 |

No target is a source. Hence there cannot be infinitely many successive append macros. The deterministic original operation increases positive n strictly, eventually grows at every given finite digit bound, and so indeed supplies infinitely many growth epochs. Contradiction to this proposed append renewal.

The standalone checker enumerates exactly the four edges and also checks the local physical adapter against all 9000 four-digit positive integers. The certificate is computational JavaScript plus the preceding mathematical adapter, not a Lean kernel certificate. It does not exclude insertion in the middle, high prepend, changing previously present digits, other coalescent relations, or any general Lychrel invariant.
