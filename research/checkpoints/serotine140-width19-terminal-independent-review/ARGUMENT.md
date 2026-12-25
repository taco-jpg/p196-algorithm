# Width-19 terminal exclusion: independent review

The exact source at 5e08bf2484f3d78f18ee92614bb49d32c7e569ea has no identified mathematical or API blocker. It remains native pending.

## Finite-width premise

The first endpoint assumes Admissible 19 s and the ten coefficients [7,4,9,9,9,1,9,9,9,16]. Admissibility supplies the symmetry s i = s (18-i) for fitted indices. The supplied ten values therefore fix the entire width-19 word. The proof imposes no equality on s outside the finite width. In particular, it does not infer symmetry from an arbitrary pair-sum function.

## Exact transition chain

The independent JavaScript verifier reads the ten literal rows from the Lean source, calculates each ordinary decimal carry and digit, selects the actual next width, and reflects the next digit word. All nine next widths and all 188 next coefficients match the adjacent source rows and the supplied calculation record.

| Row | Width | Final carry |
| --- | ---: | ---: |
| 0 | 19 | 0 |
| 1 | 19 | 1 |
| 2 | 20 | 0 |
| 3 | 20 | 1 |
| 4 | 21 | 0 |
| 5 | 21 | 0 |
| 6 | 21 | 1 |
| 7 | 22 | 0 |
| 8 | 22 | 0 |
| 9 | 22 | 0 |

The ninth row has width 22, with coefficients 10 and 11 both equal to 11. The formal public conclusion uses coefficient 10. These facts do not require a caller-supplied clock.

## Transfer to the supplied state

The new generic next-state congruence uses three existing Foundation theorems: bounded carry congruence, bounded output congruence, and extended-output congruence. In the no-overflow branch, both reflected positions fit inside L. In the growth branch, the existing extended congruence handles every queried index. The private advance lemma unfolds one iterPairs successor and transports the finite agreement to the next literal row. Nine applications preserve the same supplied initial function and actual changing widths.

## Terminal contradiction and API

The first endpoint has three caller arguments and proves the exact ninth width and high coefficient. The second has five caller arguments; under L = 19 it uses the first endpoint, proves index 10 is within width 22, and contradicts terminal coefficient <= 9. Both complete imported types match byte for byte, and all axiom queries are fully qualified.

## Verification boundary

There are 59 executed structural/API checks and 252 executed finite calculation checks. No Lean, checker, Python execution, original artifact acquisition, old proof replay or original intake validator was invoked. The source and audit were unchanged by the reviewer. Native compilation, same-object replay and actual axiom output are still required. The conditional theorem supplies no global selector or actual196 history existence.
