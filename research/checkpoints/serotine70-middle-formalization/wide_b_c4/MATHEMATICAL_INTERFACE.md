# C4 actual successor residue interface

Status: complete Lean source; native verification pending with researcher57. This document supplies no acceptance credit.

The input is the original `t, L, m, e`, with `0 < t`, `L = 2 * (m + 4) + 4`, canonicality of the supplied predecessor `orbit 196 (t - 1)`, its exact B source prefix, 和 middle coefficients `a,b` on that same row. The generic result is:

```lean
orbit 196 t % 9 = (8 + 2 * (a + b)) % 9
```

Let `S = ZeroGapB.source m`. The existing prefix theorem gives `S.length = m + 4`. Reflection of the actual column sums supplies the remaining two middle coefficients, so the full coefficient word is exactly `S ++ [a,b,b,a] ++ S.reverse`. The existing B source definition gives `S.reverse = S`. No new predecessor witness is chosen.

The accepted canonical step theorem identifies the actual successor with the weighted value of this full coefficient word. This theorem applies to column coefficients, including15; no digit bound on the coefficient word is inserted. The existing source value is `66 * 10^(m+2) + 55`, with residue4 modulo9. The four-column middle has exact weighted value `1001*a + 110*b`, with residue `2*(a+b)` modulo9. Powers of10 have residue1, so the two source blocks contribute8.

The original nonzero theorem retains its complete statement byte-for-byte: `a=5,b=15` gives residue3. The zero corollary uses `a=b=0` on the same predecessor tuple, giving residue8. Both follow from the generic endpoint.

No carry, first-hit, palindrome, positive-m, or canonical-middle hypothesis is added. No exclusion of the zero case, exclusion of all wide-B widths, or resolution of P196 is asserted. The original nonzero source430aa0c9, full-type audit24d32c06, 和 its static review remain in the prior permanent checkpoint04de15e0; exact local history copies preserve the source, audit, 和 status.

Imports remain only `P196Research13.BDeltaOneExactValue` 和 `P196.Drafts.Agent1CeilhalfVerification.PairWeights`. A separate source importer audit asserts all three complete theorem types 和 prints their transitive axioms. The accepted four-root dependency carrier requested by57 is original input evidence for a later gate, not native acceptance of this new module.
