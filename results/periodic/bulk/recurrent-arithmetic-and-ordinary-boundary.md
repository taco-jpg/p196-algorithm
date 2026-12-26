# Exact recurrent nonneutral bulk arithmetic in every base
**Label: LEAN-VERIFIED**
Source: `reports/bands/complementary/arithmetic-conditions-paper.md` §4 and `reports/obstructions/decimal-regular-family/base-arithmetic-and-template-paper.md` §3.
Actual carries prove every low/neutral/high run case and both overflow alignments.
An ordinary constant interval of length greater than `2*m` retains a derived scalar path for `m` additions.
The exceptional set `{0,b-1,2(b-1)}` is closed; returning interior paths avoid it.
For `M=2(b-1)=2^v*u`, `u` odd, recurrence is equivalent to `2^v` dividing the symbol.
The least labeled and complementary-pair periods are exactly the `+1` and `±1` orders modulo `M/gcd(M,s)`.
All labeled returns are multiples of the least order; bulk exists iff `b-1` is not a power of two.
Exact alphabets/periods cover bases 2,10,11,17,20,26 and all power-of-two bases; decimal all-time restrictions are explicit.
Scope: scalar bulk compatibility and necessary ordinary band-return conditions; no finite integer return or decimal Lychrel existence is inferred.
Lean: `lean/P196/Periodic/Bulk/BulkArithmetic/` (8 modules, 44 registered endpoints).
Registry: `lean/registry.d/periodic/bulk/bulk-arithmetic/BulkArithmetic.json`; details: `reports/periodic/bulk/recurrent-arithmetic-and-ordinary-boundary.md`.
