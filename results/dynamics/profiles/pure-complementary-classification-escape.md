# Pure complementary profiles: complete classification and sharp escape

**LEAN-VERIFIED.** The mathematical theorems of REPORT_202 §§1–3 are formalized in full, with ordinary integer bridges.
Exact nonneutral refolding covers every boundary, both overflow endpoints, and arbitrary bases and widths.
A pure profile has a pure successor iff it is a nonempty repetition of `(c,H,H,c)` and `2c+1 ≠ b−1`, where `H=2(b−1)−c`.
The actual successor word is proved; overflowing pure profiles and any pure profile with a constant run of length at least three leave the class immediately.
Every pure profile in base `b ≥ 3` escapes within `ceil(log₂ b)` steps; the exact equality/strict-threshold first-exit formula is included.
Concrete four-digit canonical integer witnesses attain the bound in every base; the decimal witness is `1980`, with exact bound `4`.
The proof uses the unchanged quotient carries, output digits, actual widths, and ordinary numeric reverse-and-add from `Agent422BaseDigits`.
Base `2` has no pure complementary profiles. Departure from this restricted class does not assert palindromicity.
Scope excludes REPORT_202 §§4–5 bulk-period arithmetic and regular reset constructions; no decimal Lychrel instance is supplied.
Lean: `lean/P196/DigitCarry/Centres/PureProfiles/{Actual,Refolding,Pattern,Necessity,Classification,Escape,FirstExit,Sharpness}.lean`.
Registry: `lean/registry.d/digit-carry/centres/pure-profiles/PureProfiles.json`; legacy coverage: `reports/verification/paper-coverage/legacy-statement-audit.md`.
