# Recurrent low centers in every positive decimal orbit

**LEAN-VERIFIED.** REPORT_206 §§3.5, 4–5, 6.3, and 7 are proved for the unchanged ordinary reverse-and-add dynamics.
Every positive integer orbit has a canonical profile with central coefficient at most `9` at arbitrarily late times.
A starting center in `[10,17]` becomes low within six transitions; odd starting width improves this to five.
A maximal central `18`-run of length `r` yields a low center within `5r+6`; its saturated center already exits by `4r+1`.
The proof derives center inequalities and carry-frequency restrictions from actual normalization and follows the same maximal central ancestry until exit.
Canonical-digit transfer gives integer-level recurrence and all three numerical bounds, without an assumed carry schedule or palindrome avoidance.
Consequently a permanently high physical center cannot certify an infinite positive orbit; an odd-width low state has middle digit at most `4`.
Scope: the physical center only; exact case formulas in §3 and the isolated-block criterion in §9 are separate claims. No decimal Lychrel instance is supplied.
Lean: `lean/P196/DigitCarry/Centres/LowCenters/{Step,CentralAncestry,Recurrence,Quantitative}.lean`.
Registry: `lean/registry.d/digit-carry/centres/low-centers/LowCenters.json`; section-level audit: `reports/verification/paper-coverage/legacy-statement-audit.md`.
