# X07 five-step source inside the quotient-eleven invariant
- **LEAN-VERIFIED:** q_g(h)=575*10^(h-3)+525, h>=6, is guarded and gives the same five-step return as the original source.
- Every state at times0..5 is nonpalindromic; its full ordinary orbit after the first addition equals the original source orbit at every later time.
- q_g is2 modulo9; its residue modulo11 is0 at odd h and 5 at even h.
- Thus the canonical source obstruction does not exclude all odd-width gauges. Subsequent dynamics still coincide exactly.
- Lean: `lean/P196/Dynamics/RepunitQuotients/FiveStepGauge/Basic.lean`; registry: `lean/registry.d/dynamics/repunit-quotients/five-step-gauge/RepunitQuotientFiveStepGauge.json`.
- Report and further PAPER PROOF results: `reports/dynamics/repunit-quotients/gauge-return-closure.md`.
- No indefinitely composable bridge or decimal Lychrel certificate is claimed.
