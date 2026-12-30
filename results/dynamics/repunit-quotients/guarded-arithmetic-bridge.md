# X07GuardBridge

**LEAN-VERIFIED · base 10 · arbitrary exponents and quotients.** Formalizes the existing X07 ordinary-integer quotient identity and its safety domain.

- For `0<q<10^h`, `q%9=2`, the canonical integer `(10^h-1)*q` is nonpalindromic and its ordinary reverse/add step equals `(10^h-1)*quotientStep q`.
- The executable scalar update preserves residue two; exact ordinary-orbit correspondence requires the guard before each transition, while endpoint safety requires its guard too.
- Complete next-step criterion: at strict canonical digit width `m≤h`, the successor is palindromic iff `m=h` and the padded complement `10^m-q` is symmetric.
- At a full-width exit, the successor is nonpalindromic iff the padded reversal difference is positive. The exceptional palindrome equals `10^(2h)-1`.
- Six modules, 15 registered endpoints. Reproduce with `python3 tools/verify.py --changed` on this change.
- This is a new formalization of existing mathematics. The fixed-exponent guard eventually fails; an indefinitely composable return and a decimal Lychrel witness remain UNDECIDED.

[Formal source](../../../lean/P196/Dynamics/RepunitQuotients/OrdinaryBridge) · [Scope and proof structure](../../../reports/dynamics/repunit-quotients/guarded-arithmetic-bridge.md) · [Registry](../../../lean/registry.d/dynamics/repunit-quotients/ordinary-bridge/RepunitQuotientOrdinaryGuardBridge.json)
