# X07 all-iterate quotient invariant
- **LEAN-VERIFIED:** F(q)=q+1+R_m(10^m-q), m=decimalLength(q), is 0 modulo11 at odd m and 2q modulo11 at even m.
- Every scalar iterate of an 11-divisible quotient remains divisible by11; valid varying containing widths also preserve the invariant.
- For every h>=5 the exact source 9*10^(h-1)-52 has residue1 or5 modulo11, so scalar continuation from an 11-divisible quotient never reaches it.
- The exact-source restriction is essential: odd-width gauge variants in `reports/dynamics/repunit-quotients/gauge-return-closure.md` escape that obstruction.
- Whole-decimal interpretation requires the existing X07 guard; unguarded bridges and decimal existence remain undecided.
- Lean: `lean/P196/Dynamics/RepunitQuotients/Mod11/Basic.lean`; registry: `lean/registry.d/dynamics/repunit-quotients/mod11/RepunitQuotientMod11Dynamics.json`.
- Report: `reports/dynamics/repunit-quotients/all-time-scalar-mod11-invariant.md`; controls: `python3 calculation/bands/complementary-piston/five-return/quotient_mod11.py`.
