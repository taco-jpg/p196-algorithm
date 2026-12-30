# Uniform right-cap head pins

The exact accepted right-cap equations force the first cap coefficient and its actual inward carry to match the adjacent reset bulk whenever the original high-left pad is empty and the target-left pad has length one.

These are phases 7, 15, 37, 45, 53, and 75 modulo 76: eighteen phases in the full 228-step cap return.
The proof uses the first three coupled raw-window equalities and actual normalization carries. There is no fixed-width assumption or independently chosen carry.

`P196.UniformCapGluing.HeadPin` adapts the previously checked head-pin proof to the canonical `N76UniformCapGluing` definitions and `Caps228` interface, avoiding duplicate gluing modules.
The source compiles and undergoes official kernel replay; its four audited endpoints use only the standard Lean axioms permitted by the repository.

This is a necessary construction constraint. No returning cap, `First228` witness, decimal Lychrel instance, or exclusion of an entire cap domain is claimed.
