# Complete three-run escape and ordinary-orbit density

**LEAN-VERIFIED.** REPORT_207 Theorems 207.1–207.2 and the three sharpness controls in 207.5.
At decimal width at least five, a complete profile with at most three maximal constant runs produces a palindrome or at least five runs within two ordinary additions.
The proof derives the maximal-run decomposition, covers all seven carry regimes and all positive boundary widths, and gives the exact one-step survivor iff.
The word theorem uses symmetry, coefficients at most eighteen, and a positive exterior; central parity is unnecessary.
Every positive palindrome-free ordinary orbit eventually has at least five profile runs in each three-state window.
Every length-N interval after width five contains at least `N/3` such states, with a literal duplicate-free enumeration of their actual times.
The unshifted count satisfies `N <= 3*count + C` for a fixed C, giving lower asymptotic density at least one third in rational tolerance form.
Consequently no such orbit can eventually remain within three runs.
The exact terminating examples 47770, 1990 and 158 certify the two-step and width-five sharpness controls and isolated-even-profile possibility.
No optimality of the density constant, long-band-only exclusion, separated-return obstruction, or decimal Lychrel instance is claimed.
Lean: `lean/P196/DigitCarry/Centres/ThreeRun/`; registry: `lean/registry.d/digit-carry/centres/three-run/ThreeRun.json`; details: `reports/obstructions/constant-runs/three-run-escape-and-orbit-density.md`.
