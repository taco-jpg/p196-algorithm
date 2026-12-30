# Exact saturated-center returns
Label: LEAN-VERIFIED.
Source: REPORT_219 Section4, all three stated mathematical results.
Actual canonical carries derive B+R=B_next+10^K*c_K, including full overflow.
A zero-center prefix has at most10^K-1-B_0 transitions; a nine-center prefix has at mostB_0.
With at least two central positions, the saturated digit cannot switch.
Actual propagation and quantitative width growth exclude infinitely many bounded-gap returns to either class.
Fixed-period bounded-end-block templates are excluded with intermediate phases unrestricted.
No assumed prefix recurrence, output width, all-time center hypothesis or supplied width divergence.
Scope excludes multiple growing bands, nonsaturated centers, unbounded end blocks and unbounded return gaps.
Lean: lean/P196/Periodic/ReturnConstraints/SaturatedReturn/ (5 modules,32 registered endpoints).
Registry: lean/registry.d/periodic/return-constraints/saturated-return/SaturatedReturn.json.
Proof map and validation: reports/obstructions/finite-centres/saturated-prefix-and-bounded-gap-returns.md.
