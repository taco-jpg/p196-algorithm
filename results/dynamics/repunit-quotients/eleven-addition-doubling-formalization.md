# PaperX07Renewal

**LEAN-VERIFIED.** For every even `h >= 42`, an explicit guarded source `(10^h-1)*q`, with `0<q<10^h` and `q%9=2`, exits on its first addition and reaches `17039*(10^(2*h)-1)` after exactly eleven ordinary decimal reverse-and-add steps; every term through the endpoint is nonpalindromic and the endpoint satisfies the doubled guard.
This formalizes the full all-width doubling existence claim of [AgentY13X07Renewal](../../../reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md), Sections 2–3, using its constructive `u` zeroes / `v` / `u` zeroes count lists.
All ten coefficient-row transitions are separately proved for every finite X/Y block string, with symbolic terminal digits and value; no bounded block-word search is a premise.
Sections 4–7 are separately mapped to [PaperX07Rigidity](universal-three-addition-rigidity.md), [PaperX07NextExit](next-exit-after-shortest-return.md) and [PaperX07Predecessors](actual-predecessor-restrictions.md). [PaperX07PalindromicSources](palindromic-count-source-construction.md) covers arbitrary palindromic count lists. Indefinite repetition remains open.
Lean: `lean/P196/Dynamics/RepunitQuotients/Renewal/{Pump,Table,Terminal,Grammar,Source,Renewal}.lean`.
Main endpoint: `PaperX07Renewal.guarded_eleven_addition_doubling`.
Registry: `lean/registry.d/dynamics/repunit-quotients/renewal/RepunitQuotientElevenStepDoubling.json`. [Scope and proof map](../../../reports/dynamics/repunit-quotients/eleven-addition-doubling-formalization.md).
