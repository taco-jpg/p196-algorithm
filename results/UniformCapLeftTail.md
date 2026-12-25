# Necessary left-cap tail constraints

Canonical source already published in [issue476 comment8019463158](https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8019463158).
For the synthetic source `P ++ [x,u,u]`, `P` has arbitrary finite length and `u` is a six-cycle coefficient.
Under the explicit shifted frame conditions, complete `Accept` forces `x%9=u%9`, `x!=9`, and independence of the outgoing low carry from either binary incoming carry.
Under the explicit unshifted frame conditions, the actual outgoing low carry is `u/10`.
The incoming carry at `x` is the actual `exitCarry P f.lowIn`; no freely selected carry is substituted.
The unchanged source passed a new isolated Lean4.19.0 compile and official kernel replay because the earlier machine receipt could not be recovered.
All four public endpoints use only `propext` and `Quot.sound`.
No table-phase adapter, cap witness, exclusion, `First228` witness, or196 conclusion is asserted.
