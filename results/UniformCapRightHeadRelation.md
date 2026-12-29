# Exact coupled right-cap head relations

For bulk `u`, carry `c`, digit `d`, source head `x`, next head `y`, and actual inward carry `b`, set `a=(x+b)/10`.
Every accepted cap obeys `(if m then 2*d else y)=(x+c)%10+(if H then (u+a)%10 else (x+b)%10)`.
Here `H` records high-left length one and `m` records target-left length one in the canonical frame.
When `H=false`, actual acceptance also forces `a=c`.
The shifted advancing scalar case is equivalent to `x=u ∨ x+9=u ∨ x=u+9`, with `x≠9`.

`P196.UniformCapGluing.HeadRelation` preserves the checked coupled-window proof using canonical `N76UniformCapGluing` definitions. Its four endpoints compile, undergo official kernel replay, and use only permitted standard Lean axioms.
The `Caps228` wrapper covers every phase, including the exact phase227-to-phase0 return, with nonempty adjacent rows.

These necessary constraints establish neither a cap witness nor an entire-domain exclusion or P196 verdict.
