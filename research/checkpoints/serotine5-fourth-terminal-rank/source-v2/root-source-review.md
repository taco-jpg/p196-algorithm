# Root semantic review — source-v2

Status: PASS FOR SOURCE/API SHAPE; UNCOMPILED.

The reviewed SavedCore source has SHA256 75761ae2967768e7a8e24c00d985cdc705073b2cf5b1b3059db6db2d94d122fd, Git blob a4ec7182eed3780d91729441672ee52511a27f5d. Root read the exact unified diff 和 the original ProjectedFourthUpTo definition.

Only u(s) at s<T occurs in the projected edge conjunct. The bounds 和 guards contain no u. Therefore both checked_* endpoints need only the finite hypothesis:
    forall s, s<T -> d.u s=uniform s.

The corrected proof destructures the original projected witnesses into v,k,hbounds,hedges,hguards. It returns the same v/k, the original hbounds 和 hguards, then rewrites each original hedge using hu s hs. No witness replacement, weakened guard, changed terminal bound, or parity substitution is introduced.

Both endpoint names 和 conclusions remain unchanged. The other three module sources remain byte-identical to source-v1. No redundant congruence theorem was added.

The separate FiniteCore metadata delta matches actual run 51650321813 target 41, source 3ecca9ca, receipt 7ef08fc1 和 object 27400fb8. This records existing acceptance without another replay or intake.

This review does not establish Lean acceptance of any of the four new terminal-composition modules. Their actual strict compilation, same-object replay 和 imported axiom audits remain pending. Source-v1 remains preserved in its original checkpoint.
