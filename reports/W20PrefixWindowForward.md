# Actual cap necessity of retained forward prefix domains

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source e3daa7fa3883510d57441a65b93c2f9e4057f73a. P196 remains unresolved.

The saved four-cell computation already recorded forward domain sizes
[106,66,26,39,13,20,17,31,12] at phases45..53, against backward sizes
[106,66,51,77,33,58,20,38,19]. This contribution formalizes their necessity for
the original capsB using accepted finite prefix lemmas; it adds no census.

For every accepted original cap with width>=4, every b in{0,80,160}, every s
from45 through53, the actual row (b+s) has its first profileWidth(s) coefficients
in forwardDomain(s). Actual rows 和 actual suffix carries remain independent.
The target's old backward-domain membership is an essential premise in each
successor check. All636 saved source/carry cases are ordinary Lean kernel
decisions, followed by induction through the eight actual partial edges.
The source-domain membership follows from the previous actual row.

PrefixWindowForwardTable supplies two Boolean consumers at width23 under
AssignmentAgrees, with coefficientId(t,j)=23*t+j. The actual t remains in every
ID. Binary/CNF serializer correctness is outside this statement.

## Exact computational control

Independent original-primitive replay matched all636 retained source/carry
cases. Snapshot control starts from the complete current06d4 profile closure
and, separately, the stronger closure including all240 fourth-inner tables
和 inner-only physical support. All four cases remove exactly48 values
in15 variables:36 direct X coefficients 和12 physical digits (6U,6V).
All four changed-coordinate lists are identical. The digit gains are:
U[b+49][2] loses1,3; V[b+49][2] loses2,4, for b=0,80,160.
A second forward pass adds0; re-enforcing prior inner operators adds0.
There is no new singleton, contradiction, cursor move, or native-query change.
The strongest root retains193957 candidate values; its cursor retains182853.
These are computational snapshot counts, not universal theorems about masks.

Complete saved inputs, code, arrays, deltas 和 receipt:
https://github.com/taco-jpg/p196-algorithm/tree/de902e559b4d63a4754cccf54a80b51b8fbf6e92/research/checkpoints/494839-forward-profile-control
Receipt SHA256:6a32dafd6c66e7a34a4b3b23c879314ab72a6095b92919cf5c3ea9c81f1a5557.
Archive SHA256:48f4f840557720abad2887e8cd8babe3f1cca532162c34e28570520c4b710a7d.

## Exact source 和 dependencies

Forward SHA256:7cc1176d0fabc81bfc671b90a2ac09800d837ae1b5faa8c94f809a397417a777.
Caps alias SHA256:e62378862d01e2cebc26ce0e2755ceb46a14cd5fe92c9046d5432ea64c72ed7f.
ForwardTable SHA256:bb12bf49bc5a953de1e1100f5f4204df10394c46861ee9fe0b71578aaede76eb.
Initial finite source3c80d653 passed run51541557496; no alternative finite proof
is substituted. Existing backward tables 和 both width shifts are retained.
The general paired-end support is already verified on main. Its snapshot gains
are all reproduced by inner-only physical conditioning; no outer-end or modulo11
benefit has been observed.

Actual source snapshots, primitive replay, original data 和 independent review:
research/checkpoints/494839-w20-prefix-forward.
No cap witness, original196 reachability, complete construction exclusion,
SAT/UNSAT result, or P196 decision is supplied.

<!-- w20-window-reconciliation:start -->

## Canonical reconciliation

Verification: LEAN-VERIFIED for the registered endpoints of this group. The accepted source cohort is `e3daa7fa3883510d57441a65b93c2f9e4057f73a`; its receipt and source manifest remain unchanged. Canonical reconciliation source `2769d8645037f2d0a459ef804a2adb72b68ef66d` against main `679f0fd3b83168d6055bae55d3933a1ebafd38e7` passed 21 selected builds, 78 endpoint audits, and official replay or exact accepted-key reuse for all 21 modules. This is a selected-module reconciliation; P196 remains unresolved.

[Canonical receipt](research/W20WindowReconciliation/verification.json) · [Source manifest](research/W20WindowReconciliation/source_manifest.json) · [Accepted cohorts](research/W20WindowReconciliation/cohorts.json) · [Cache binding](research/W20WindowReconciliation/cache-binding.json)

<!-- w20-window-reconciliation:end -->
