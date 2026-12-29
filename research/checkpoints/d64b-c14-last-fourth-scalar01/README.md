# Last c14 branch: checked fourth-coordinate scalar restrictions

## Exact result

This folder preserves one successful standalone Lean 4.19.0 compilation. It does not claim that the full original-Q adapter compiled or that P196 is resolved.

The source contains two private helpers and two public theorems:

- `phase46_prefix151516_fourth_lower_scalar`: for coefficients a,b,c,d at most18 and a carry k at most1, the four displayed closing46 scalar equations with target prefix15,15,16 imply that the next target coefficient z is at least8.
- `last_c14_fourth_chain_scalar`: if p>=8, p+kP<10, kP and kA are at most1, a=(p+1)%10+p+kP, b=(a+1)%10+3+(a+kA)/10, and b is4,5,or6, then p=9, kP=0, a=9, b=4, and kA=1.

These are necessary arithmetic implications. The actual original-Q lifting is separate and unfinished. The source gives every hypothesis and all four first-theorem equations exactly; no finite sample is substituted for a theorem.

## Observed verification

The exact source is [C14LastFourthScalarDiagnostic01.lean.txt](C14LastFourthScalarDiagnostic01.lean.txt), Git blob `42f65ad79e23e49fa19542b65c06d109cfe79c7b`, SHA-256 `5a4235deaf143f163abb8a9bec8b47c933ca60997a088b5255be759a85888c53`,5025 bytes.

[The result](result.json) records one compiler invocation, return code0, no wall timeout, and9.64694010300002 seconds. [The log](compiler.log) contains all five completion markers and both public endpoint axiom audits. The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.

[The plan](plan.json), [invocation](invoked.json), and [toolchain installation result](toolchain_installation_result.json) retain the exact original command, pinned compiler identity,8GiB address-space limit,1200CPU seconds,1200wall seconds, and one compiler thread. To reproduce the source, copy its bytes to a filename ending in `.lean` and run that recorded Lean4.19 command with the paths adjusted consistently and the same limits. The saved invocation is evidence of the original run; publication does not repeat it.

## Relationship to the ongoing proof

The earlier c14 fourth-source scalar diagnostic is preserved at [the previous checkpoint](../d64b-c14-fourth-scalar-diagnostic01/README.md). The subsequent original-Q source17 canonical attempt failed during `fourteen_fourth_full_chain`; [the distinct proof repair](../d64b-source17-full-chain-repair01/README.md) preserves that failure and its unchanged theorem contract.

The [Root114 checkpoint](root114_checkpoint.json) is a frozen continuation record. Its source17-pending field predates the explicit failure recorded in the linked repair folder. Later immutable owner evidence takes precedence for run outcomes. P196 and unrestricted First228 existence remain unresolved. Ruling out one First228 template would not settle P196 without the required bridge.

This addition is archival research evidence. It changes no active Lean module, registry, verifier, or resource policy. Repository metadata checks do not imply a new canonical build or kernel replay.
