# RefinedPhysical scalar isolation repair

Status: paired source published; independent review 和 native verification pending.

## Original observed failure

The exact original run51839752268 accepted FourthColumnPhysical 和 FourthPairPhysical through six strict stages. Its third-module compile then reported `INTERNAL PANIC: out of memory` after164.867989112 seconds with an8GiB address-space ceiling. The original record contains no declaration-level hotspot. The pending refined module produced no object. The two accepted modules must be reused from their original source/object records.

## Concrete proof change

The former public proof contained25 `omega` sites while its local context held concrete `iterPairs` rows, widths, admissibility, clock equations, several carry families 和 the full fifth-column history. This repair removes all25 `omega` sites from that public proof. Eight private declarations take only scalar `Nat` values 和 explicit scalar hypotheses; their proof contexts cannot contain the physical row functions or recursively defined histories. The public proof invokes these certificates, rewrites already established equalities, or applies exact order-transitivity lemmas.

This is a structural change in arithmetic proof construction. No native memory profile or declaration timing was acquired, so it does not establish that those sites caused the original failure or that the repair meets the existing resource ceiling.

## Mathematical preservation

The original thirteen-pair provider is called once with all eight original arguments. The initial2/6 和4/8 branches still return directly. The same alignment call supplies the third-coordinate history. The same physical fifth provider supplies widths, binary carries 和 the actual fifth-row equations. The two impossible fifth systems remain the same accepted imported calls with identical complete argument lists.

The scalar replacements are exact old subgoals:

- `scalar_lt_six_cases` isolates the finite index split for the existing six-row clock restriction.
- `bounded_quotient`, `eighteen_residue` 和 `sixteen_residue` are verbatim bodies from the independently reviewed pending Forward18 source. They normalize the existing row1/row3 expressions without accessing the physical context.
- `scalar_initial_nine_cut_zero` uses the same actual first third-coordinate equation to exclude the binary upper-cut value1.
- `scalar_endpoint_four_cuts` derives `(B2,B4,B5)=(0,1,0)` from `4=2+4B2+2B4+B5` 和 `B5≤1`.
- `scalar_endpoint_seven_cuts` derives `(B2,B4,B5)=(1,0,1)` from `7=2+4B2+2B4+B5` 和 the actual binary bounds on B4/B5.
- `scalar_terminal_fourth_cut_zero` receives the same actual `X8=14+B7`, `X9=X8%10+(X8+B8)%10`, binary B7/B8 和 terminal X9≤9. The two quotient-one identities yield `X9=8+2B7+B8`, forcing B7=0.

After either cut profile, X3/X4/X5 are obtained by rewriting the already accepted trace equations. The final X8=14 is obtained by rewriting B7=0. Four index/width obligations use `Nat.le_trans` or `Nat.lt_of_lt_of_le`, whose Lean4.19 signature was read from the official source. All actual row/carry equations passed to the final imported exclusions remain unchanged.

## Exact preserved interfaces

The public raw type remains898 bytes, with the original eight arguments 和 unchanged eleven-pair conclusion. The entire1532-byte imported audit is exact. Imports, options, axiom-print command, all five existing private row helpers 和 all six complete accepted-provider applications are byte-identical. No resource setting, caller premise, source axiom, native command or workflow is altered.

`SOURCE_DELTA.json` retains all16 exact positional patches 和 their complete inverse. `AUTHOR_CHECKS.json` records81 executed static checks; this is author validation, not an independent review or native proof. Source/audit full readbacks matched paired commit `f30f665bc2e5576fc42be41f5469a274b513c481`. No original artifact was acquired, no terminal job log was fetched again, 和 no accepted theorem was replayed.
