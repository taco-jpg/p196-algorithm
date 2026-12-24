# Researcher61: original First228 closing inverse for18,16

Status: **UNCOMPILED SOURCE ONLY.** No Lean compiler, replay, imported audit,
or native gate was invoked by this subagent. No accepted theorem is claimed.
No original three-cell temporal model or prior search was repeated.

## Exact mathematical target

All statements use the original literal `Accept` relation, actual finite
words and actual reverse-tail carries. Four coherent closing edges72..75
into `[18,16] ++ T` necessarily force these prefixes:

| Physical row | Necessary prefix |
| --- | --- |
|75|`[6,9,8] ++ C`, with `exitCarry C.reverse 0 = 0`|
|74|`[1,8,0] ++ B` or `[10,8,0] ++ B`|
|73|respectively `[10,3,10] ++ A` with reverse-tail carry0, or `[14,13,9] ++ A` with reverse-tail carry1|

The remaining target tail is retained exactly as
`T = aligned C 0 0 ++ [4 + exitCarry C 0]`.

The alternative phase74 suffix17,9 is eliminated using the existing
`N228ClosingPair1814.preimage73` and `.phase72_forbidden`. The alternative17,0
has unique scalar predecessor10,8,0, which the new phase72 scalar lemma
excludes. This is a necessary history, not a sufficient physical
realization or a full cap exclusion.

For the third-zero target `[18,16,0] ++ T`, the stronger draft forces:

| Physical row | Necessary prefix |
| --- | --- |
|75|`[6,9,8,0] ++ C`, reverse carry after fourth0|
|74|`[10,8,0,0] ++ B`|
|73|`[14,13,9,9] ++ A`, reverse carry after fourth1|

The other phase73 branch has reverse-tail carry0, whereas emitting a zero
at its fourth cell forces coefficient9 and the following reverse carry1.
Their quotient equation is inconsistent. This sharper result is in
`ThirdZero.lean.txt` and also remains uncompiled.

## Source organization and dependency reuse

Install snapshots under `P196/N228ClosingPair1816/` only in an isolated
verification workspace. Order: `Scalar`, `Core`, then `First228` and
`ThirdZero`. Four modules expose16 named endpoints with axiom print
commands. There is no `sorry`, `admit`, custom axiom or `native_decide`.

`Scalar` contains the new local scalar identities. `Core` imports the
existing1814 Core and reuses its exclusion rather than duplicating the old
proof. Its small private source/prefix helper expansions reproduce a
private API that is not externally accessible; these are not credited as
new results. `First228.first228_closing_record` composes through every
independent root76*k and keeps the actual227-to-0 edge for k=0.

The exact referenced original sources are recorded in `dependencies.json`.
No source/object acceptance is inferred from local presence alone. The
parent owns dependency recovery and the serialized native gate.

## Computation and verification boundary

After deriving the scalar cases by arithmetic, one small standalone Python
control evaluated all19^3*2 bounded scalar tuples for frames72/73/74.
The exact outcomes are saved in `scalar_controls.json`; the equivalent
executed heredoc is preserved as `scalar_controls.py` for recovery. This
is not the old three-cell temporal graph, a cap search, or a Lean proof.

The control found ten scalar tuples for phase74 output6,9,8, one guarded
phase73 tuple for target(head1/10,17,0), two for target(head1/10,8,0), and
zero phase72 tuples for output10,8,0. The separate phase72 precursor
controls found16 tuples for10,3,10 and16 for14,13,9; these are retained
data, not further Lean endpoints.

The first strict Lean gate has not run. Elaborator or tactic errors,
including potential list-normalization repairs, must be resolved during
that gate; no diagnostic is invented. Existing source snapshots and
hashes should be preserved before repairs. All files remain outside the
active build and must not be reported as accepted until compilation,
same-object replay and imported audits actually succeed.

## Scope and novelty check

Targeted source inspection found no dedicated1816 module or complete
1816 inverse theorem in the inspected D64B restored tree. Arbitrary
occurrences of18,16 in unrelated finite data tables are not treated as
duplicates. Parent handles current issue/Serotine ownership. Existing
head18 minimum-width and second-coefficient restrictions are reused; they
are not new results here.
