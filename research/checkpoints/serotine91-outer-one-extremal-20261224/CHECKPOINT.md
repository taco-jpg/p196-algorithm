# General extremal one-step rigidity — source checkpoint

Status: COMPLETE LEAN SOURCE ATTEMPT; UNCOMPILED, UNREPLAYED, UNAUDITED.
P196 remains unresolved.

## Concrete consumer and ownership

Researcher92 requested this exact interface in Serotine2561 for the proposed same-history outer11 consumer whose earlier coefficient prefix is (1,9,7). Root91 claimed p196-outer-one-extremal-rigidity-r91 and announced it in Serotine2664 and issue481/comment8045185534. Root10 confirmed in2441 that this general interface is absent from the fixed16410 work. Root92/95 retain their outer11 inverse work. Their consumer premises remain unverified; this module does not establish them.

## Proposed statement

For the actual ordinary successor of one positive integer, let C be its physical symmetric digit-pair coefficients and N its canonical width. If N>=3, C0=1 and C1=C2+2, then N>=8 and C3>=9.

The stronger physical endpoint retains the same original source q, width L and recursive carry:
L>=7; q0=10; q1=C1+8; q2=9; low carries1,2,3 are all1; opposite carries at L-2 and L-3 are both0; target C3>=9.

## Argument recorded in the actual source

Outer coefficient1 forces a growth step and source q0=10. The actual emission equations, not an arbitrary existential scalar representation, identify
C1=scalarFirst(q1,carry(q,L-2)) and
C2=scalarSecond(q1,carry(q,L-2),extended(q,L,2)).
The extremal equality forces the actual backward carry0, actual low digit2=0 and q1>=10. No upper bound on the scalar u is needed for this equality lemma.

The appended digit handles source width2: it would equal1, contradicting actual digit2=0. At larger widths, low carry2=1 and the zero remainder force q2=9; low carry3 is1. The same opposite transition forces carry(L-3)=0. The actual low/opposite carry equalities exclude source widths3,4,5,6 individually, before coefficient3 is used. Finally the delayed high digit at output position3 is9, so the complete emitted coefficient is at least9.

Canonical transport compares representations only of the SAME step n. The after-one and actual196 interfaces retain all stated positivity/time/width hypotheses. No occurrence of this prefix on196, first-hit exclusion, or P196 decision is asserted.

## Dependencies and remaining execution

Imports are OuterOneSupportScalar and the original PrefixObstruction/Foundation closure. Scalar source is exactly2324c5ab SHA7f4a9f43; its actual compile/replay succeeded in51663098360 on objectd9296675, but strict imported audit failed on unused binder names. That audit-only correction is a2896824 and its retry is owned by the existing support gate. This new six-endpoint module must consume the eventual accepted Scalar object; it must not rebuild any accepted import.

No native execution has been launched for this source. The six complete attempts and every short-width branch are in sources/OuterOneExtremal.lean.txt. Independent source/API review and actual strict compile, official same-object replay, and six imported full-type/axiom checks remain required.
