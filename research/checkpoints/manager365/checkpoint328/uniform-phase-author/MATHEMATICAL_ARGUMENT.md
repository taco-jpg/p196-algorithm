# SAME u17 / A6=15 variable-depth transport

Status: SOURCE_ONLY_UNCOMPILED. The selected source is
3adebf78f8b607654fe9d502e7ec8150b0519888. No Lean elaboration,
axiom-query execution, native process, provider replay, host call,
ref mutation, or finite-state enumeration was performed.

## Existing contract 和 new scope

The exact historical source d5d0f38bacd751bf54667c0addaba97ffbaf5519
was fetched whole. Its FlatNineAt body is reused literally. Its
two_ten_transport theorem starts with U=2, V=4, Q=10 和 outgoing
ordinary U/V carries0/0. The selected 710678 parent supplies
U7=12, V7=4, Q7=10 和 outgoing ordinary carries1/0. The old theorem
cannot be instantiated by substituting these unequal premises.

The new public TenCarryPhaseAt uses two finite labels m,n, each≤1.
They equal the actual outgoing ordinary U/V carries. All reflected
ports are actual carry applications at the actual width W.

| m | n | U | V | Q |
|---|---|---|---|---|
|0|0|2|4|10|
|0|1|7|14|10|
|1|0|12|4|10|
|1|1|17|14|10|

The defining formula is U=2+10m+5n, V=4+10n, Q=10.
Reflected outgoing U/V are0/1; outgoing ordinary Q 和 reflected Q
at the current coefficient are both1. Complete FlatNineAt includes
H=P=G=9, the actual nextColumns G coefficient, 和 all H/P/G cuts.

## Automatic next column

For the true growing Q→H cell at j=i+1, the preceding Q=10
supplies ordinary inlet1 和 reflected previous inlet1. The true
H/P nongrowing cells have inlets ordinary0/reflected1.

The reflected H/P recurrences force H≥9 和 P≥9. The growing Q cell,
with Q≤18, gives H≤10. H=10 would emit P≤1, a contradiction.
Thus H=P=G=9, with outgoing H/P cuts0/1. The Q value is exactly8
or17; its ordinary/reflected current ports are0/0 or1/1.

The U/V maps use the inherited true inlets m/0 和 n/1. Their
reflected recurrences give U≤9 和 V≥9. The Q alternatives force
outgoing ordinary V=1 和 V≥13, hence outgoing ordinary U=0.

If Q=8:
  V+n=14,
  U+(m+n+1)/2=7,
  reflected U next=(m+n)%2,
  reflected V next=n.
If Q=17:
  V=18,
  U+m=9,
  reflected U next=m,
  reflected V next+n=1.

The retained SourceGuard 和 existing nine_band_step turn the
computed G=9 into the full next NineBandAt. Existing coupled
suppliers provide GrowingCoupledNineAt. The existing center theorem
excludes both true-center forms P=2j+1 和 P=2j+2.

## Genuine two-step renewal

At j=i+2, the preceding middle column has ordinary U/V inlets0/1.
Its actual reflected U/V inlets are the values just derived.

The theorem does not assume renewal. It proves the implication from
the exact coefficient equation Q(j)=10. The V nongrowing cell then
forces reflected V next=1, V=4+10n', ordinary V next=n'. The U cell
forces reflected U next=0, U=2+10m'+5n', ordinary U next=m'. Here m'
和 n' are precisely the actual reflected U/V inlets at j.

The growing Q cell, with the two retained preceding8/17 cases, gives
H=9; the true H/P cells give P=G=9 和 all flat cuts. SourceGuard
propagation supplies the full band. Therefore:
  preceding8:  (m,n) -> ((m+n)%2,n);
  preceding17: (m,n) -> (m,1-n).

The return proof explicitly rewrites i+1+1=j=i+2 in all middle ports
before matching the next actual cell. It never treats these applied
carry terms as independent quantities.

If the supplied nine band continues but Q(j)≠10, the true H/P cells
give H in{9,14,17}. The true Q cell gives the complete departure
domain {1,6,9,15,18}. Both predecessor8 和 predecessor17 are kept.
This is a necessary domain, not a claim that every entry is realizable
after each middle phase; additional phase-specific restrictions are not
asserted by that domain statement.

## Arbitrary-length trace to the supplied exit

ten_phase_to_existing_exit receives one actual growing context,
the two full U/V nongrowing maps, one phase at i, 和 the already
supplied low exit j with its entire preceding band. It returns the
same starting phase 和 a TenPhaseExitData record.

A private bounded Nat-induction proof chooses the least positive count with
  i+2*count≤j 和 Q(i+2*count)≠10.
This is a phase-departure index, not a new first low exit or return.

Existence uses the actual supplied low exit. If every even-offset
coefficient through floor((j-i)/2) were10, induction with the exact
renewal theorem would reach a phase at that last even offset.
The exit would be either that phase coefficient or its automatically
flat-nine successor. Both have G=9, contradicting the supplied G≤4.

Every earlier even offset retains its actual phase, its full middle
state, 和 the exact transition to the next phase. The final cut is:
  (1) the unchanged low exit j; or
  (2) an earlier unchanged nine-band coefficient in{1,6,9,15,18}.
Both boundary cases are explicit. If the first case holds for the
actual start7 和 supplied j=3+k, then k=4+2*count. This is an exact
parity correlation, not a constant upper bound on k.

## SAME-parent application 和 intrinsic room

seventeen_fifteen_variable_transport has the literal same17
arguments as710678: L,W,P,J,a,r,u,v,q,h,p,g,b,c,e,f,old.
Its first conclusion is the complete710678 endpoint type, unchanged.

Under q6=17,a6=15, the old full result is applied once. For the
same supplied k≥6 和 q7=10, its first disjunct supplies phase(1,0)
at7. The complete EightEntrySystem is extracted from old.1.1.1;
all physical widths, true maps, admissibility, terminal carries,
SourceGuard, earlier ancestors, 和 other parent conclusions remain.

Room is derived internally. P=W+1 和8<W place the true center
at floor(W/2), with P=2*floor(W/2)+1 or +2. If3+k exceeded that
center, the same before record would supply NineBandAt at the
forbidden center. Hence3+k≤W/2, so the supplied exit lies strictly
inside W. No new width, age, inlet, q7, or canonical hypothesis is
added to the public17-input endpoint.

## Exact residual

This increment strengthens only the retained Q7=10 family with a
composable variable-depth trace. It removes no entire A6=15 family.
The Q7=15/A7=0 family 和 Q7=15/A7=9 family remain literal in the
first conclusion, including the conditional Q9=1 survivor.

The five departure states are outside TenCarryPhaseAt. Their
actual H/P ordinary 和 reflected inlets differ; no theorem here
relabels them as Q=10 or returns them to this phase family.
The next closure obligation is a SAME-history transition for those
five departures using the earlier A/R/B/C/E/F relations or an
existing exact return contract. A carry-phase cycle alone is not
a complete physical word, actual196 occurrence, or counterexample.

## Core-tactic 和 minimum compatibility correction

Original710678 和444f remain immutable. A different source's strict4.19
log c7d0a542 reported an unknown tactic; Root authenticated that source
line as by_contra. This is not a compiler event for either owned source.
The selected710 successor75ed replaces nine positive-goal by_contra
uses by apply Classical.byContradiction followed by the original intro.
The selected child uses the same replacement at eight sites. The four
literal uses in accepted Foundation8a865, whose import is Std, are bound
in the exact correction recordc1be2a2d.

The intermediate childfc49 retained Nat.find. Independent source review
located that API in Mathlib rather than the authenticated Std closure.
Selected3ade instead proves bounded least-witness selection by Nat
induction. The exact three-span inverse1c147408 recoversfc49. All public
headers, definitions, audit assertions 和 inventories remain literal.
No Mathlib import or new axiom declaration was added. Other inherited
uncompiled modules are outside this bounded compatibility correction.
