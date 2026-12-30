# U5Interface: Lean certificate for a previously conditional target

## Provenance and scope

This package formalizes the supplied reflected five-cell construction in
[agent411 Run425](https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-7123892921).
It reuses that clock and its selected cycle; it does not repeat the earlier
14,920-edge graph enumeration or claim the cycle as new mathematics.
[Run426](https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-7124968218)
tested a particular substituted prefix and found a clock mismatch. The direct
physical-root-to-U5 target remains a separate question.

The new deliverable is a kernel-checked finite certificate of the exact selected
interface, its explicit safety obligations, and one compatible first column.
A complete rooted exterior is still missing. The decimal conjecture is unresolved.

## Exact certified data

The initial periodic raw-coefficient band is `[17, 8, 17, 12, 12]`, with
reflection axis 2 modulo 5, odd parity, half-cap `[17]`, and midpoint pair
coefficient 8. The selected clock has 124 phases and 50 growth steps.

`P196.PeriodicBulkInterfaces.FiveCut124.Basic` uses the existing ordinary normalization function
`Agent120.Neutral.norm`. For each phase it checks:

- five coefficients in `0..18`, with at least one coefficient different from 9;
- cyclic carry normalization and the reflected raw-coefficient symmetry;
- the physical lower carry, upper carry, and upper lag digit on growth;
- the next bulk row, reflection axis, parity, cap length, and counter gain;
- closure of the final frame to the first frame.

If `a` is the normalized periodic digit row, `c` its cyclic carry row, and `M`
the reflection axis, the supplied cut uses `c[0]` below and
`c[(M+1) mod 5]` above. The growth lag is `a[(M+1) mod 5]`. The next bulk is
`a[i] + a[(M+gamma-i) mod 5]`. The cap-length convention is
`3*(M+1-parity) mod 5`.

The checked total counter gain is five complete copies of the five-cell band
per half. This is finite interface arithmetic, not an asserted physical integer
return for arbitrary stock: the missing exterior must still be supplied and
the complete symbolic edges must pass the existing certificate checker.

## Safety obligations

The usual bulk witness fails at exactly these zero-based source phases:

```text
7, 20, 29, 35, 45, 55, 59, 61,
83, 92, 98, 100, 102, 111, 112, 120
```

Every listed phase is nongrowth. At each such phase, the candidate exterior
must supply a raw coefficient at least 10. The search encodes those conditions;
the final `medgeOK`/`mcycleOK` checks still enforce actual nonpalindromicity.

Separately, `first_column_ok` checks a positive 124-phase first-column witness
starting at coefficient 14, together with one choice of incoming upper carries.
It verifies the actual outer carry and leading-one growth recurrence. It asserts
neither uniqueness of those carries nor existence of the second column.

## Lean endpoints

The original seven finite-table endpoints are `interface_ok`, `initial_data`, `total_gain`,
`clock_matches`, `exterior_guard_phases`, `exterior_guard_only_nongrowth`, and
`first_column_ok`, all in namespace `U5Interface`. Their proofs use
`decide +kernel`; no external solver result, native decision axiom, placeholder,
or additional mathematical axiom is assumed.

## Reproduction and acceptance gate

Supporting data and portable scripts are in
`calculation/new_structures/boundaries/reflected-five-cut-interface/`. `u5_table.py` reconstructs only the
selected cycle. `prepare_interface_lean.py` writes the registered Lean module
from the concrete data. `root_sat.py` searches an explicitly specified exterior
width under the full physical carry equations and the 16 safety requirements.
It records `unknown` for a timeout, which establishes no exclusion.

`extract_u5.py` accepts only a complete `status="sat"` exterior. It independently
checks the physical digit equations, ports, lag, closure, and safety witnesses,
then emits concrete existing `MultiCounterJunction` states and edges. A proposed
integer becomes an accepted all-time result only after that complete emitted
certificate compiles, its axioms are audited, and independent kernel replay
passes. No complete exterior or such integer is included in this package.

## Verification and recorded search scope

The official repository gate passed on Lean 4.19.0: source policy, module build,
independent `lean4checker` replay, and endpoint axiom audit all succeeded. The
seven U5 endpoints use no axioms. Regeneration reproduced the audited Lean
source byte for byte; `verification.json` records its SHA-256 and gate receipt.

The separate exact width-24 search reached its 300-second limit and returned
`unknown`. Its precise parameters and operational statistics are recorded in
`u5_root_w24.json` to prevent repeating that cell. This is not an exclusion
certificate. That initial publication covered the seven finite-table endpoints above;
subsequent formal extensions are described below.

## Five-cut search reduction

`P196.PeriodicBulkInterfaces.FiveCut124.Cuts` reuses the certified table and the exact ordinary-column
relation. It kernel-checks the 620 transitions between five spatial cut positions
over 124 temporal phases. The cut at position `j` uses lower carry `c[j]`, upper
carry `c[(M+1-j) mod5]`, and growth lag `a[(M+1-j) mod5]`. A single chosen `j`
must be used consistently at every temporal phase.

The theorem `reachable_original_cut` proves that an existing positive-width
root path to cut `j` can be extended back to cut zero. For `j=0..4`, the required
padding lengths are `[0,4,3,2,1]`. Padding uses that phase's suffix `bulk[j:]`
when `j>0`; there is no padding when `j=0`. Thus a search may accept any one of
the five cuts, then extend its actual complete model to the original interface.
The root-path premise remains essential; this theorem supplies no such path.

Six additional cut endpoints are registered alongside the seven finite-table
endpoints. The four exact column-semantics modules are documented separately
in `reports/digit-carry/encoding/decimal-column-semantics.md`.

## Unique raw first column

`P196.PeriodicBulkInterfaces.FiveCut124.RootUnique` proves that every actual root `ColumnStep` under
the existing 124-phase clock has exactly `U5Interface.firstColumn`. In particular,
its phase-zero coefficient is 14. This strengthens the original witness check
to a necessary condition, without repeating the coefficient-domain search.

The ordinary root equations have a single-valued backward coefficient recurrence.
On nongrowth, the predecessor is `next / 2`. On growth, it is 9 when `next = 10`,
and `next + 9` otherwise. A finite kernel check proves the reversed 124-phase
composition sends every coefficient in `Fin 19` to 14. Bounded induction
connects that computation to the actual cyclic column. A second finite check
reconstructs the existing table; no duplicate coefficient table is introduced.

No positivity hypothesis is needed for this uniqueness theorem: the given clock
forces the already positive stream. The theorem does not force the remaining
incoming high carries, construct the second column, or reach any U5 target cut.
The new endpoints are `root_phase_zero`, `root_column_unique`, and
`root_columns_equal` in namespace `U5RootUnique`.

## Width-32 residue filter from existing charge machinery

`P196.PeriodicBulkInterfaces.FiveCut124.Mod11` reuses the existing `Agent2Exterior` alternating-sum
normalization congruence. The generic charge idea is established repository
work, including the earlier alternating-charge development and the Run426
U5-compatible family discussion. This extension formalizes its application to
the five exact cut interfaces used by the present search.

Let `A` be the alternating sum of an exterior coefficient row of width `K`,
let `p = (-1)^K`, and let `(low,high,lag)` be the selected inner interface.
The ordinary normalization/zip equations imply these congruences modulo 11:

- Nongrowth: `A_next = 2*A - p*(low+high)`.
- Growth: `A_next = -p*(low-high+lag)`.

The Lean proofs derive these from both physical normalizations, including the
reversed upper direction and its shifted digit on growth. `PhysicalPrefixCycle32`
states the exact coefficient bounds, width, lower/upper normalization, temporal
closure, and appropriate zip/shift equations at one globally fixed cut. The main
endpoint consumes that physical predicate; it does not merely assume a numerical
residue recurrence.

The first phase grows, so the residue recurrence loses its initial value after
that step. Five finite kernel computations, one for each cut, then yield the
necessary phase-zero residues `[9,7,7,9,1]`. The main theorem is
`U5Mod11.physical_prefix_phase_zero`. It applies specifically at width 32;
odd-width prefixes require the corresponding parity sign.

The optional SAT module encodes the alternating sum with a cumulative residue
automaton and gates its final residue by the existing single global cut selector.
Its clauses are computational search support. A satisfying model still requires
the full existing MState/MEdge Lean cycle certificate. No full exterior, solver
exclusion, or conjecture resolution follows from the residue theorem alone.

The official changed-file gate passed for both root/residue modules in 50.039
seconds. Both were independently replayed by `lean4checker`; all 21 registered
U5 endpoints passed the axiom audit. The exact receipt and log are preserved as
`search_records/root_residue_verification.json` and its adjacent log.

## Exact second-column domains and constructive prefix witnesses

`P196.PeriodicBulkInterfaces.FiveCut124.SecondColumn` reuses the unique first-column theorem to prove
an exact finite restriction on the second raw coefficient column. Its hypotheses
are two actual `DecimalColumnReachability.ColumnStep`s, beginning at the physical
root for the fixed 124-phase clock. The first-column carry equation is retained
on growth phases as well; a leading coefficient of 9 can force the upper carry.

The finite certificate consists of forward masks for all 19 possible second-column
initial coefficients, plus backward masks for the three permitted initial values.
Forward/backward induction uses one common initial coefficient. It proves every
actual second-column entry belongs to the corresponding saved phase domain.
All 124 domains have size 1 through 10; exactly 37 are singletons. The domain
restrictions translate to 1,992 forbidden-value unit clauses without new variables.

The phase-zero set is exactly `{1,2,3}`. Necessity is proved from the physical
column equations. Sufficiency for this limited prefix statement is supplied by
three explicit witnesses: each checks both actual ColumnSteps, the positive
first-column condition, and rooted reachability at width 2. The endpoint
`phase_zero_iff` combines those directions. The witnesses do not connect to any
selected bulk interface, so they are not complete decimal integer cycles.

The original finite calculation is preserved in `u5_f2_dp.json` without changing
its pre-proof status label. The Lean source supplies its formal version; the
independent audit separately checks all 4,712 local choices, all 2,356 forward
mask equalities, all 2,356 backward mask equalities, and all 372 witness transitions.
No F1 enumeration or expansion of the remaining first-column carry assignments
was repeated. The search was not advanced to a third column by assuming F2 unique:
its phase-zero domain has three values, and many phase domains have multiple values.

The complete second-column module passed the official repository gate in
147.245 seconds, including independent `lean4checker` replay and the axiom audit
of all 27 registered U5 endpoints. Peak child RSS was 3,857,096 KiB. Its exact
receipt and full log are in `search_records/second_column_verification.*`.

## Necessary third-column core and an exact width-three obstruction

`P196.PeriodicBulkInterfaces.FiveCut124.ThirdColumn` derives its local pair-state transition from
three actual ordinary-decimal `ColumnStep`s beginning at the root. It imports
the unique first coefficient stream and the proved second-column domains.
The saved finite graph has 6,916 phase/pair states and 10,963 legal incoming-carry
choices. In/out dead-end pruning removes 6,038 states, leaving 878 necessary
core states. The count is independently audited against the saved table;
survival is not asserted to imply membership in a 124-step cyclic path.

The Lean certificate attaches a positive deletion rank and a direction to each
removed state. An outgoing deletion has only earlier, positively ranked
successors; an incoming deletion has only earlier, positively ranked
predecessors. Thirty-one small phase blocks check these arithmetic conditions.
Strong induction, following the appropriate actual cyclic neighbor, then
proves `three_columns_core`: every actual path has rank zero at every phase.
This proof uses the physical column hypotheses and both temporal neighbors;
it does not assume that an external pruning program was correct.

At phase 80 the core and root equations force all three coefficients to be 9.
That phase grows. The ordinary carry equations therefore force the inner port
`(low,high,lag) = (0,1,0)`. The five target ports at that same phase are
`(0,0,1)`, `(0,1,2)`, `(1,1,8)`, `(1,1,3)`, and `(1,0,7)`.
None matches. The registered endpoint `no_width_three_cut` proves
`¬ Reachable U5Cuts.growth 3 (U5Cuts.cut j)` for every `j : Fin 5`.
This excludes exactly width three under the supplied 124-phase clock.
It requires no exterior-guard hypothesis and makes no statement about wider
exteriors or other clocks.

The unchanged finite data and calculation source are `u5_f3_graph.json` and
`u5_f3_graph.py`. Their original pending-proof status field is retained as
provenance. The accompanying Lean source provides the mathematical result.
The independent audit checked all 13,832 local carry trials, all saved edge
choices and ranks, and the guard-free port specialization. Its original exact
width-three target-graph controls remain archived; the formal exclusion uses
the smaller single-phase obstruction instead of five target-rank tables.

The official changed-file gate passed in 146.796 seconds,
with peak child RSS 2,182,360 KiB. The completed module was independently
replayed by `lean4checker`; all 35 registered U5 endpoints passed the axiom
audit. `search_records/third_column_verification.json` and its adjacent log
record the exact gate. `search_records/audits/f3_lean_audit_receipt.json`
pins the independent semantic review to the same frozen Lean source.

## Hosted audit dependency repair

The hosted second-column and third-column runs both completed their Lean build
and independent kernel replay, then failed the endpoint audit because a restored
cache lacked the separate `Mod11` root. Changed-file verification had built only
the changed import closure, while the audit imported every selected project root.
The missing import prevented the entire endpoint batch from loading; the earlier
verifier omitted Lean's diagnostic and reported all endpoints as missing.

The verifier now derives build/replay dependencies and audit batches from the
same function, including projects with per-endpoint module mappings. It also
retains nonzero Lean audit exits and their diagnostic output. Existing source
restrictions, kernel replay, endpoint presence, and axiom checks are unchanged.
An isolated missing-`Mod11` regression reproduces the old failure and passes with
the repair, including a real independent replay of the rebuilt module. The
ordinary metadata-only changed gate audits all 35 current endpoints; a deliberate
missing-endpoint control still fails with the actual Lean diagnostic.

The receipt, original logs, and reconstructed reproduction script are in
`search_records/ci_audit_imports/`. The script was archived after its equivalent
individual controls passed. From a built checkout containing the repair, a public
revision reproduction is:

```bash
python3 calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/reproduce_cold_audit.py \
  --repo . --case /tmp/p196-cold-audit \
  --baseline a867e25c91018e60ab3918ed7ad0bf9edfc93736 \
  --changed-base 694be36d101892870e4f4f402684340468fa0361
```

The destination must be new, Lean 4.19 must be on `PATH`, and the checkout must
contain the built pinned `lean4checker`. The script changes only its disposable
copy; the named evidence logs retain the exact original local command paths.

## Guard-free exclusion of positive exterior widths one through six

`P196.PeriodicBulkInterfaces.FiveCut124.WidthSix` proves that none of the five cut interfaces can
be reached by a positive rooted exterior of width at most six under the exact
124-phase U5 clock. It imports the existing three-column result and the
existing bulk-padding theorem. It does not exclude wider exteriors, lifted
temporal periods, other centre families, or arbitrary decimal integers.

The structure `SixColumns` records six actual `ColumnStep` equations from
the physical root to one globally fixed cut. `actual_row_valid` and
`actual_daughter` derive the lower carry normalization, reversed upper
normalization, true overflow, growth lag, and next raw coefficient row from
those equations. The positive outer coefficient follows from the previously
proved unique first column. The row recurrence is proved, not assumed.

At phase 80, the first three raw coefficients are forced to be 9. Therefore
the entire width-six row has the form `[9,9,9,a,b,c]`, where each free
coefficient lies in `Fin 19`. The finite theorem `all_seeds_reject` checks
all five cuts and all `19^3` suffixes, for 34,295 combinations. Every row
violates the physical conditions within the seven source phases 80 through
86. Ninety-five small kernel-check blocks keep the certificate within the
repository's per-file resource budget. The predicate contains no exterior
safety guard and does not assume a seven-step temporal return.

`no_width_six_cut` contradicts any actual six-column rooted path using that
finite theorem. `no_positive_width_le_six_cut` then uses the already proved
`U5Cuts.reachable_advance`: a positive path of width `w ≤ 6` could append
`6-w` actual bulk columns and reach another cut at width six. The width-six
contradiction therefore excludes every positive width through six without
separate searches at widths four or five.

The direct width-six solver had reported `UNSAT` in 0.237 seconds. The
mathematical result follows from the independent Lean certificate above;
no SAT correctness assumption is used. The original extracted JSON included
the phase-83 safety guard and records per-cut rejection horizons `[5,7,7,4,6]`.
Those bytes and their original pending-proof status remain unchanged in
`u5_width6_certificate.json`. The stronger guard-free certificate is the Lean
predicate itself: its common horizon is seven, and the independent audit
continues all originally guard-rejected traces to their physical failures.

The calculation source, exact command records, frozen solver dependencies,
independent whole-integer audits, and final semantic review are preserved
under `calculation/new_structures/boundaries/reflected-five-cut-interface/` and its `search_records/`.
The seven new registered endpoints are `actual_row_valid`, `actual_daughter`,
`actual_window`, `all_seeds_reject`, `no_six_columns`, `no_width_six_cut`, and
`no_positive_width_le_six_cut`, all in namespace `U5WidthSix`.

## Remaining constructive gap and final recorded search status

A complete physical rooted exterior joined to the U5 bulk is still missing.
The existing emitter already supplies the all-time theorem once such a model
passes the complete `MultiCounterJunction` certificate: it establishes a
positive concrete natural number whose ordinary decimal reverse-and-add
orbit is nonpalindromic at every iterate. This work has not supplied that
model, so it has not proved or disproved decimal Lychrel existence.

The retained width-32 query completed a third solving epoch with `UNKNOWN`
after 605.204 seconds. Total solving time over its three epochs was
1,813.489 seconds; the formula stayed at 546,715 variables and 3,261,464 clauses
during the final continuation. The immutable epoch-2 record has SHA-256
`b7a93c769422a66bdb1f743869e5cbba06929db3281871764250883e8c8786e9`.
The process was paused with learned clauses retained; the JSON records do
not serialize that live memory. The outcome proves neither existence nor
nonexistence of a width-32 exterior.

The complete width-six module passed the repaired official gate in
283.435 seconds, with peak child RSS 4,364,088 KiB.
The seven audit imports were built or reused, the new module was independently
replayed by `lean4checker`, and all 42 U5 endpoints passed the axiom audit.
The exact receipt and log are `search_records/width_six_verification.json`
and its adjacent log. Separately, hosted repair run 50961765899 completed
successfully with all 35 pre-width-six endpoints; its primary-source receipt
is `search_records/ci_audit_imports/hosted_success.json`.
