# Research by subject

Research notes, saved source packages, computations, and original verification records are grouped by their mathematical subject. Start with the [current project state](../docs/CURRENT_STATE.md) for the status of the original conjecture and the [verification guide](../docs/VERIFICATION.md) for the acceptance requirements.

## Subject directories

| Subject | Research and evidence |
| --- | --- |
| Stationary automata | [Stationary triple graphs](automata/stationary-triple/) |
| Actual-196 folded automata | [Searches, finite obstructions, and reproduction evidence](automata/actual196-folded-dfa/README.md) |
| Closed safe DFA and folded-word guards | [Arithmetic-guard source history](automata/closed-safe-dfa/arithmetic-guard/), [folded-transducer research](automata/folded-transducer/), and [canonical folded-transducer modules](../lean/P196/Automata/FoldedTransducer/) |
| Carry-switch cofinal profiles | [Canonical carry-switch modules](../lean/P196/DigitCarry/RunDynamics/CarrySwitch/) and their explicit recurrence hypotheses |
| Finite predecessor coverage | [Canonical finite-family modules](../lean/P196/Dynamics/Predecessors/FiniteFamilies/) and their explicit indexing and coverage hypotheses |
| W20/T240 boundaries | [Column constraints, charges, and assembly](boundaries/w20-t240/) |
| Uniform caps | [Cap interfaces and recovery records](boundaries/uniform-caps/) |
| Uniform left boundaries | [Left228 constructions and reviews](boundaries/uniform-left228/) |
| Spatial boundaries | [Three684 source and assembly packages](boundaries/spatial-three684/) |
| Periodic caps | [Structural repairs and spatial integration](boundaries/periodic-caps/) |
| Finite certificate evidence | [Native22 saved-action evidence](certificates/native22/) |
| Prefix certificate review | [Prefix-chain audit](certificates/prefix-chain-audit/) |
| Carry histories | [History010](digit-carry/history010/) and [nongrowth](digit-carry/nongrowth/) |
| Finite returns | [T72/J24 numerical bridge](dynamics/finite-return/t72-j24-numerical-bridge/) |
| Obstructions | [Eight-bulk records](obstructions/eight-bulk/) |
| The orbit of 196 | [First-hit records](orbit196/first-hit/) and [overflow-B records](orbit196/overflow-b/) |
| Nongrowth windows | [Source histories and verification boundaries](orbit196/nongrowth-windows/source-history/README.md) |
| Periodic returns | [Cap-return construction](periodic/cap-returns/) |
| Prefix dynamics | [Forward invariants, cycle structure, and delay witnesses](prefixes/), with the [research overview](prefixes/sprint-overview.md) |

The corresponding active formalizations are in the [Lean subject tree](../lean/README.md). Mathematical write-ups are in [reports](../reports/README.md), and executable computations are in [calculation](../calculation/README.md).

## Current conditional formalization groups

Three current registry groups connect these subjects to 33 canonical modules. Their contracts keep the following hypotheses and limits explicit:

- [OriginalFoldedWordStockReplacement](../lean/registry.d/automata/folded-transducer/homogeneous-intervals/OriginalFoldedWordStockReplacement.json) contains 15 modules and 157 endpoints for folded-word arithmetic guards, transducer paths, growing-collar and constant-label stock transfers, accepted DFA cuts, all-label pumping, same-row homogeneous replacement and bounded deletion. Closed-DFA, admissibility, acceptance, cut-state equality, reserve, exterior, true-centre and terminal premises remain required. A shorter accepted Ready word retains anchored stock; this does not identify it on the actual trajectory or establish recurrence, eventual safety, stock extinction or P196.
- [CarrySwitchCofinalProfiles](../lean/registry.d/digit-carry/run-dynamics/carry-switch/CarrySwitchCofinalProfiles.json) contains 17 modules and 99 endpoints for finite carry-switch balance, original-row transport and conditional cofinal profiles. Admissible recurrence, an eventual low-switch bound, downward cofinal families, simultaneous reserves and same-row witnesses remain required. Catalogue finiteness supplies no effective dynamical successor, maximal predecessor, rank inequality, cycle or P196 decision.
- [FiniteIndexedPredecessorCoverage](../lean/registry.d/dynamics/predecessors/finite-families/FiniteIndexedPredecessorCoverage.json) contains one module and 10 endpoints. For an injectively indexed finite family and a deterministic map, complete predecessor coverage gives a permutation, outgoing closure, family injectivity and a positive period bounded by the family size. Empty-family point statements are vacuous. The result supplies no missing physical predecessor map, actual-orbit coverage or profile-rank assertion.

Current canonical compilation, fresh same-object official replay, public-type checks and axiom audits remain pending under the [current active verification requirements](../docs/VERIFICATION.md#current-active-verification). Original source-specific outcomes and older publication intervals keep their own identities and scopes. The historical sections below are unchanged; these navigation links confer no current native acceptance.

## Reading saved packages

Read each package's own status, assumptions, and evidence before using its conclusions. A source draft, a failed run, a finite computation, and an accepted theorem retain their distinct meanings after relocation.

Files explicitly marked historical in the migration records retain their original bytes and provenance. Their internal paths and hashes refer to the original input snapshot. Moving such a file does not establish that its code compiles in the current tree or that its claims have passed current verification. Current compilation, replay, and axiom checks are separate requirements.

The [checkpoint migration record](../docs/audit/migrations/research-checkpoints.json) records the exact old and new paths, Git blobs, modes, and package provenance. The [prefix research migration record](../docs/audit/migrations/prefix-research.json) records the former sprint and numerical-return material, including which files remain historical and which received live path repairs.

## Archived packages from concurrent publications

The following subject packages incorporate 1,037 original files from the exact upstream snapshot recorded in the [intake ledger](../docs/audit/concurrent_archive_intake.json). Twenty-one already have exact canonical counterparts; the other original files are physically placed beside the relevant research. Navigation-only README derivatives retain complete original sidecars.

| Subject package | Scope and status boundary |
| --- | --- |
| [actual196 exact cell joins](automata/actual196-folded-dfa/source-history/exact-cell-joins/) | Exact arithmetic compatibility of selected folded rows and terminal-cell traces, using the existing DFA terminal-saturation framework. A failed learner is not an actual196 counterexample. All-time consistent-conflict exclusion remains open. The five-label theorem is not a DFA-state lower bound. |
| [actual196 exact cell joins handoff](automata/actual196-folded-dfa/source-history/exact-cell-joins/width-growth-even-blocks-handoff/) | ExactJoin continuation through CarryWindow and actual width growth. Preserve checked/ versus pending/. DigitLabels failed, FalseLabels is uncompiled; exploratory witnesses do not establish a complete classification. |
| [actual196 mask population](orbit196/first-hit/global-frontier/source-history/mask-population/) | Whole-word overflow-mask populations and carry-count rejection for both residual overflow alternatives. NumericDefect and EvenSupport remain drafts. The population test proves neither a palindrome nor reachability from196 by itself. |
| [canonical alternating 121](digit-carry/alternating-sums/source-history/mod-121-and-1331/) | Signed carries, exact finite-window residues and scalar feasibility/induction limitations. Preserve root/pending/handoff/continuation-r627 chronology. Later checked repairs supersede only exact earlier drafts; the conjecture remains undecided. |
| [decimal fam5 inverse](orbit196/nongrowth-windows/source-history/decimal-55-even-gap-inverse/) | Necessary predecessor-machine and carry/residue constraints for55*(10^(2*r+2)+1), linked to residual-five work. Necessary membership is not orbit reachability. Preserve all seven evidence stages and the unverified after-seventh FamSyntax/FamTarget/FamClass. |
| [direct196 global overflow carry](orbit196/first-hit/global-frontier/source-history/overflow-carry/) | Common nongrowing-parent overflow structure for both A and B frontier alternatives, plus variable-seed inverse tests. Not a B-only exclusion or fixed-seed reachability proof. Preserve attempts, stop-evidence, pending-stop and the explicit local-only object/log qualification. |
| [direct196 overflow binary code](orbit196/first-hit/global-frontier/source-history/overflow-binary-codes/) | Complete physical binary carry codes for the preceding nongrowing row, including decoder, mask and run structure. Profile/code equivalence is not196-orbit membership. Preserve pending snapshots separately from later checked BinaryRuns. |
| [folded mixed guard](automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/mixed-word-guards/) | Direct continuation of the existing mixed-word subject. SHORT.md and WEIGHT.md resolve only MixedShort/MixedWeight; MixedStrict stays a draft. No positive full DFA certificate. |
| [ordinary temporal carry](digit-carry/temporal-carry/source-history/ordinary-decimal-orbit/) | Exact two-step/multi-step reverse-carry identities, with distinct actual196 overflow-rejection applications. Keep generic arithmetic versus actual-orbit assumptions separate. Physical and Probe remain unverified. |
| [physical width 196](automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/physical-row-width/) | Direct continuation through variable-state windows and safety-threshold sharpness. All11 new variable/ and safety-sharpness/ files are expressly unverified. The earlier five-module scope stays historical; abstract routes are not actual trajectories. |
| [forward invariant census](prefixes/forward-invariant-census/) | Exact existing canonical census and generator subject. All21 original regular blobs already match typed canonical counterparts. Preserve original-path attribution, including the renamed generator, without new native credit. |

The pending alternating-residue proposals that the package explicitly marks superseded stay historical. Current unresolved obligations are recorded in the [authoritative formalization backlog](../docs/OPEN_PROBLEMS.md#pending-archived-formalizations-and-scope-boundaries), without transferring original verification to a changed module identity.

## Adding work

Place new work under its mathematical subject. Name active files and directories for the result, construction, computation, or evidence they contain. Record authors, original runs, dates, and review history in the accompanying metadata. Keep a saved package's sources, manifests, logs, and original claim status together, and preserve failed or superseded evidence when adding a correction.

## Further archived research from the second intake

The fixed interval `126967e788dd32598dbf63c6974dee38640b2a04` to `150879adbd4c6903b98dae269e22161458c384e8` adds 1,446 original paths in the 19 subjects below. Original filenames, attributions, failures, superseded versions, and conditional claim status remain available through the [second intake ledger](../docs/audit/concurrent_archive_intake_second.json). The [reproduction guide](../docs/reproduction/ARCHIVED_RESEARCH.md) uses detached original worktrees for historical command paths; current pending obligations are in the [authoritative backlog](../docs/OPEN_PROBLEMS.md#second-archival-intake-pending-formalizations-and-scope-boundaries).

| Subject archive | Scope and current unresolved boundary |
| --- | --- |
| [Digit-sum records and first hits](orbit196/first-hit/digit-sum-records/) | The recorded mass-gap/first-hit equivalence and finite windows retain their original hypotheses. Complete the interrupted OrbitCover work and the universal actual-source coverage obligation. Finite windows alone do not close the all-time question. |
| [Typed CNF decoding](automata/actual196-folded-dfa/typed-cnf-decoding/) | The recorded decoder and generator results remain conditional on their model, LRAT, and feasibility inputs. Resolve the failed ImageBits and uncompiled ImageWalk stages. Preserve ForwardPath's peer-only custody qualification and close the handoff's missing evidence before assigning it further verification credit. |
| [Hit phase and physical width](digit-carry/carry-profiles/hit-phase-and-width/) | The physical head-return conclusion retains its width-budget and palindrome premises. HeadBudget, Plateau, and Actual remain pending. The recorded time-two, width-gain-one, head-18, and second-column 0-or-9 conclusion does not supply those premises on every later actual row. |
| [High-tail sixth-column ports](orbit196/nongrowth-windows/high-tail-sixth-column/) | The original HighTailSixth result keeps the exact maps, width greater than five, growth pattern 1,1,0, and low-carry and tail premises. Complete QPorts and QRank under those exact assumptions. No occurrence of the proposed configuration on the orbit of 196 is established here. |
| [Overflow parent mass](orbit196/first-palindrome/overflow-parent-mass/) | The current original ParentFilter supersedes its earlier draft and records the physical feasibility relation 2P = 20H + 9N. GrowingMass remains a draft. Preserve the distinction between general overflow and the narrower overflow-b case; the feasibility filter is not an actual-orbit reachability proof. |
| [Two-column prefix lifts](prefixes/cycle-anatomy/two-column-lift-obstructions/) | The original trace-specific results, including alternating_cut, retain their exact trace and provider scope. EndCut, MultiScan, ScanHistory, and ScanSlices remain pending. They do not supply a theorem for every prefix or every stage of the orbit of 196. |
| [Four-column 904 ancestry](orbit196/nongrowth-windows/four-column-904-ancestry/) | This entire package is a source-only candidate for a four-column rank argument. Neither source has a completed compile, official replay, and imported axiom-audit acceptance in this package. Do not count a checked 904 bound or a 909-arm exclusion. |
| [History 011 and second-column constraints](orbit196/nongrowth-windows/history-011-second-column/) | Keep the original 011 constraints, later TenNine elimination, first-hit-five family, and parent alternatives in their recorded order. GrowingTenParentOrbit remains uncompiled. The last Preimages stage lacks its complete audit JSON in the retained custody. Close those specific obligations without treating parent alternatives as actual-196 reachability. |
| [Width-five guard entry](automata/actual196-folded-dfa/width-five-tail-entry/) | The recorded checked tail-entry modules retain a conditional learner interface; WidthFiveSwitch was later checked even though its source is under pending/. ShortLow and ShortLowCert remain pending. No safe learner is supplied, and the width-five conflict is not removed by relocating these files. |
| [Seam-228 flat realization and eight-band gaps](boundaries/seam228/flat-realization-and-eight-band-gaps/) | The original finite-address, root-determination, trace, and fixed-band results retain their stated finite scope; earlier pending core copies stay superseded. The six right-edge source and audit files remain unverified. Complete that work before extending the finite results; no unrestricted seam exclusion is established. The 36 original .lean files are stored as literal .lean.in archives. |
| [Full parent recovery from nongrowing rows](digit-carry/nongrowth/full-parent-recovery/) | The original recovery results remain separate from the later GrowthList observation: nine audit outputs were recorded, while its object and complete stage logs remained local. Front and Guard remain uncompiled, and the handoff documents a Guard argument defect. Repair and verify that exact defect and recover any required missing custody before crediting a completed continuation. No all-time safety result follows. |
| [Odd overflow and middle bands](orbit196/first-palindrome/odd-overflow-middle/) | The original middle and earlier-row alternatives are necessary conditions under first-hit assumptions. The nine-file free-odd T240 continuation remains source-only. Its mixed-candidate.json is not a verified witness, and neither the main package nor this continuation establishes a hit or actual-orbit reachability. |
| [Future-carry rounding](digit-carry/temporal-carry/future-carry-rounding/) | The original Forward and Prefix results recover the successor under N >= 6L + 4; they do not recover the original digit split. The Half continuation remains source-only. Preserve the stated limits of partial readout and verify this continuation before extending the recovery claim. |
| [Interior overflow obstructions](orbit196/first-palindrome/overflow-interior-obstructions/) | The original checked result excludes exactly one interior nine under the full-profile and earlier-image premises. InteriorTransport, InteriorWide, and InteriorControl remain pending. Keep their assumptions separate and do not replace the exact-one exclusion with a general even-parity theorem. |
| [Complete-centre rotation](periodic/cap-returns/complete-centre-rotation/) | The original complete-cycle, physical-readback, splicing, and finite-bound results are conditional; no satisfying witness, completed search, or actual-196 entry is supplied. FixedProfile is compile-only, FixedLimit is incomplete, and Separate is uncompiled. Complete each required replay and audit separately; compilation alone does not close the cycle or entry obligations. |
| [Stationary fourth-column returns](automata/stationary-triple/fourth-column-return-ports/) | The original StationaryPort endpoints retain the uniform K+3 and window-margin requirements for their stated provider identities. The required trajectory supplier remains open, and StationaryPortPhysical is pending. Close the provider and physical hypotheses before using the return-port conclusions more broadly. |
| [Synchronized W20/T240 spatial profiles](boundaries/w20-t240/synchronized-spatial-profiles/) | Keep the earlier 29-module/108-audit record separate from the later two modules and five individual audits; no later aggregate rerun is asserted. Consistent was interrupted. Iteration, compactness, and actual entry remain open, and the one-step reduction retains its conditions. Preserve the cut and handoff records instead of merging the audit populations. |
| [Common exits and width delay](dynamics/finite-return/common-exit-width-delay/) | The original guarded I(k) return bounds retain their hypotheses. ExitPalindrome and ExitGuard were later checked despite their pending/ paths; Stability is superseded. ExitThird is compile-only, ExitEdge is uncompiled, and ExitGeometric is incomplete. Finish their exact remaining stages without turning the bounds t >= 25 and k + 36 <= 4t into an unconditional entry theorem. |
| [Seed-eighteen image extensions](automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/seed-eighteen-image/) | Add only the 57 extensions beside the 25 exact prior context files in the existing seed-eighteen-image subject. Noninjective pruning does not preserve an original N-state bound, and edited formal histories are not actual-196 trajectories. The Cover hypothesis is unproved, although Seed18Cover source and its historical checks exist. Cost, Loss, First, Mark, and Physical remain source-only. The latest Scan/Edit handoff retains command transcriptions without transferred objects; preserve that custody limit and the open controlled-history question. |

Seed18 extends the existing subject and preserves its 25 prior files; it does not create a second seed-eighteen-insertion root. The [free-odd continuation](orbit196/first-palindrome/odd-overflow-middle/free-odd/README.md) remains a nine-file package in its original parent subject, with secondary boundary navigation to the same files. N76's 36 original `.lean` files are inert `.lean.in` archives with literal bodies and preserved original module coordinates. Historical reproduction does not transfer verification to changed current identities or promote archived Lean into the active theorem set.

## Incoming images and width returns

The [incoming-images and width-returns subject](automata/actual196-folded-dfa/incoming-images-and-width-returns/README.md) preserves the complete 41-file package from original snapshot `72b7d1d4c83c3cc08d34b8b257ac35d5d54a450c`. It connects forced incoming-image obstructions and actual selected-parent recovery to conditional physical width-return families.

Historical checked source and reports are retained for IncomingAlias, LowSafety, BadImageTest, ExactSurviving and WidthReturn. Their 46 reported endpoints retain their individual assumptions and original verification identities. `pass_iff` does not supply a passing family or finite automaton. LocalWindows remains a failed compilation, while GrowthWindows and its universal actual-growing-row launch hypothesis remain unverified.

Use the [full-parent-recovery subject](digit-carry/nongrowth/full-parent-recovery/README.md) for related navigation, the [third-snapshot reproduction instructions](../docs/reproduction/ARCHIVED_RESEARCH.md#third-fixed-snapshot-incoming-images-and-width-returns) for exact original worktree/provider coordinates, and the [authoritative open obligations](../docs/OPEN_PROBLEMS.md#third-archival-intake-incoming-images-and-width-returns) for the remaining work. The [third intake ledger](../docs/audit/concurrent_archive_intake_third.json) records all paths and identities. All 17 Lean snapshots remain inert `.lean.in` files; the four encoded objects and all failed or interrupted attempts are preserved without current native admission.

## Fourth fixed archival intake

The fixed original snapshot `f1b4a71199e0b129f55063ba8f2d27b4df8ba6d6` is preserved by the [fourth intake ledger](../docs/audit/concurrent_archive_intake_fourth.json). New subject guides separate original scoped receipts, pending drafts, failed attempts and open obligations:

- [Anchored quotient coverage](automata/actual196-folded-dfa/anchored-quotient-coverage/README.md)
- [Current-mask quotients for actual 196](automata/actual196-folded-dfa/current-mask-quotients/README.md)
- [Decimal trailing-zero profiles](digit-carry/carry-profiles/trailing-zero-profile/README.md)
- [Earlier 010 carry restrictions](orbit196/nongrowth-windows/history-010-carry-restrictions/README.md)
- [Earlier 100 second-column restrictions](orbit196/nongrowth-windows/history-100-second-column/README.md)
- [Earlier 100 ten-sixteen-two profiles](orbit196/nongrowth-windows/history-100-ten-sixteen-two/README.md)
- [Earlier 100 upper-eighteen ancestry](orbit196/nongrowth-windows/history-100-upper-eighteen-ancestry/README.md)
- [Earlier 100 upper-eighteen five-edge restrictions](orbit196/nongrowth-windows/history-100-upper-eighteen-five-edge/README.md)
- [Relative guard certificates for actual 196](automata/actual196-folded-dfa/relative-guard-certificates/README.md)
- [Five-step full-gauge archive parts](boundaries/uniform-caps/five-step-full-gauge/README.md)
- [Period-72 splice preimages](boundaries/periodic-ports/period-72-splice-preimages/README.md)

The existing alternating-sum and full-parent-recovery subjects receive exact chronological archival additions. Use the [authoritative backlog](../docs/OPEN_PROBLEMS.md#fourth-archival-intake-quotients-carry-histories-and-archival-inputs) and [original-snapshot reproduction instructions](../docs/reproduction/ARCHIVED_RESEARCH.md#fourth-fixed-snapshot-quotients-carry-histories-and-archival-inputs). Original `.lean`, `.lean.in`, script and object bytes retain their own roles and are not added to the active registry by this intake.

## Fifth fixed archival intake

The [fifth intake ledger](../docs/audit/concurrent_archive_intake_fifth.json) retains the exact fixed snapshot 5be4e22a9ecc94a87535ce7be5c8fc768266fdb5, its 55 original packet groups and the complete old/current path correspondence. Current subject guides are:

- [Earlier growth histories and age restrictions](orbit196/nongrowth-windows/earlier-history-profiles/README.md)
- [Upper-eighteen families and predecessor restrictions](orbit196/nongrowth-windows/upper-eighteen-families/README.md)
- [Zero-orbit guards on the final automaton product](automata/zero-orbit-guards/README.md)
- [Terminal carry profiles at 57 and 61](boundaries/terminal-carry/terminal-57-and-61/README.md)

The [authoritative backlog](../docs/OPEN_PROBLEMS.md#fifth-archival-intake-earlier-histories-and-upper-eighteen-families) and [original-snapshot instructions](../docs/reproduction/ARCHIVED_RESEARCH.md#fifth-fixed-snapshot-earlier-histories-and-upper-eighteen-families) distinguish original scoped receipts, incomplete work, retained failures and new current validation. Frozen source and binary files are not added to the active registry.

## Eight-bulk inward carry and finite-rank history

The [inward alternating-carry archive](obstructions/eight-bulk/inward-alternating-carry/README.md) and [finite-rank family archive](obstructions/eight-bulk/finite-rank-parent-families/README.md) preserve the fixed Checkpoint12 source history, including failed attempts, repaired original runs, pending bridges and the withdrawn exclusion. These are literal historical research archives; no active Lean or current native admission is added.

## Original first-hit, scalar-return, and observer archives

The frozen original interval `d044830bb7f2f13ccb4d6e7464d893defe43b9ec` through `c5618937904040b9c93fa60519789bd2e1f90ee3` is preserved by five separate subject guides:

- [Original first-hit and terminal-carry history](orbit196/first-hit/terminal-carry/README.md)
- [Motif certificates and supplied scalar returns](automata/closed-safe-dfa/arithmetic-guard/motif-certificates/README.md)
- [Mod-eleven counts, H10 fibres, and Stage33 support](boundaries/uniform-caps/left-tail/mod-eleven-counts/README.md)
- [Full depth-two signature and collision history](boundaries/uniform-caps/left-tail/fixed-depth-two-base/README.md)
- [Vertical-stack literal transitions and prebadge causality](automata/closed-safe-dfa/vertical-stack-causality/README.md)

The guides distinguish supplied-return conditions, particular signature obstructions, source-only candidates, original verification outcomes, and shared custody controls. Their exact provenance retains original author and version identities. The placement adds no active Lean module, current original-owner grant, or new mathematical acceptance.

## Nonlocal carry, finite return, and stationary sign tapes

The frozen nonlocal-carry source group is separated into its mathematical subjects:

- [Nonlocal carry invariants and restricted endpoint alphabets](digit-carry/nonlocal-carry-invariants/README.md)
- [Two-step trailing-zero rank restoration](dynamics/finite-return/trailing-zero-rank-restoration/README.md)
- [Period-four interior after sixteen steps](dynamics/finite-return/period-four-sixteen-step/README.md)
- [Stationary sign tapes under adaptive growth calendars](digit-carry/growth-calendars/stationary-sign-tapes/README.md)
- [Strict palindrome-quotient cellular-automaton preimages](dynamics/common-futures/palindrome-quotients/strict-ca-preimages/README.md)

The guides preserve exact paper assumptions, five prepared standalone program paths, and the two separately cited immutable quotient papers. Finite checks, capped UNKNOWN outcomes, and paper arguments remain distinct from current formal verification.

## Signed-cap contact and asymmetric palindromic payloads

The [signed-cap and payload guide](digit-carry/scalar-rays/signed-pulses/asymmetric-cap-payloads/README.md) connects the exact original signed-channel overview, finite contact arguments, sparse binary-payload construction and unequal-time GF ancestors. It retains their separate physical guards and fixed-rank limitations, with four prepared standalone Node.js commands and exact original companion links. These source arguments and finite programs carry no new all-time recurrence or current Lean/kernel acceptance.

## Stock birth, contact, ancestry, and relay languages

The [stock/contact guide](digit-carry/stock-birth/README.md) connects fifteen related families: finite stock birth, centered and nonuniform contact, literal/extreme ancestry, independent-reserve chambers, and fixed-catalog relay languages. It preserves 41 original interval bodies plus five separately cited packets, with exact version metadata and current reference links. Nineteen prepared standalone commands retain the earlier discrepancy-bearing checker separately from its corrected version; two historical Lean environments remain unselected. These original reports and finite constructions carry no new recurrence or current kernel acceptance.

## Signed quotient corridors and finite relays

The [signed-quotient corridor guide](digit-carry/signed-quotient-corridors/README.md) connects signed three-lump reversal, normalized middle dynamics, finite ten- and twenty-one-clock physical relays, cap-product exclusions, and stationary-suffix obstructions. It preserves twelve original bodies with exact chronology, three existing antecedent links, and four prepared program paths including the projection-to-stdin dependency. All-time cap closure remains absent, reported finite bounds stay explicit, and the Mathlib arithmetic draft remains inactive and uncompiled.

## Conditional periodic exteriors and inverse-split renewal

The [forced F/G exterior guide](digit-carry/periodic-exteriors/forced-fg-period-eight/README.md) preserves the conditional eight-clock exterior argument, original periodic-stock results, and an exact detached-snapshot replay for its Python/import/generated-data pipeline. The [inverse-split renewal guide](digit-carry/periodic-stock/free-calendar/inverse-split-renewal/README.md) separates the corrected growth-alias and inverse-split searches from their superseded source/result versions. Fifteen original contents retain their exact chronology; capped cases and absent all-time witnesses stay explicit. Current commands are prepared but unexecuted, and no active Lean or registry scope changes.

## Motif verification history and P53 prefix counterdata

The [native27–37 continuation](automata/closed-safe-dfa/arithmetic-guard/motif-certificates/verification-history/README.md) preserves 1,629 exact original contents and 52 existing aliases with their full original version/status context. [The P53 reader guide](motif-certificates/nine-motif/p53-prefix-counterdata/README.md) separates saved width59 counterdata, the later original width53 source/type candidate and the still-qualified width70/cap obligations. Original controls remain historical; the one pinned fixed-data entry point is prepared and unrun. [The provenance index](../docs/audit/subject-preservation/original-d044-c561/motif-verification-history/INDEX.json) retains all exact source and origin-role boundaries.

## Original motif source families

The [motif source-family and repair-history guide](automata/closed-safe-dfa/arithmetic-guard/motif-certificates/source-packets-d044-c561.md) joins singleton-nine cap interfaces, six/twelve alias seams, stock-debt ledgers, uniform padding and exact original verification contexts. It preserves 1397 additional original bodies and 165 existing aliases with their complete version histories. Historical source/type outcomes remain distinct from current native acceptance.

## Remaining frozen-interval families

The [remaining subject-family collection](remaining-source-families-d044-c561.md) preserves the last 1,384 previously absent typed contents from the closed d044→c561 interval, with 190 selected current aliases and every original path/version. Its guides separate conditional mathematical statements, finite computations and historical source/control outcomes. Thirty-three current source/argument entrypoints and one supplied closure append are prepared but unrun. Later main intake and final original-owner verification remain separate.
