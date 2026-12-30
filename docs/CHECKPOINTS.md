# Checkpoints, history, and current state

The maintained starting point is [OPEN_PROBLEMS.md](../OPEN_PROBLEMS.md), supported by the [research overview](CURRENT_STATE.md), [family map](RESEARCH_GUIDE.md), exact result notes and Lean registry. **No complete decimal Lychrel certificate or decision of the 196 conjecture is recorded in this snapshot.** A checkpoint's use of “current”, “active”, “proved”, “missing”, or an agent assignment is interpreted at that checkpoint's date and exact scope.

The [checkpoint inventory](audit/checkpoint_inventory.tsv) enumerates checkpoint-named files, dated/status snapshots and final reports across the current tree. It records source labels without turning them into freshly verified outcomes. The [reference audit](REFERENCE_AUDIT.md) separately distinguishes working paths, archive members, historical Git references and unavailable original evidence.

## Reconciled status changes

| Historical statement | Evidence now present | Current interpretation |
| --- | --- | --- |
| The October certified-base list omits base 6 | [Base6HughesNeutralCycle](../results/Base6HughesNeutralCycle.md) and [Lean source](../lean/P196/Base6HughesNeutralCycle/Base6.lean) | Base 6 is a verified positive control; this supplies no decimal instance. |
| E1 requests a key-free rerun through period 32 | [EXTERIOR.md](../calculation/decimal_frontier/exterior_census/EXTERIOR.md), section 4, and [E1Skipped127NoGo](../results/E1Skipped127NoGo.md) | The rerun and skipped-key proof already exist. Capped cases remain separately identified. |
| E2 lists four dense clocks as uniformly open, followed by a historical three-word remainder | [UniformBandOpenCellsStatus](../results/UniformBandOpenCellsStatus.md), [OpenProblemsSync20261223](../reports/OpenProblemsSync20261223.md), [ReachDiskRounds6to8](../results/ReachDiskRounds6to8.md), [NeutralBandNoCapAllPeriods](../results/NeutralBandNoCapAllPeriods.md) | The later reconciliation supersedes the three-word list. Among the 54 capped words in the period-at-most-32 census, only `(01)^16` remains open for the stated 9-wire/uniform-band question, retaining premise (B). This is not a global exclusion for other clocks or template formats. |
| K1 status stops at small finite widths | [EdgeRelaxW9NoCentre](../results/EdgeRelaxW9NoCentre.md), [P11P12PeriodicLeftPartsNoCentre](../results/P11P12PeriodicLeftPartsNoCentre.md), [P8SccLatticesNoCentreAllPeriods](../results/P8SccLatticesNoCentreAllPeriods.md), [P8FixedPeriodCentresAnyDepth](../results/P8FixedPeriodCentresAnyDepth.md), [P8FixedCentrePeriods160to576](../results/P8FixedCentrePeriods160to576.md) | Later exclusions have distinct all-width, fixed-period and bounded-length scopes. K1 stays open outside them. |
| T12 focus omits later necessary size bounds | [T12CentreLen12SeamLen9](../results/T12CentreLen12SeamLen9.md) | Its exact fixed-J/C return requires centre length at least 13 and seam length at least 10. The exclusions are COMPUTED; cone independence is a PAPER PROOF. |
| An N76 width limit is treated as a found wider seam | [N76DeterministicSuccessor](../reports/N76DeterministicSuccessor.md), [N76SeamChainWidth17](../results/N76SeamChainWidth17.md) | The formal successor reduction and COMPUTED width-at-most-17 exclusion do not supply a wider cycle. |
| A multi-lap implication is read as a completed witness | [N228CycleLift](../reports/N228CycleLift.md), [N228LapRotation](../results/N228LapRotation.md) | Accepted original seam edges remain hypotheses. Scalar compatibility and lap rotation do not instantiate them. |
| A decimal-family result is read as a theorem about 196 | [N152SeedReachability](../results/boundaries/seam-period-152/seed-disjointness-from-orbit196.md) | The specified N152 family is formally disjoint from 196's orbit. Other families need their own reachability proof. |
| Earlier rec0 T160 guidance records a return target without its later formal orbit-separation result | [P8ReturnReachability](../reports/P8ReturnReachability.md) and [exact registry](../lean/registry.d/P8ReturnReachability.json) | Every seed satisfying the specified complete rec0 160-step raw return has an orbit disjoint from every iterate of 196. Decimal Lychrel existence in that returned-seed family remains open. A 240-step return is compatible with the necessary residue condition; neither a returning centre nor a connection to 196 is supplied. |
| The rec0 q11/T240 shield is recorded as paper/computational guidance | [P8SharpShield240](../reports/P8SharpShield240.md), [shield registry](../lean/registry.d/P8SharpShield240.json), and [finite-trace checker](../lean/P196/P8ReturnReachability/Check.lean) | The universal finite protection theorem is now formalized for every bounded finite centre, all reserves at least 11, and times through 240. The separate executable checker is sound and complete for its stated positive-time, positive-target-reserve, bounded symmetric protected raw-return predicate. Both retain the complete return obligation; no accepted centre or conclusion about 196 is supplied. |
| The V3 T72/J24 target is stated as a complete literal return | [V3NumericalReturn](../results/V3NumericalReturn.md), [exact Lean bridge](../lean/P196/V3NumericalReturn/Bridge.lean), and [research checkpoint](../research/4363-t72-numeric-return/CHECKPOINT.md) | Exact numerical equality and the complete literal return are now formally equivalent for the specified length-24 centre with coefficients at most 18. The established endpoint-length and bounded symmetric injectivity results supply the bridge. It neither finds a returning centre nor identifies a solver model with the original checker. |
| The initial W20 outer-head checkpoint lists a computed phase-25/26/27 defect branch and pending Lean adapters | [Historical checkpoint and source map](../research/checkpoints/494839-w20-outer-head/README.md), [W20ScalarT240 report](../reports/W20ScalarT240.md), and [exact registry](../lean/registry.d/W20ScalarT240.json) | The coupled physical-edge proof now excludes that defect branch separately in all three laps of the original W20/scalar-start8 mask1000 target. Only the stated head choices at phases 45/125/205 remain. The eight-profile relaxation remains COMPUTED; no complete cap, valid column deletion, unrestricted-centre classification or P196 verdict follows. |
| The three-column W20 recovery checkpoint records pending compilation and replay | [Current source map](../research/checkpoints/494839-w20-triple/README.md), [W20OuterTriple report](../reports/W20OuterTriple.md), and [exact registry](../lean/registry.d/W20OuterTriple.json) | The two canonical finite modules now verify eight explicit projected traces and the stated interface failures. The saved search counts remain computational, the generic physical-necessity adapter remains unformalized, and no trace is a full accepted cap. The separate [phase-charge snapshot](../research/checkpoints/494839-w20-charge/README.md) retains the original draft while linking the later verified [W20Charge package](../reports/W20Charge.md); its old pending status is historical. |

The original [October open-problem list](../OPEN_PROBLEMS.md#historical-task-list--2026-10-28) is preserved. [OpenProblemsSync20261223](../reports/OpenProblemsSync20261223.md) remains as the discrepancy report; its requested documentation repairs are now applied.

## Historical coordination documents

| Document | Role and reading rule |
| --- | --- |
| [FOCUS_SWARM.md](history/boundaries/rooted-w9-u3/regeneration-checkpoint-2026-10-29.md) | Rooted W9/U3 target, parity corrections and historical candidate comparisons. Its reconciliation adds later T12 bounds. Old ownership and issue-routing instructions are historical. |
| [GAP_MAP.md](history/research/decimal-lychrel-gap-map-2026-10-29.md) | October mechanism comparison. Bounds, priorities and missing-work claims belong to that date; consult later result notes. |
| [LEMMA_GRAPH.md](history/certificates/decimal-construction-dependencies.md) | Dependency graph for the historical target. Conditional arrows retain their hypotheses. |
| [CELL_LEDGER.md](history/boundaries/rooted-w9-u3/search-ledger-2026-10-29.md) | Reported search coverage with exact predicates. Its existing December correction closes AC21 ranks 4/16/28, but does not independently re-exhaust all reported rows. Later T12 bounds supersede narrow-centre/seam tasks. |
| [MORNING_REPORT_T.md](history/boundaries/rooted-w9-u3/checkpoint-2026-10-29-0659.md) | October 29 one-epoch safety and interface-gap summary. The suggested experiment is historical, not a new assignment. |
| [EPOCH_INVARIANTS.md](history/boundaries/rooted-w9-u3/carry-mass-constraints.md) | Scoped necessary conditions, without an accepted returning seam. |
| [CERT_SPEC_Q01.md](history/certificates/literal-return-clock-and-growth.md) | Conditional clock/length constraints; transfer to another fixture requires proof. |
| [LITERATURE_tools.md](history/automata/decimal-full-band-port-tools-2026-10-28.md) | Dated literature-to-method notes. Suggested applications are not new theorems. |
| [Published organization checkpoint](audit/ORGANIZATION_2026-12-23.md) | Receipt of the published organization pass at `c63dd067`, its publication-CI observation added by `2de0a982`, and the continuation published in `f0226331`. Each observation retains its own source revision and run scope; later recovered files and verification records are linked through the current entry points. |

Each now has a visible historical notice. Original mathematical arguments and reported failures remain in place. The former fixed-q T12 target is further excluded in the scoped [T12NoTemplateReturn result](../results/T12NoTemplateReturn.md); the earlier size bounds do not turn that excluded target into a current search assignment.

## Computational checkpoints

| Record | What it records | Limit |
| --- | --- | --- |
| Digit-state checksum | Identity of a stored state/archive at the recorded point | No all-time theorem or blanket validation of earlier steps |
| SAT model with replay | A witness for the exact encoded finite predicate | No unencoded original-checker assumptions or infinite return |
| UNSAT without a checked proof certificate | A reported finite outcome at the stated scope | No Lean theorem or broader exclusion |
| Timeout/state/memory cap | An unfinished decision of remaining states | No exhaustion or impossibility conclusion |
| Source hash/frozen manifest | Implementation bytes associated with an experiment | No independent mathematical soundness claim |
| Accepted open seam chain | Listed transitions through its last edge | No closing edge or repeatable cycle |

The X07 [December 21 checkpoint](../calculation/new_structures/X07RenewalSearch20261221/checkpoint.json) distinguishes scoped UNSAT cases, timeouts, finite bounds and necessary ancestry filters. Its [publication manifest](../calculation/new_structures/X07RenewalSearch20261221/publication_manifest.json) records published bytes. The [U5 search records](../calculation/new_structures/U5Interface/search_records) retain immutable source versions and unresolved wider searches. Historical absolute paths identify provenance; a portable mapping must point to matching retained bytes rather than a newer implementation.

## Recovered and unavailable original evidence

The [Sprint Agent 01 SCC log](../research/prefixes/forward-core/results/L8scc.log) was recovered from Git history and restored with its original blob identity. It remains historical COMPUTED evidence. The [history-search receipt](audit/missing_evidence_history.json) records its source commit and the exact remaining path searches.

Two literal references have no retained target in this checkout or its release ZIPs:

- The studio `results/r9/` directory in [FINAL_R9.md](../calculation/decimal_frontier/uniform_bands/round9/chain1/FINAL_R9.md). Sources are retained beside the report; the complete original run directory is absent.
- `results/exterior_vs_reach.json` in [EQUIV_R8.md](../calculation/decimal_frontier/uniform_bands/rounds6to8/design/EQUIV_R8.md).

Visible preservation notes identify these omissions, and [REFERENCE_DISPOSITIONS.json](REFERENCE_DISPOSITIONS.json) records their exact scopes. The original reports remain attributed historical claims. No replacement evidence is fabricated.

## U32 bounded reproduction and remaining controls

The [restored U32 entry point](../calculation/new_structures/U32/verify_p16_m4_48cycle.py) now runs the stated finite census and charge checks, including the independently implemented carry comparison. Its [recovery guide](../calculation/new_structures/U32/RECOVERY.md) and [execution receipt](../calculation/new_structures/U32/reproduction_receipt.json) distinguish surviving historical functions from newly added drivers and independent checks. The bounds are base 10, spatial period 4, epoch length 16 and clock `(01)^8`. The run covers 130,321 starting rows, checks 110 functional-graph cycles and matches all 16 primitive reflected three-cycles in the unchanged historical CSV, including their directed successors and cut charges.

This is COMPUTED evidence. It supplies no new Lean formalization or all-time Lychrel certificate. The general charge lemma remains the cited paper argument. The original 64 bigint controls are explicitly **not reproduced**: seed construction, digit splitting, boundary conventions and extraction rules are not fully specified. Their six historical CSV columns remain unchanged; neither the new finite census nor its receipt certifies those controls.

## N21 trace serialization repair

The N21 packet-train and ordered-scattering fixtures had valid numerical JSON rows followed by an unquoted PASS line. Each final line now has `record_type: summary` and an unchanged `message` string, making every line valid JSON. The two producers serialize the same final summary objects. Their shell runners use exact `diff` comparisons; no field-indexing consumer of these fixtures was found, and the numerical rows and producer mathematics are byte-identical.

The changed print expressions were executed in isolation and their output matched the updated final fixture lines exactly. All four sources parse correctly. The numerical experiments were not rerun for this formatting repair. To recover an original fixture, replace its final object with its decoded `message` plus a newline. To recover a producer, restore its final `print(message)` call; no other source line changed. These identities make the repair reversible:

| File | Original SHA-256 | Repaired SHA-256 |
| --- | --- | --- |
| [trace.jsonl](../calculation/new_structures/agent-N21/trace.jsonl) | `14de720750619b329185b965d1167ec7580f46b81dd44c45c620700b73c1a8c8` | `e275107524f2e4b7a93bac659c3960d2603357ae411e03b66f6f3e3b0304feb2` |
| [packet_train.py](../calculation/new_structures/agent-N21/packet_train.py) | `0ab19ca3130b07b0cde3fab852f6c401e748944b8946d615ccf2ca9a5ae36949` | `6ccd1f319200c327709f265c922231334ef200386573e83e75bb21fa1340de38` |
| [binary_trace.jsonl](../calculation/new_structures/agent-N21/binary_trace.jsonl) | `1f6882e4f993683f84cdd7a602ae05e28d1ed8bfbe27a27e3443994e22071446` | `8b0948b8d8fa9f479e4f7b0da7a8b06ae3e3dd77ce7086676931183820a9bd2c` |
| [binary_scattering.py](../calculation/new_structures/agent-N21/binary_scattering.py) | `f699549743734a800347dca66e871749ec48dc0a8b2cf0f918f81c2bfd5480c3` | `6300954c39397cde4c2fabee18ca6dbdf91d9f1d72ff535a65d86e1c1c9d27c0` |

## X11 replay syntax repair

Both X11 independent replay scripts had a missing outer closing parenthesis in their final `print(json.dumps(...))` call. One closing parenthesis was restored in each script. Arithmetic, cases and control flow are unchanged. The original syntax-only repair did not run the numerical replays; the subsequent published [computational repair receipt](audit/computational_repairs.json) records successful bounded executions of both repaired scripts. Those finite runs retain the scripts' stated case sets and do not supply an all-time return certificate. Each original source is recovered by removing that single inserted parenthesis.

| File | Original SHA-256 | Repaired SHA-256 |
| --- | --- | --- |
| [independent_replay.py](../calculation/new_structures/agent-X11/independent_replay.py) | `e867c4448ac3672d441b532ac84e3fe406fe9473ed7a806fae598b5fe64b9820` | `f2910b133e17c0f62c785de475f3050de523a2cc231ec07f4f8849109888f1fe` |
| [independent_replay_u_9_12_6.py](../calculation/new_structures/agent-X11/independent_replay_u_9_12_6.py) | `8bac83bd72c526a71f26b307b04e279bbb8fc2357e637831c964f1f1f219bdab` | `04417360da300ca986a2d3f2da7958a664550797d2d31f68956370394f6f4512` |

## Maintaining consistency

### Archived Lean verification

The [archive workflow](../.github/workflows/verify-archives.yml) and [tooling checks](audit/archive_ci_tooling.json) were added by the published `2de0a982` update. The `f0226331` continuation consolidates the maintained commands in the [current archive guide](ARCHIVE_VERIFICATION.md), with the [archived-source account](audit/ARCHIVED_LEAN.md) retaining the historical scopes. The tooling receipt records synthetic Lean fixtures, resource-control probes and package-plan checks. It explicitly does **not** certify compilation of the 34,867 historical Lean sources. The [first archive workflow run](https://github.com/taco-jpg/p196-algorithm/actions/runs/51508584956) is a separate execution attempt; its dated status is retained in the [GitHub reference ledger](GITHUB_REFERENCE_AUDIT.json). A started pilot, a successful synthetic fixture or a successful normal push run does not supply a complete archive receipt.

Only a successful aggregate for the exact current archive inputs, all 31 packages, all selected sources and all 62 registered final endpoints can establish full archived verification. A receipt covering only the 31 historically printed endpoints cannot certify that current contract. Compatible cached build progress still has to pass the current complete gate. Until a complete receipt exists, the retained [archived source audit](audit/archived_source_rules.json) and [expanded preflight](archive_verification_evidence.json) remain source-policy and dependency checks with their own original preparation scopes. Historical files outside the bundled archive keep their separately documented verification limits.

### Historical active-input identity

The [input manifest](audit/lean_input_manifest.json) retains the 6,558 files recorded at the earlier full-verification baseline. The `f0226331` continuation corrects the obsolete `SprintAgent04.note` in the active registry; its module, root and endpoint contract is unchanged. The original pre-registration note remains in the [sprint handoff](../research/prefixes/cycle-anatomy/REPORT.md). The strict historical comparison therefore reports a registry-byte difference. Preserve that difference and the original manifest rather than treating a metadata correction as a fresh compilation receipt. The [verification record](VERIFICATION.md) distinguishes this diagnostic from the newer verifier's full gate and its actual execution outcome.

### Source-bound W20 manifests

The [original W20 source manifest](../reports/research/W20ScalarT240/source_manifest.json) records the verified source revision `6fc94219c960aa020db5b655f49dc0790e2b6b50`. Its Tail entry remains 12,508 bytes with SHA-256 `97d1d0ab42c5da2eb9d5db46aafd2d27e537bcf9fec2d11d9ebab77838769bd2`; the [exact historical file](https://github.com/taco-jpg/p196-algorithm/blob/6fc94219c960aa020db5b655f49dc0790e2b6b50/lean/P196/W20ScalarT240/Tail.lean) has Git blob `d1f556283496050ee3320bef68fdb48ce3fdc45b`. Later public helper aliases change the current Tail bytes. Their [migration record](../reports/research/W20ScalarT240InnerColumns/source-migration.json) and [current verification receipt](../reports/research/W20ScalarT240InnerColumns/verification.json) describe that separate state.

The checkpoint checker labels an exact pinned-source match `verified-historical-git`, retaining the current digest alongside the historical digest. It does not overwrite an old manifest or count a historical byte check as current compilation. Missing history or mismatching historical bytes fails the gate. In a shallow checkout missing this object, obtain the exact source revision before checking:

```bash
git fetch --no-tags --depth=1 origin 6fc94219c960aa020db5b655f49dc0790e2b6b50
python3 tools/audit_checkpoints.py --check
```

The maintained organization CI validates each source manifest's full 40-character `verified_source_commit` and fetches only those pinned snapshots with `--no-tags --depth=1`. It does not require an unrestricted full-history checkout. The old manifest remains immutable; the current source and its affected importers retain their own build/replay obligations.

### W20 charge, support, and prefix snapshots

The [charge checkpoint](../research/checkpoints/494839-w20-charge/README.md), [reset reuse](../research/checkpoints/494839-w20-reset-reuse/README.md), [row support](../research/checkpoints/494839-w20-support/README.md), and [exceptional prefix](../research/checkpoints/494839-w20-prefix/README.md) retain their original incomplete/pending descriptions under explicit historical headings. Each now links its verified canonical counterpart and exact receipt. The older concrete phase-charge proof remains distinct from the later shared-reset consumer. The reset manifest's original-source digest resolves to that retained older text; neither source was reconstructed or discarded.

The Joint44 [source manifest](../reports/research/W20Joint44/source_manifest.json) binds six current source files. Its [precompile manifest](../reports/research/W20Joint44/precompile-manifest.json) preserves the original scratch source/input names and precompilation status. Both hashes now resolve to the retained [canonical certificate](../lean/P196/W20ScalarT240/Row239JointCertificate.lean) and [frozen input](../reports/research/W20Joint44/input-row239.json). The [generator](../reports/research/W20Joint44/build_certificate.py) was repaired only to read that retained input and require an explicit scratch output directory. Its emitted Lean bytes exactly matched the canonical certificate, SHA256 `5177da896be6fa9c81edad408af8f884367ae3035cb428922c4087939d3a8130`; this reproduction supplies no fresh compilation receipt or new search. [Reproduction commands](../reports/W20Row239Certificate.md#reproduce-the-retained-certificate-source) are maintained beside the result.

The original row239 certificate covers ten direct target exclusions. The [downstream extension](../reports/W20Row239Downstream.md) now formally proves the other seven under `capsB 23 rows = true` and the same frozen `DomainsFit` premise. This does not assert compatibility with a later search cursor. The [physical prefix adapter](../reports/W20PrefixPhysical.md) now supplies the necessary `partialEdgeB` projection, and the [saved-prefix application](../reports/W20SavedPrefixCap.md) excludes the eight saved concrete traces only at width at least five. Other traces, the eight head masks themselves, smaller widths, and cap existence remain outside that exclusion. Generic N228 path and normalization dependencies retain their original attribution; their reuse supplies no N228 accepted witness or P196 entry claim.

### PhaseMass isolated archive manifest

The [unchanged isolated manifest](../reports/research/W20ScalarT240PhaseMass/isolated-manifest.json) names seven files inside the original `phase-mass-verified.zip`, followed by the fingerprint of its separate mass dependency archive. These names are not checkout-relative paths. The gate reads both exact Git objects at the `source-review.json` original revision `4d4dd7f7a6b7310187c28fd19a79ecd81b584b27`; CI explicitly fetches that pinned revision before checking.

The 77,059-byte phase archive has SHA256 `d4d0d5b719a47bdca8de16d530061038ef106c63ace3d2fcc6f52cce1e3f1fc5`. All seven member hashes match, and the embedded manifest is byte-identical to the retained file. The separately pinned 3,430,281-byte dependency archive matches `base_closure_archive_sha256`; that key is treated as a fingerprint rather than a filename. The retained original source, isolated verification report, and runtime export also match their corresponding archive members. Missing Git history, a missing member, or a changed digest fails the gate; no archive code runs and no archive is copied into the active source tree.

The [PhaseMass report](../reports/W20ScalarT240PhaseMass.md) distinguishes this historical byte evidence, the rejected first canonical policy check, the accepted canonical theorem, and the computational runtime export. It does not claim the omitted optional all-nine-track finite theorem.

### Assembly controls and current theorem scope

The [Assembly checkpoint](../research/checkpoints/494839-w20-assembly/README.md) preserves five text copies identical to the canonical modules, the earlier fresh five-replay receipt, and the later canonical receipt. Earlier source review and computational-audit descriptions of pending compilation or an unfinished assembly remain historical. The present theorem supplies the conditional complete 240-step return with gain3 for every reserve at least one and ordinary all-time safety already at reserve1. It supplies neither an accepted cap nor a conclusion about the orbit of196.

The retained audit program uses an old absolute scratch input path. Its [tested replay recipe](../research/checkpoints/494839-w20-assembly/independent_audit/README.md#replay-the-retained-control) decodes the saved payloads and changes that path only in a temporary script copy. The original script, fixture, compressed payloads, source-value snapshot, and receipt remain byte-preserved. Replay reproduced every non-file field of the existing 1,920-edge/240-exterior audit; temporary paths and the adapted script's own hash are recorded separately by that replay. The four original source Git blobs were checked at the pinned `becb5246` revision. This validates access to the saved computational evidence and does not run a new cap-cycle search or a Lean build.

### Later cap and observation intake

The [F86 integration guide](../reports/F86UniformCapsIntegration.md) retains several distinct successful changed-only snapshots. Its future-tense merge instructions belong to those historical snapshots. The [offline continuation record](../research/checkpoints/f86-offline-20261224/continuation.json) separately records the checked contribution, a private native-search cursor, and the external Library archive's exact identifier and digest. The adjacent [recovery program](../research/checkpoints/f86-offline-20261224/recover.py) is the historical, revision-pinned recovery workflow rather than a general scientific reproducer. Its saved cursor and resource-limited native runs do not supply an accepted cap or a new search result. Current active-source coverage is documented in [VERIFICATION.md](VERIFICATION.md).

The [Actual196 intake](../reports/research/Actual196ObservationObstructions/README.md) now has a canonical sixteen-module/fifty-endpoint receipt. The separate later maintenance receipt selected zero modules. Its unchanged [source manifest](../reports/research/Actual196ObservationObstructions/source_manifest.json) uses original Git blob identities: the checkpoint gate checks all sixteen against the canonical receipt's SHA-256 source map and the fifty named audited endpoints. It also checks the module/group counts and named report path. A changed blob, missing report, inconsistent count, or endpoint absent from the named audit fails this integrity check. If a source later changes, its original identity can be resolved only from the exact source revision recorded in that report; the historical packet never becomes a fresh compilation claim.

The [fourth-column checkpoint](../research/checkpoints/4363-t240-fourth/README.md) retains its original physical-foundation receipt: the canonical FourthRelation and FourthPhysical source hashes match that draft exactly, with two fresh replays and four endpoints. The later [FourthDomains package](../reports/W20ScalarT240FourthDomains.md) now supplies the formerly missing FourthFinite certificates and complete actual 240-row FourthGraph consumer, under a separate successful canonical receipt. Its old uncompiled snapshot and failed build/export logs remain historical evidence; the software-control totals remain computational. The [charge-quotient report](../reports/W20ScalarT240ChargeQuotient.md) likewise distinguishes its original fresh replay from the later unchanged-key reconciliation receipt and does not claim verification of the Python encoder.

### Paired-end support snapshot and failure history

The [paired-end checkpoint](../research/checkpoints/494839-w20-paired-ends/README.md) now links the verified generic one-pair support theorem and both its fresh and merged receipts. The original source review remains a source-only assessment of the failed predecessor. Its exact Git source matches the retained `70a232e3` SHA-256; changing only the two recorded Boolean rewrites reproduces the current canonical source bytes. The failed build log and source-review record remain unchanged.

The original uppercase [MANIFEST.json](../research/checkpoints/494839-w20-paired-ends/MANIFEST.json) is included by the case-insensitive manifest inventory. Its old source filename maps to the byte-identical `.lean.txt` snapshot; its original README digest is checked at the canonical source manifest's pinned `8c5dc0244a1106a1f4a543fb109d75f07477cebf` revision. The current banner does not overwrite those historical hashes. The fifteen-row cost record passes its own list-size arithmetic, including the 24,884 raw pairs and 478,469,552 naive candidate visits, without executing a search or support filter. The outer-profile and fourth-column candidate memberships remain separate obligations.

### Twenty-state import port and fifth-column scope

The [twenty-state intake](../reports/research/Actual196FoldedDFAMinimumStates/README.md) completes the previously separate generic lower-bound task named in the older observation checkpoint. Its two immutable manifests distinguish fifteen canonical source hashes from the fifteen original local receipts. The sole source delta is the declared Core import line; the gate checks that the inverse import-only substitution recovers the original verified source hash, while fourteen source hashes are unchanged. The canonical receipt supplies fifteen fresh kernel replays and forty-eight endpoint audits. Original object fingerprints and local scratch paths remain historical receipt metadata, and the separately retained archive is not falsely represented as a repository file.

The [fifth-column physical report](../reports/W20ScalarT240FifthPhysical.md) now links its two-module/three-endpoint canonical receipt above the original pending-status paragraph. The saved graph, input and Node wrapper are computational records. Their finite-certificate and actual-240 consumer obligations remain separate from the proved physical necessity; the portable command writes its reproduction output outside the repository.

### Spatial-cap union and immutable intake

The [spatial-cap intake](../research/checkpoints/f86-spatial-bulk-20261224/README.md) and three result notes now distinguish their original pending-union wording from the [completed canonical report](../reports/research/F86SpatialBulk/verification.json). Every one of the 55 declared payloads in [intake.json](../research/checkpoints/f86-spatial-bulk-20261224/intake.json) was independently checked against its byte count, SHA-256 and Git blob at the exact `cfa00c67e5e1b5a1f9fb4f27080346676916f114` source revision. Added status banners preserve those original snapshot hashes. The controller's generated-output allowlist now includes the two audit/endpoint ledgers, bringing it to the same fourteen outputs as the canonical catalog.

The [spatial-cap source binding](audit/current_intake_binding.json) records the completed 57-module/167-endpoint gate, with 54 fresh replays and three accepted unchanged keys, and its dependency-compatible coverage of all 6,634 modules and 532 registry contracts at that snapshot. The necessary root charges, the spatial-three exact-return obstruction and the conditional peeling interface retain their separate hypotheses. No accepted cap, new frontier pruning or P196 resolution follows from this organizational reconciliation.

The later [middle-lap intake](../research/checkpoints/f86-middle-lap-20261224/README.md) preserves four exact payload identities, independently checked at source `56820e91df06aeb21b2b03c57011c094828f2862`. Its [completed receipt](../reports/research/F86MiddleLap/verification.json) checks six modules and eleven endpoints with six fresh replays; the [latest source binding](audit/latest_intake_binding.json) covers the additional leaf and four Fifth support sources. The original pending intake, isolated Fifth reports and failed local rank probe remain separate historical evidence. Both new publication controllers now stage all fourteen canonical catalog outputs.

### New research checkpoints

The [Actual196 Boolean-certificate packet](../reports/research/Actual196BooleanCertificate/README.md) is checked as a repaired-source packet, separately from the earlier import-only twenty-state port. Both manifests' six source SHA-256/Git identities agree with the successful canonical receipt; the 21 endpoint assignments, three unchanged canonical dependencies and retained local receipt are checked explicitly. The three failed-attempt records remain historical. The original staging manifest's digest was also matched to the first failed Git snapshot `55921d27aa1852b1777ca9abbe30b9d99b28b7a5`, rather than misattributed to the later `af00672d434535e627e4b91441d9796a5eba9054` snapshot. A sound Boolean checker does not supply a satisfying certificate, and the saved candidate's closure failure does not decide P196.

Update the current open-problem page and centralized result/formalization index when a route changes status. Add a dated reconciliation to an older checkpoint while preserving the original statement, source hashes, failed candidates, resource caps and correction trail. Name the exact theorem or computation that supersedes an earlier claim.

A fresh checkpoint should state its source revision, exact fixture, evidence label, remaining hypothesis, command/input bounds, result paths and source identity. Record verification complete only after the actual build, kernel replay, axiom and semantic-coverage checks finish. Compilation does not supply a missing witness.
