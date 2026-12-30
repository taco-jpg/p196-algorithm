# References, source paths, and historical material

This page records the reference repairs made during the 2026-12-23 organization
of the repository. The maintained check is:

```bash
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
```

For this publication, the retained reference and checkpoint tables are written
before the final catalog regeneration. They record that preceding scan and are
not claimed to be byte-identical to a fresh scan of the final generated pages.
Those current pages receive a separate read-only `check_references.py --check`
before publication. Its exact outcome, current counts and log digest are retained
in the publication audit and commit record, without rewriting the catalog inputs
and restarting the generation cycle.

The sole reference CLI covers tracked and new, non-ignored Markdown, TeX, HTML,
BibTeX and UTF-8 plain-text records, including the generated indexes. It checks local paths,
Markdown/HTML fragments, source-line anchors and TeX citation/label keys. Code and
mathematics are excluded from hyperlink parsing; explicit repository paths in code
spans are checked separately against [REFERENCE_DISPOSITIONS.json](REFERENCE_DISPOSITIONS.json).
The 30 Markdown documents inside retained ZIP releases are checked in their
original unpacked path context, without creating duplicate active sources. Their
24 explicit local references resolve in the audited snapshot.

Plain `.txt` records contribute explicit path/URI links and repository paths,
including unquoted paths in reproduction notes. Numerical bracket expressions
are not promoted to hyperlinks. Binary or non-UTF-8 `.txt` records are listed as
skipped prose inputs in the receipt; CSV and other data formats remain in the
file inventory and are not parsed as prose. Plain-text targets support source-line
anchors, not Markdown heading fragments.

The neutral-band studio instructions describe `results/FOUND.jsonl` as a
conditional SAT output. The retained producer creates it only after a SAT result,
and the report command explicitly handles its absence. The disposition ledger
records this output contract and hashes of both supporting scripts; it does not
claim an existing decimal witness or manufacture an empty result file.

The detailed [reference receipt](audit/reference_audit.json),
[external URL inventory](audit/external_links.tsv), and
[checkpoint inventory](audit/checkpoint_inventory.tsv) are regenerated with:

```bash
python3 tools/check_references.py --write --check
```

The checker joins the existing GitHub and dated non-GitHub citation receipts. Later direct HTTP evidence supersedes earlier tool-retrieval limitations without erasing those observations. Live-main URLs for this repository are checked against the current tree; immutable historical URLs retain their original targets. Static HTML attributes and indented-list links are parsed, while examples inside scripts are not promoted to navigation. Machine-local file URIs fail the check. Unresolved literal paths remain separately reported and must receive an explicit disposition before the CLI passes. The checker makes no new network requests and does not promise that every external site will remain reachable.

## Repairs and consolidation

- Nine links to Lean and calculation sources in historical reports now resolve
  relative to their containing documents, instead of incorrectly looking for
  nonexistent nested source directories under `reports/`.
- Escaped Markdown delimiters in twelve reports and result notes were repaired,
  restoring readable source paths and executable reproduction-code blocks.
- The ProofWiki citation in the [AA51 report](../calculation/nondecimal/base-transfer/powers-of-two-to-decimal/REPORT.md)
  now uses the verified article path ending in `Reverse-and-Add_Process`.
- The duplicate round-11 proof now points to the
  [canonical exterior-census proof](../calculation/periodic/decimal-exteriors/clock0001-divisibility/PROOF.md).
  Its [historical location](../calculation/periodic/decimal-exteriors/periods33-48/three_divides_r/PROOF.md)
  records the original content hash and immutable Git version. The mathematical
  content remains available exactly once as the maintained proof.
- Archived computation snapshots and identical independent outputs retain their
  provenance. Byte identity alone does not establish that two experiments or
  mathematical claims are interchangeable.

## Paths whose meaning is historical

A historical path in a quoted command or audit is not necessarily a file in the
current checkout. The following cases are now stated beside the original text.
No missing experiment output was reconstructed or substituted with different data.

| Source | Historical path | Current interpretation |
| --- | --- | --- |
| [GPU computation draft](../calculation/orbit196/engine-computation/p196_computation_draft.md) | `tools/ref.c`, `tools/mod9.c`, `tools/isf.c`, `tools/crosscheck.sh` | These are inside [the v10 source archive](../calculation/orbit196/engine/releases/lychrel196_v10.zip), under its `lychrel196_v10/` root. They are not the repository's root `tools/` directory. |
| [Round-9 chain report](../calculation/periodic/decimal-exteriors/clock0001-backward-cones/FINAL.md) | `results/r9/` | Historical run-output directory, not included as a standalone directory in this checkout. The programs and control scripts remain beside the report. |
| [Round-8 equivalence note](../calculation/bands/uniform-reachability/external-memory/design/EXTERIOR_CORRESPONDENCE.md) | `results/exterior_vs_reach.json` | Not included as a standalone file in this checkout. The [equivalence program](../calculation/bands/uniform-reachability/external-memory/window-filtered/equiv.py) is retained. |
| [Sprint agent 01 report](../research/prefixes/forward-core/REPORT.md) | `results/L8scc.log` | [The original 363-byte log](../research/prefixes/forward-core/results/L8scc.log) was recovered from Git history and restored exactly. Git blob: `84961c1bfb8d03fc8cff0708b96905b42ee5205e`. This is historical evidence, not a rerun. |
| [Historical F audit](../reports/verification/historical-audits/2026-10-28/first-column-and-transducer-results.md) | Scratch `lean/F1Data.lean` and `F1MinData.lean` | Current registered counterparts are linked under `lean/P196/Automata/OverflowWords/FirstCoordinate/`; the historical audit and its measurements are preserved. |

References explicitly labelled as old branch names, template placeholders such as
`agent-NN`, or paths from the pre-consolidation `proofs/` tree remain historical
identifiers. [ARCHIVE.md](archive/README.md) explains how to retrieve that history.
The initial audit confirmed all sixty concrete [archive/2026-10-17/](archive/README.md) tags listed there. The subsequent [dated Git-ref snapshot](history/repository/git-refs-2026-12-23.json) records the broader set of 188 archive tags and its branch heads. These are historical ref observations, not new compilation receipts. No archive tag or unique research file was removed.

## Every flagged code-formatted reference

[REFERENCE_DISPOSITIONS.json](REFERENCE_DISPOSITIONS.json) accounts for all **51**
reference occurrences flagged by the initial path scan. It records the original
source and reference, the disposition, and the current path or verified archive
location where applicable. The original scan treated every code-formatted path
as repository-relative; the dispositions correct that assumption rather than
inventing missing files. Two named historical run outputs remain unavailable
at the specified paths and are explicitly marked beside their source reports.
The former third omission, the Sprint Agent 01 SCC log, is now recovered; its
disposition is updated in place. The [history-search receipt](audit/missing_evidence_history.json)
records the original blob, deletion commit, exact path-history searches and full
introducing-commit tree checks. Empty searches do not rule out private or
differently named copies, and no replacement numerical evidence was invented.

[GITHUB_REFERENCE_AUDIT.json](GITHUB_REFERENCE_AUDIT.json) records checks of all
**88 unique GitHub URLs** in the initial Markdown citation inventory: seventy
file URLs resolved at their exact commits/refs, and eighteen repository, issue,
comment, commit, tree, or pull-request URLs resolved through GitHub API endpoints.
All eighty-eight were found. The same ledger now also contains the independently
checked recovery and build-verification citations; existing rows were reused. Most file citations intentionally point to historical
commits; they were checked at those commits, not silently retargeted to `main`.
The local CI checker itself does not perform these network checks or promise
future availability of external services.

## External citation checks

The audit opened the non-GitHub citation destinations and checked the canonical
ProofWiki path through search. Available destinations included Math Discoveries,
the Waterloo thesis repository, both cited arXiv records, the Brno publication
record, the EMS article, MathPages, the 196 historical sites, and the linked
Usenet discussion. This checks the destinations; it does not independently
validate the mathematical claims on those sites.

The retrieval tool could not establish reachability for these retained external
resources. This is a retrieval limitation, not evidence that a resource is gone:

- [DOI 10.1016/j.entcs.2005.01.044](https://doi.org/10.1016/j.entcs.2005.01.044).
- [DOI 10.1142/S0129183111016348](https://doi.org/10.1142/S0129183111016348).

The [ProofWiki article](https://proofwiki.org/wiki/Non-Palindromes_in_Base_2_by_Reverse-and-Add_Process)
was found at its corrected URL in search, although direct retrieval was blocked.
The original citations are preserved; no alternative paper or download is
presented as if it were the same source.

Search also confirmed the canonical OEIS entry and the two DOI identifiers on
[the Elsevier publication page](https://www.sciencedirect.com/science/article/pii/S1571066105051984)
and [the cellular-automaton paper author's bibliography](https://www.comunidad.escom.ipn.mx/genaro/Papers/Papers_on_CA.html).
These corroborate citation identity; direct DOI retrieval was still unavailable
through the audit tool.

## Additional direct checks and citation recovery

A subsequent direct HTTP check retrieved OEIS A058042 successfully and downloaded
the original publisher's `lychrel842.zip`. The ZIP contains
`ReverseAndAdd-ver3.pdf`, `ReverseAndAdd-ver3.tex` and `search.hs`; its code was not
executed. The former CoCalc PDF address returned HTML after redirecting to an
application page, rather than the cited PDF. Both AA51 sources now point to the
verified original publication archive. The [direct check record](audit/external_citations.json)
preserves the old URL, response types, archive hash and exact member list. These
checks establish citation availability and identity, not the truth of a proof.

## Checkpoint manifests and structured data

The [checkpoint reconciliation](CHECKPOINTS.md) connects dated claims to current
results and records the source repairs. The [machine receipt](audit/checkpoint_audit.json)
checks every retained JSON research manifest, declared file hash/byte count,
recorded result path and JSON/JSONL syntax. Historical absolute source paths are
mapped only to retained files with matching digests; their current locations are
in [frozen_source_map.tsv](audit/frozen_source_map.tsv).

Named source manifests with a pinned `verified_source_commit` retain that historical identity when current source bytes change. The checker reads the exact Git object, requires the original byte count and SHA-256, and labels it `verified-historical-git` while recording the different current digest. The [W20 snapshot example and shallow-checkout requirement](CHECKPOINTS.md#source-bound-w20-manifests) identify the preserved old Tail and the later alias migration. Historical verification is not substituted for the current source's build gate.

The later [Actual196 intake manifest](../reports/orbit196/observation-obstructions/evidence/source_manifest.json) records original Git blob identities instead of per-file SHA-256 fields. The same checkpoint CLI checks those identities against its named canonical receipt's source hashes, endpoint names, and declared module/group totals. Its historical fallback uses that report's exact source revision. The [later intake reconciliation](CHECKPOINTS.md#later-cap-and-observation-intake) separates canonical verification, maintenance-only receipts, unrecovered external checkpoints, and the fourth-column consumer draft.

```bash
python3 tools/audit_checkpoints.py --write --check
```

Ten X07 continuation result names were already consolidated into one retained
JSON object. Their manifest now names that object and each exact member while
preserving the original execution-time filename. Two N21 JSONL fixtures ended in
unquoted PASS lines; those unchanged messages are now explicit summary objects,
and the producers emit the identical format. Every numerical record and the
underlying mathematics remain unchanged. Reversible hashes and consumer checks
are recorded in [CHECKPOINTS.md](CHECKPOINTS.md).

The three-cell Boolean manifest hashes generated mathematical objects rather
than files. Its existing deterministic checker was run successfully. A cached
pass is reused only when every verifier/model/data/manifest hash still matches,
and is labelled `verified-cached`. An absent or stale receipt fails the checkpoint
gate until the existing deterministic checker runs again. To rerun it explicitly:

```bash
python3 tools/audit_checkpoints.py --write --verify-generated
```

File integrity and a finite computation do not prove an all-time P196 claim.
The [non-GitHub citation receipt](audit/external_link_checks.json) retains direct
retrieval, primary-index corroboration, binary-link evidence and tool limitations
as separate historical outcomes; the later [direct HTTP receipt](audit/external_citations.json) supplies the recovered publisher archive and distinguishes the CoCalc HTML redirect from its former PDF. The existing GitHub receipt remains the sole GitHub ledger. The mathematical input manifest is schema-checked here and validated separately by `tools/check_lean_evidence.py`; it is not another research computation or a fresh Lean build.
