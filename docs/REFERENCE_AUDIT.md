# References, source paths, and historical material

This page records the reference repairs made during the 2026-12-23 organization
of the repository. The maintained check is:

```bash
python3 tools/check_references.py --check
```

The checker covers tracked and new, non-ignored Markdown files, including the
generated research indexes. It checks relative file/directory targets, Markdown
heading fragments, explicit HTML ids, and source-line anchors. Code examples and
TeX mathematics are not interpreted as hyperlinks. External URLs are counted;
this command does not claim that every external website is reachable.

## Current maintained status

The latest source inventory is the `final_source_inventory` section of the
[complete citation audit](audit/external_citations.json). Its later closure
records include the concurrent W20, uniform-cap 和 actual196 integrations,
the exact historical source files, issue-comment parent identities, and CI
run/job identities. Earlier numbered inventories below remain historical.
The four retained publisher/author-site access limitations are explicitly
listed; none has been relabeled as a missing research source.

Repository references are also checked after catalog regeneration. A successful
local check establishes current file and anchor targets; a successful external
resource check establishes the destination's identity and availability at that
observation. Neither substitutes for the separate Lean verification records.

## Repairs and consolidation

- Nine links in the historical reports now resolve relative to their containing
  documents instead of incorrectly looking for a nested `reports/lean/` or
  `reports/calculation/` directory.
- Escaped Markdown delimiters in twelve reports and result notes were repaired,
  restoring readable source paths and executable reproduction-code blocks.
- The ProofWiki citation in the [AA51 report](../calculation/new_structures/AA51/REPORT.md)
  now uses the verified article path ending in `Reverse-and-Add_Process`.
- The duplicate round-11 proof now points to the
  [canonical exterior-census proof](../calculation/decimal_frontier/exterior_census/three_divides_r/PROOF.md).
  Its [historical location](../calculation/decimal_frontier/round11/periods33to48/three_divides_r/PROOF.md)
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
| [GPU computation draft](../calculation/paper/p196_computation_draft.md) | `tools/ref.c`, `tools/mod9.c`, `tools/isf.c`, `tools/crosscheck.sh` | These are inside [the v10 source archive](../calculation/lychrel196_v10.zip), under its `lychrel196_v10/` root. They are not the repository's root `tools/` directory. |
| [Round-9 chain report](../calculation/decimal_frontier/uniform_bands/round9/chain1/FINAL_R9.md) | `results/r9/` | Historical run-output directory, not included as a standalone directory in this checkout. The programs and control scripts remain beside the report. |
| [Round-8 equivalence note](../calculation/decimal_frontier/uniform_bands/rounds6to8/design/EQUIV_R8.md) | `results/exterior_vs_reach.json` | Not included as a standalone file in this checkout. The [equivalence program](../calculation/decimal_frontier/uniform_bands/rounds6to8/r8/equiv.py) is retained. |
| [Sprint agent 01 report](../sprint/agent-01/REPORT.md) | `results/L8scc.log` | The transient log is not included in this checkout. The report links the retained checker, run script, and result table. |
| [Historical F audit](../reports/audit_2026-10-28/AUDIT_F.md) | Scratch `lean/F1Data.lean` and `F1MinData.lean` | Current registered counterparts are linked under `lean/P196/F1Semigroup/`; the historical audit and its measurements are preserved. |

References explicitly labelled as old branch names, template placeholders such as
`agent-NN`, or paths from the pre-consolidation `proofs/` tree remain historical
identifiers. [ARCHIVE.md](../ARCHIVE.md) explains how to retrieve that history.
All sixty concrete `archive/2026-10-17/` tags listed there were confirmed to exist
remotely during this audit. No archive tag or unique research file was removed.

## Every flagged code-formatted reference

[REFERENCE_DISPOSITIONS.json](REFERENCE_DISPOSITIONS.json) accounts for all **51**
reference occurrences flagged by the initial path scan. It records the original
source and reference, the disposition, and the current path or verified archive
location where applicable. The original scan treated every code-formatted path
as repository-relative; the dispositions correct that assumption rather than
inventing missing files. Three named historical run outputs remain unavailable
at the specified paths and are explicitly marked beside their source reports.

[GITHUB_REFERENCE_AUDIT.json](GITHUB_REFERENCE_AUDIT.json) records checks of all
**88 unique GitHub URLs** in the initial Markdown citation inventory: seventy
file URLs resolved at their exact commits/refs, and eighteen repository, issue,
comment, commit, tree, or pull-request URLs resolved through GitHub API endpoints.
All eighty-eight were found. Most file citations intentionally point to historical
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

## Complete external destination audit (2026-12-23)

A fresh independent audit accounts for every actual external destination in the
published f022633 inventory: 121 distinct destinations and 195 occurrences.
The former 135-key/212-occurrence inventory contained 14 malformed keys representing
17 duplicate extractions. Every such extra key was punctuation from an already
parsed inline Markdown link; the reference checker now masks that syntax before
the bare-URL pass, with a regression test preserving valid bare URLs.

| Destination class | Checked outcome |
| --- | --- |
| 100 GitHub destinations | All resolved, including 72 historical file URLs, both source/heading anchors, three issue-comment parent identities and both job/run identities |
| 15 other content destinations | Resolved through direct or explicitly identified primary metadata retrieval |
| 2 font preconnect origins | Valid transport hints; the stylesheet and a representative font asset returned HTTP 200 |
| 4 retained access limitations | Elsevier DOI target: 403; World Scientific DOI target: 403; ScienceDirect article: 403; author bibliography: 503 |
| Confirmed missing destinations | 0 |

The [complete machine-readable audit](audit/external_citations.json) preserves all
ten earlier checks, exact observations, identity evidence and the original
publisher ZIP receipt. Its current byte count and digest match the original
receipt. ProofWiki now returned HTTP 200; the earlier blocked observation remains
historical. Waterloo's direct HTTP 200 was an anti-bot challenge, while a separate
institutional metadata retrieval identified the thesis; those observations are
recorded separately.

R7 now identifies *Cellular automaton supercolliders* by title. Its
[author-submitted arXiv record](https://arxiv.org/abs/1105.4332) explicitly lists the
same existing publisher DOI. The DOI and the older author-bibliography observation
are retained. Access blocks are unresolved reachability observations and do not
establish that a cited work is gone.

These counts pin the independently reviewed source inventory. Newly added
verification-receipt links and the R7 record are checked in the follow-up closure
inside the same machine-readable audit; the local reference checker continues to
check repository paths without pretending to perform a network audit.
