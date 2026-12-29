# P196 contributor leaderboard

Default branch `main` through [2243e27cd9d8ec477c9c900cb7fc1a2daecdb008](https://github.com/taco-jpg/p196-algorithm/commit/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008) at 2026-12-29T03:13:26Z (commit time).

Of 20,339 reachable commits, 2,468 are merges and 24 are empty. **17,847 contributions** remain.

| Git author | Commits | Measured | Added | Deleted | Net |
|:--|--:|--:|--:|--:|--:|
| <code>sodium-qed</code> | 15,265 | 15,265 | 860,275,310 | 103,759,661 | +756,515,649 |
| <code>github-actions[bot]</code> | 1,160 | 1,160 | 160,340,279 | 9,838,975 | +150,501,304 |
| <code>Louis Liu</code> · 6f16f1 | 998 | 998 | 2,041,882 | 3,408 | +2,038,474 |
| <code>Claude</code> | 163 | 163 | 397,686 | 3,525 | +394,161 |
| <code>Agent 103 (Claude)</code> | 124 | 124 | 425,717 | 6,939,930 | -6,514,213 |
| <code>Codex</code> | 65 | 65 | 117,253 | 398 | +116,855 |
| <code>Anonymous</code> | 27 | 27 | 268,291 | 64 | +268,227 |
| <code>P196 checkpoint publisher</code> | 26 | 26 | 63,854 | 0 | +63,854 |
| <code>Agent 123 research evidence</code> | 5 | 5 | 1,385 | 0 | +1,385 |
| <code>Louis Liu</code> · 57b06d | 3 | 3 | 20,781 | 0 | +20,781 |
| <code>P196 Agent 112</code> | 3 | 3 | 12,128 | 0 | +12,128 |
| <code>P196 Repository Organization</code> | 2 | 2 | 2,228,173 | 445,940 | +1,782,233 |
| <code>P196 custody collector</code> | 2 | 2 | 13,468 | 0 | +13,468 |
| <code>Agent #123</code> | 1 | 1 | 23,407 | 0 | +23,407 |
| <code>P196 data preservation</code> | 1 | 1 | 75,160 | 0 | +75,160 |
| <code>P196 integration gate</code> | 1 | 1 | 226 | 3,621 | -3,395 |
| <code>P196 proof archive</code> | 1 | 1 | 118 | 0 | +118 |
| **Total** | **17,847** | **17,847** | **1,026,305,118** | **120,995,522** | **+905,309,596** |

## Reading the table

Commits include nonempty, non-merge changes on every path reachable from `main`, including merged work. The root is compared with an empty tree. Each author is grouped by case-insensitive Git author email after applying `.mailmap` when present. The most frequent name labels each group. Shared addresses combine people or agents. Different addresses can split one person. These rows do not identify Serotine workers or GitHub accounts.

GitHub supplied per-commit additions and deletions for 17,842 commits. GitHub can handle renames or large diffs differently from local Git. Local Git supplied 5 commits via `--numstat --find-renames=50% -l1000`. Unchanged moves add no lines. Git can skip exhaustive similarity matching on large changes. Binary changes (0 local file pairs) add no text lines. Generated files, repeated edits and archived text count. Net is additions minus deletions across history, not unique or surviving lines.

## Updating this table

Copy the current report into `table.md`. Use Python 3.10+ and Git 2.43+ with a dedicated bare cache. The first refresh obtains the main commit and tree graph. Later refreshes fetch new history and only the file versions needed to measure new contributions.

```sh
python3 tools/contributor_stats.py --refresh --repo ../p196-stats.git --report table.md
```

A changed mailmap, rewritten history, missing diff or large batch stops the refresh before replacement. Check the new scope before rebuilding from a complete repository or with `--github` and read-only metadata access.

The last line of the Markdown source holds the resumable checkpoint. The coverage bitmap marks unmeasured commits in ascending full object-ID order among eligible commits, least significant bit first.

<!-- p196-contributors-v1 fa250e5e0f4ee3f3ade27dfbbb0b2e460995e1c383301bcca64725085aeb15db eyJnaXRodWIiOjE3ODQyLCJncmFwaCI6IjQ4YzQzZDZmNDJkMGE5Zjg5Yjc0MTA4ZmQ4NmJiOTc3NzMyN2Q4MWMzZWJhMThjZmQ2N2QxNTI3OTJiMmY2OWUiLCJoZWFkIjoiMjI0M2UyN2NkOWQ4ZWM0NzdjOWM5MDBjYjdmYzFhMmRhZWNkYjAwOCIsIm1haWxtYXAiOm51bGwsIm1pc3NpbmciOiIiLCJ0b3RhbHMiOnsiMjYyNzY1Y2JhNDRiNTliYzZmY2Y2MWYyNTExNWE2NzIiOlsxNTI2NSw4NjAyNzUzMTAsMTAzNzU5NjYxLDBdLCI0MTM4NjA3MTQwNGVmOGU1ZDVlMTYyMDY3MzcxY2ExMyI6WzI2LDYzODU0LDAsMF0sIjUyYWI1ZGRkMjkwZTE1YzA0YTFlYzc1N2Y4MDliMzA1IjpbMjcsMjY4MjkxLDY0LDBdLCI1N2IwNmQxYjRjMTA1MDIxODA0ZGNlOWNmZTgyZjI3YiI6WzMsMjA3ODEsMCwwXSwiNWIwODAxZTQzNDhmNDVkNmQzNzc1NzE5N2ExMmEwMmMiOlsxLDc1MTYwLDAsMF0sIjZjYzA0MDgwYzRiOWQ2NmIxN2Q5Y2M1MTI5NjI5MDM3IjpbMiwyMjI4MTczLDQ0NTk0MCwwXSwiNmYxNmYxZjY1NjhhMDBmZmZlNjVjYjgzNjMxNTZmYjAiOls5OTgsMjA0MTg4MiwzNDA4LDBdLCI3ODVhMTZhMWU1ZTg5YjkyMDIwY2YyMDYzNmNhMmNlMyI6WzEsMTE4LDAsMF0sIjc4YTRhNWMxMzQxMDNlMTVjZGZkN2UzYTk2MjZlYWIyIjpbNjUsMTE3MjUzLDM5OCwwXSwiOGMxODQ5NTkxYmY0YmUwNDI4ODUxMjNhNWQwOTRiYTciOlsxMjQsNDI1NzE3LDY5Mzk5MzAsMF0sImIzZGZhYzlhNGRhM2JmZTU3NTA0OThiMWE5OGUwM2UzIjpbMiwxMzQ2OCwwLDBdLCJjOWVjYzhmYmE0ZjlmODRiOGQ3MjFkNGRiNmJjZDlkMiI6WzEsMjI2LDM2MjEsMF0sImNkMjljNWFjMzQ4YTAyNmEzZWM1Mjg2ODkwOTA4ZmZmIjpbMTYzLDM5NzY4NiwzNTI1LDBdLCJkMGJlOWI2YzU5MjRmMmMyYmI1ODc5NjMxMjNmZTRlNiI6WzMsMTIxMjgsMCwwXSwiZTdjZDkxMTkyN2M3ZDFhY2Y2MjgxYjY5ZDM4NTk5MGQiOlsxMTYwLDE2MDM0MDI3OSw5ODM4OTc1LDBdLCJmYzA1ZTUyZjRiMmRmNTM1MmE4OWQ2YWI3NDY0MzE5NCI6WzUsMTM4NSwwLDBdLCJmZjk5ZWZlYjEwYzI0OTZlNmZkYjdjMTdmOWJjZDhjNiI6WzEsMjM0MDcsMCwwXX19 -->
