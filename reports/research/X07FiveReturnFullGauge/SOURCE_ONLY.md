> Historical proposal for the earlier uncompiled candidates. The four-module result is now verified at c16d291a; see [RESULTS.md](RESULTS.md) for current status. Later extensions remain separate.

# X07FiveReturnFullGauge — source-only candidate

**Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED.** This candidate contains four Lean modules 和 30 theorem endpoints. Compilation, kernel replay, 和 endpoint auditing have not run for this candidate. Static review supplies no theorem acceptance. The registry remains marked as a draft.

## Intended mathematical scope

The source quantifies over every bounded decimal complement word realizing the complete signed pattern `(1,5,0^(h-4),-5,-1)` with `h >= 5`. Its candidate statements identify the actual canonical source, quotient width, first ordinary reverse-and-add sum, subsequent orbit, five-addition return, 和 nonpalindromicity through time five. A canonical source is supplied for every permitted parameter, so the intended family is nonempty.

For guarded realizations at even width, the candidate residue theorem gives quotient residue five modulo eleven. It excludes the full family from scalar orbits beginning at a positive multiple of eleven, including the quotient 17039. The ordinary-orbit consumer keeps the same exponent 和 every preceding guard. The candidate does not settle odd-width continuation, unguarded excursions, other return families, or P196.

`Ancestry.lean.txt` is excluded from these four modules 和 all 30 registered endpoints.

## Existing dependency groups

| Direct imported module | Existing registry group |
|---|---|
| `P196.X07FiveReturn.Basic` | `X07FiveReturn` |
| `P196.PaperX07PalindromicSources.Signed` | `PaperX07PalindromicSources` |
| `P196.X07GuardBridge.Guard` | `X07GuardBridge` |
| `P196.X07QuotientAbsorption.Basic` | `X07QuotientAbsorption` |
| `P196.PaperX07Predecessors.DecimalBridge` | `PaperX07Predecessors` |

The arithmetic interface `X07QuotientMod11` is an existing transitive dependency. These group names 和 module memberships were read from the repository registry at `5e2c65788a842d3848ce9f3319e04894f2a3d1cb`. Existing imported modules 和 their endpoints are not newly registered by this candidate.

## Candidate registration 和 verification boundary

The root module is `P196.X07FiveReturnFullGauge.Main`. The endpoint map assigns all 30 theorem names to their actual defining modules: Source has 14, Width has 3, Residue has 4, 和 Main has 9. The five definitions remain covered by the separate 35-declaration isolated-gate inventory; the canonical registry requested here contains the 30 theorem endpoints.

The unchanged canonical verifier supports `--changed <exact-base>`. For a branch whose Lean/registry delta contains these four sources 和 this fragment, it selects the four new modules 和 their endpoint audits; Lake may build required imports. Canonical replay selection covers the four new targets, not an additional replay claim for every imported module. The `draft` marker does not disable verification. A successful source-only check would still provide no native proof acceptance.

The original source-only freeze is `b9ce7a208b76052cab32dc293663dfc0a6a43c5613cb1f7aa1586393591c8e20`. Source 和 Main retain those exact bytes. Width 和 Residue have only their temporary verification-status comments replaced by timeless scope prose; every mathematical statement 和 proof remains byte-identical outside those leading comments. The original `.lean.txt` snapshots remain intact. The accompanying `candidate_manifest.json` records the actual candidate hashes 和 installation paths, 和 `comment_scope_delta.patch` preserves the complete comment-only diff. These candidate hashes, rather than the earlier freeze, are the inputs for canonical verification. No branch was created, no Git ref was changed, 和 no native proof process was run by this preparation.
