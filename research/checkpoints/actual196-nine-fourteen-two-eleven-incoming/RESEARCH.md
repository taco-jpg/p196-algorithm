# Task45 — complete incoming alternatives for the Task44 first-growing port

Status: **SOURCE_ONLY_UNCOMPILED**. P196 remains **UNDECIDED**. One complete public theorem candidate and its full imported type audit are present. No Lean kernel acceptance is claimed.

## Actual mathematical statement

For an actual canonical representation of orbit196 at clock k and width W≥5 whose first four column sums are [9,14,2+9a,7+9b], with a,b≤1, the theorem retains one actual canonical predecessor at clock k−1. It proves candidate bounds W≥7 and L≥7, positive clock, strict clock decrease, the exact next width and the full column-by-column join.

These are folded **column sums**, not decimal digits. Every alternative uses the same predecessor and correlated carries.

| Case | Predecessor column sums | Low carries c0…c4 | High carries cL…c(L−4) |
|---|---|---|---|
| Nongrowing | [4,17,5a,3+10(1−a)+5b] | [0,0,1,0,1−a] | [0,1,0,1−a,1−b] |
| Growing, b=0 | [18,5+9u,6+9v,1+9w] | [0,1,u,v,w] | [1,u,v,w,t] |
| Growing, b=1 | [18,5+9u,6,9] | [0,1,u,0,0] | [1,u,0,1,1] |

Both growing cases force a=1. Every displayed carry parameter is bounded by1. The nongrowing case has L=W; growing has L+1=W. At L=7, the nongrowing case forces b=1, and the normal growing case forces w=1 and t=v.

The exceptional b=1 growing case forces L≥9. Symmetry rules out widths4–6; width7 has odd central column sum9; width8 would identify carry4=0 with carry(L−4)=1. Its low carry4 is0, so it cannot be silently folded into the normal carry pattern.

## Formal source and provenance

Public endpoint: `P196.Actual196NongrowthAdjacency.NineFourteenTwoElevenIncoming.actual196_nine_fourteen_two_plus_nine_incoming`.
Only Foundation LychrelDigitSums and PrefixObstruction are imported. The minimal new native cohort is one module, one endpoint and three native stages, after an independent source/API review.

Sixteen complete private helpers are literal reuse from source034ea2d1fdfc33288e2457f0efe9f58aa803bf3a. PROVENANCE.json records each full helper's bytes and hashes. The source adds three scalar proof candidates, adapts two width bounds, adds the exceptional width-nine proof, and assembles both profiles into one actual predecessor theorem. No previously established arithmetic census was replayed.

The exact public and imported types are saved in all four API maps; there are13 caller arguments. The source and audit each print the public theorem's axioms. There are no sorry/admit/unsafe/native_decide declarations or new axioms.

## Verification boundary and recovery

The current author checker passes45 checks. This verifies whole source/API bindings, literal reuse, full imported type identity and explicit branch/carry retention; it does not run Lean. The Node CLI is supplied but has not been invoked in the failed local execution environment. Three new scalar diagnostics had19 total satisfying valuations and zero counterexamples in one execution; their surviving evidence and shared-storage-loss qualification are explicit in NEW_SCALAR_EVIDENCE.json.

Partial checkpoint15316218ea85dffe1dad33095a5c9e23cb16c34e was published immediately after the shared runtime replacement. This complete source supersedes its partial status. Strict compilation, same-object kernel verification and the full imported audit remain pending. Neither the theorem nor these necessary local alternatives establish a global P196 obstruction or an actual occurrence of any listed row.

## Exact compatibility repair during independent review

V1 identified one redundant standalone `decide` after `rw [hp3,hl3,hv0]` in the exceptional growing branch's carry4 proof. The rewrite closes the reflexive numeral equality; the trailing tactic repeats a previously measured same-import extra-tactic pattern. Only that13-byte line is removed. COMPATIBILITY_REPAIR.json preserves complete forward/inverse frames and whole source pins. Public types, the imported audit, every other source byte and all scalar evidence remain unchanged. No native or arithmetic suite was replayed. Current source checks remain45/0; independent review and native acceptance are still pending.
