# Completed whole174135 + TwelveEdges856 integration

**Canonical changed-only gate: PASS. P196: UNRESOLVED.**

The exact integration source commit `c201c27555763dcc98af82a63d7e84dfe8ecd68a` passed 48 selected builds, 48 fresh official kernel replays, zero accepted unchanged replays, 和 140 endpoint audits. The result covers the 122-source dependency closure 和 14 registry fragments of the two accepted packages. It does not claim a full repository build or a solution of P196.

The [original preparation README](README.md), original source manifest, 和 CI input files remain byte-identical to the accepted candidate. Their pending labels describe the frozen pre-gate input. The completed evidence below records the later actual successful run.

## Mathematical scope

`N228RootPrefix174135.first228_no_prefix174135` excludes `[17,4,13,5]` at every independent original root of an actual `First228` sequence, with an arbitrary tail 和 no extra width premise.

`N228ClosingPrefix856TwelveEdges` supplies necessary predecessor conditions for roots beginning `[8,5,6]`, using the same twelve incoming edges at phases 64 through 75. The corresponding phase-66 word begins with 5; phase 65 begins with 12 with the specified actual suffix carry; phase 64 begins with 9 with the specified carry, or with 18. No whole-family `[8,5,6]` exclusion is asserted.

The exact definitions, hypotheses, endpoint ownership, 和 accepted source identities remain in the unchanged Lean files 和 [source plan](source_plan.json).

## Actual acceptance evidence

- [Canonical run 51676435906](https://github.com/taco-jpg/p196-algorithm/actions/runs/51676435906), job `159741024532`, accepted source tree `0cfb3971e0ad2e39a5f3cafd9828e6e941462d43`.
- [Canonical report](completed/observed_verification.json) 和 [source-bound receipt](completed/observed_source_bound_receipt.json): 48 fresh replays, zero incomplete replays, 和 140 audits under the unchanged allowed-axiom policy.
- [Actual local artifact gate](completed/validated_gate.json) 和 [once-only execution receipt](completed/validation_execution.json): Python-only intake completed with exit 0, without repeating Lean, kernel replay, discovery, or an original query.
- [Independent controls review](completed/independent_controls_review.json) 和 [independent actual-output review](completed/independent_actual_review.json): direct inspection of every original ZIP member, all 122 raw closure sources, all 7,048 physical source hashes, 48 replay traces/keys, 和 140 endpoint audits.
- [Final reconciliation record](completed/reconciliation_latest.json): concurrent main history 和 accepted report packages are retained; every active proof, registry, toolchain, 和 canonical verifier input is identical to the successful source commit.

The original archive has 244 members 和 243 receipted file hashes. Its size is 14,954,238 bytes; SHA-256 is `ee0ade0868705b0b28331a4a0c1f6d0aeded2822da55cb747951e4095d27769c`. The exact bytes are retained in two [artifact parts](completed/artifact_parts/archive_manifest.json). Running [reassemble.py](completed/artifact_parts/reassemble.py) with a new output path concatenates those parts 和 verifies the original size 和 digest. The full-blob connector upload exceeded its request limit; that rejected transport attempt is retained separately, with no effect on the actual proof or ZIP validation.

Raw `.olean` object bytes remain remote. Their source-bound hashes, trace identities, 和 official replay-key equality were checked against the reviewed collector 和 actual receipt. This limitation is separate from the directly inspected raw source 和 trace files.

## Preservation 和 publication

The accepted candidate retains ordered parents for the prior main baseline, whole5 source commit `f6292af46d19409f28e9e3510fef2086f70aa4b3`, 和 TwelveEdges source commit `785ab108262541363e58e4515df9746785225fbf`. Failed preparations remain in their existing ancestry 和 retained evidence. Main publication adds the completed evidence while preserving current main through a nonforce merge. Original CSP queries remain outside the integration scope.
