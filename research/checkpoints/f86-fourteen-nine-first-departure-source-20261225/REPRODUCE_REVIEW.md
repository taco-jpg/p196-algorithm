# Reproduce the source DATA review

The checkers process text, JSON, hashes, source declarations 和 import graphs. They do not evaluate Lean, execute a finite model, import a project Python helper, or launch any native proof stage.

## Exact inputs

The base packet is the complete 96-file subtree at commit `f420645ffe127637e981d5424d641d51bb5273ba`, root `research/checkpoints/f86-fourteen-nine-first-departure-source-20261225`, Git tree `ce09e31d05b435f07764b4cc9066473db132b42f`.

The current packet is the complete 99-file subtree at commit `86bfd375d17df6295aea2c01f46fb1957249c530`, same root, Git tree `8a3f56d27b9e020b5f7e699ebd1edbb1dfa54117`. Only the five recorded metadata bodies differ, 和 three correction records are added. The source, audit, type records, accepted source/provider records 和 public API bodies are unchanged.

This review supplies the actual raw Git metadata, both independently read generic authority bodies, the exact original/current author reproductions, independent checker sources, 和 complete check reports. `INDEPENDENT_BINDINGS.json` records all body identities. `MATHEMATICAL_REVIEW.md` records the separate complete proof reading; DATA predicates do not substitute for that mathematical assessment or for future kernel compilation.

## Commands

With the two exact packet directories available as `BASE_PACKET` 和 `CURRENT_PACKET`, run from this review directory:

```sh
node REPRODUCE_AUTHOR_DATA.cjs "$BASE_PACKET" AUTHOR_DATA_REPRODUCED.json
python INDEPENDENT_DATA_CHECKER.py "$BASE_PACKET" BASE_CANDIDATE_GIT.json AUTHOR_DATA_REPRODUCED.json authority INDEPENDENT_DATA_CHECKS.json
node REPRODUCE_AUTHOR_DATA.cjs "$CURRENT_PACKET" CURRENT_AUTHOR_DATA_REPRODUCED.json
python CORRECTION_DATA_CHECKER.py "$BASE_PACKET" "$CURRENT_PACKET" CORRECTION_GIT_AND_READBACKS.json CORRECTION_DATA_CHECKS.json
```

Expected results: 1,067 exact author records for each frozen input selection, 2,217 base independent DATA checks, 和 1,327 bounded current correction/tree checks, all passing. The corrected current author checker is byte-identical to the base checker; only its exact input pin 和 resulting body-binding records changed. No old finite enumeration is repeated.

The review's locally used directories were `/workspace/scratch/f86b97150128/current-recovery/audit-plateau/packet` 和 `/home/agent/uniform_first_departure_review_0001/corrected_packet`. These paths are convenience locators; immutable commits, complete hashes 和 Git trees are the authority.

## Historical qualification

The original early readback 和 original source-scope body remain unchanged history. Their early-five-body equality was true at that freeze. Current `LOCATOR_CORRECTION.json` supersedes only the stale Fourth provider locator: the four early proof/audit/scope/note bodies still match; `EXACT_COPIES.json` has the exact one-path correction. No mathematical source or audit byte changed.

Later Root admission `f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3` establishes Fourth 和 Pruning as accepted dependencies on the same exact sources. `LATER_DEPENDENCY_ADMISSION_BINDING.json` records that separate authority without rewriting the source freeze's historical 51 accepted plus two pending labels. Fifth is outside this target's minimal dependency cone.
