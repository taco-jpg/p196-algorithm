# T240 inner-column verified checkpoint

Status: LEAN-VERIFIED at source commit 1a3d8d26ea029b4cf2f652d9f03b87520a718bae. P196 remains unresolved.

## Exact accepted mathematical result

For every original W20ScalarT240.capsB width rows=true with width>=2, all240 actual penultimate coefficients lie in the following domains indexed by t%12:

0: [4,8,13,17]
1: [12,16]
2: [5,14]
3: [10,12,15]
4: [2,6,11]
5: [4,8]
6: [8,17]
7: [12,16]
8: [5,14]
9: [10]
10: [2]
11: [2,4,6,8]

All240 cap words and their actual normalization carries remain independently indexed. The proof uses the real239-to0 closing edge. Twelve is only the arithmetic coefficient clock; there is no period12 cap-word hypothesis.

Penult.caps_penult_step is the exact necessary physical projection. In stationary even phases its predecessor coefficient and carry come from the real source prefix; width2 uses the actual W20 predecessor and high-exit guard. The existing scalar-tail and odd-tail-carry theorems are reused unchanged.

PenultGraph.caps_penult_domains yields the table; caps_penult_phase_nine gives10, caps_penult_phase_ten gives2. caps_penult_ne_nine excludes9 at every phase, and caps_penult_carry_reset proves every binary inlet has the same outgoing penultimate carry. penult_closed_domains is the generic finite pruning soundness theorem for an arbitrary240-edge closed walk.

Root's ThirdPhysical.caps_third_step supplies the coherent third/penultimate physical projection for width>=3. Both successor coordinates use the same actual lower carry, source coefficients and predecessor. The width3 boundary uses the actual W20 data. ThirdRelation.thirdStep_penult recovers the penultimate relation.

All declarations above are in namespace W20ScalarT240. File-qualified names in this note identify modules, not additional Lean namespaces.

## Important surviving obstruction

The checked relaxed penultimate cycle is [4,12,5,10,2,4,8,12,5,10,2,2]. It is nonscalar. The coupled third-column relaxation also accepts a coherent lift, certified by coherent_pair_cycle_checked and coherent_pair_not_scalar. These are necessary relation witnesses only: they do not provide the remaining spatial columns, a physical cap, a full raw return, or an ordinary196 conclusion. Unconditional scalar peeling is not justified.

Constructive's newer exact W23 whole-row propagation already derives the displayed domains. This all-width theorem formally validates that restriction; it does not promise extra propagation over that producer. The live numerical frontier remains solely with constructive_research.

## Verification and exact artifacts

Source commit: 1a3d8d26ea029b4cf2f652d9f03b87520a718bae
Workflow run: https://github.com/taco-jpg/p196-algorithm/actions/runs/51528173750
Job:159247845324
Artifact:17744567185, ZIP SHA256 4ad918a1577d92de3394e2785842ea3a779e365af15ee19bbb8f562aec2ce7ac
Official checker SHA256:4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9
Lean-exported domains.json SHA256:5941bac0aaf90b30182816d232941ec2ce05154f64a12a84b23adf22e69a6798

Eight exact modules built and passed fresh official lean4checker replay: T240Spec, Tail, Penult, PenultRelation, PenultFinite, PenultGraph, ThirdRelation, ThirdPhysical. Every printed endpoint uses only propext, Classical.choice and Quot.sound, or no axioms. There is no sorry/admit/custom axiom/native_decide. The complete source-bound report, raw Actions log, exact domain export and independent semantic reviews are saved alongside this file.

This is an isolated research gate, not the repository's changed-source or full-repository gate. Canonical integration will reuse the existing main W20ScalarT240 Spec/Tail package and its public aliases. No copy of those foundations is required.

## Reproduction

The branch-only workflow .github/workflows/research-t240-penultimate-4363.yml stages exact unchanged Spec/Tail sources from ../4363-w20-t240, installs Lean4.19, builds official leanprover/lean4checker tagv4.19.0, then runs python3 verify_ci.py. Each compiler/checker child is bounded by8GiB,1200CPU seconds and1500wall seconds, single Lean thread. The gate records all source and object hashes, audits axioms, and emits domains directly from Lean. No solver runs.

ThirdRelation is copied exactly from root commit f3b1fa1159bd9f4f79a9c7f49c3a7d7236e87ae7; ThirdPhysical from775fc751fdb5b341d7c620158f6c4be342f09fd4. Their ownership and ongoing graph continuation remain with root. The physical Penult source is unchanged from its earlier reviewed SHA eac39be6519bbb4e83d1564a363f8b302eaca5fabed38315176e321dd0394781.

## Preserved failed approaches and recovery

The original monolithic local graph process ended by signal9; split modules avoid that elaboration load. Finite existential predicates initially lacked computable Std decidability. They were equivalently written as finite universal duals, with explicit witness proofs; no classical decider was substituted. The first hosted run stopped at an exact source hash guard: local Spec had one extra final newline. SOURCE_PIN_AUDIT.json preserves the byte-only correction to the unchanged published Spec. Two later runs correctly rejected missing decidability, imported reducibility scope, and one list-append normalization goal. Their exact partial receipts remain under attempts/. Only the final passing source is established.

## Current continuation cursor

The verified restrictions are ready for canonical import-path/API integration and consumer reuse. The missing all-time construction obligation is still an accepted full240 cap cycle (or another actual196 mechanism). No numerical query was launched by this proof lane. Do not repeat the old finite searches or treat the relaxed examples as caps. Main Spec/Tail and outer-head publication3fb3653c already exist; public alias coordination is issue481/8023685678. Latest inner-column claim is481/8022751130; root's distinct coupled continuation is481/8023079999.
