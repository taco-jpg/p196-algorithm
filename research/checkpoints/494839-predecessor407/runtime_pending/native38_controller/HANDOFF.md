# Native38 controller preparation

Status: SOURCE_ONLY_UNACTIVATED. Root owns the final source freeze, manifest, immutable observation, prepared commit and activation-only child.

## Current deliverables

- native38_controller_template.py: 7d07991c5ced80fd8862df79ed4a5d9bfa404caa; 102608 bytes; SHA256 e17f37755640c9c40d010a47c05d20f397ac51194ae542dab1604d04e3771b18
- CONTINUATION_INTERFACE.json: aec9f7b41d0a7340462d97045731a24156e5412c; 8255 bytes; SHA256 a355180b0e4620ea9d239bbdec4c56270caace236666ef9a48dc1b244ad6da50
- EXACT_INVERSE.json: 7fb0db998a1029399dba611f60ceb95f691a1eab; 134556 bytes; SHA256 18c9b1bc23de7029d6ba3e4c9fe6205cea697f1355e6ea390f24135b170d9813
- SCOPE.json: e65cdb69acad6e74ee49e3b64259a256d363cc82; 15050 bytes; SHA256 a8510bd594eb3fbeadef70409ded8abf6de465edef74a77222fe7a7bf877c358
- GUARD_INPUT_INVENTORY.json: 55e446c31a940fc0f7c01bf22c540bc00ea308e7; 50056 bytes; SHA256 f95101480994d174272bd1606f1d029d577f5dd99cb97f71c459abd1792145ad
- CUMULATIVE_CONSUMPTION.json: b0b3d36655adc955073db0af22355eaf06b007b4; 45785 bytes; SHA256 8ec8476f2e253e58df57a2f7188305b60040567f717eef09a9dc4756f6995aa9
- SHALLOW_ANCESTRY.json: 01438a608cdef33ef1729680b838137dff798a6f; 2071 bytes; SHA256 8a3eedb0626fa3ee021d4384880a10085f349638c8453b0e534fb5d07868c4f7
- SHALLOW_ANCESTRY_CORRECTION.json: d5b6a7f4f63deaf1501ad9b58f675b87b873e516; 8886 bytes; SHA256 c24577066e5348bdcb8989095870267e9dbd2dc69e96c146676a5a63bc88c751
- metadata/CP406_COMMIT.json: 966e1fc1c04d7d5c2df4554c11965eaf8d755159; 1243 bytes; SHA256 ecdda081b4dd56e6fb435a1d8dd088ba4f4a9627fe46e4eb8c804a6c915344a0
- metadata/EVIDENCE_COMMIT.json: 0faa8e95019df4c4c43ead0197c90f78cd9d3043; 1252 bytes; SHA256 370da78873b802d470e7d938ac86d9b2f94c279698d040a9cc79e8d9bf7a3cee

## Correction and preservation

The original pre-entry template used ancestor traversal that cannot resolve the evidence commit with the unchanged workflow's fetch-depth 2. The current template instead hashes the locally present prepared commit, requires its sole parent to be CP406 33f1c19919fcedb030a098f89bd333e550b9671d, and validates two fully pinned authenticated Git-commit metadata records ending at the exact Original37 evidence commit cdba87fbd37283bd09a544b5f40823a1ff1f69d4.

Root adds the exact SHALLOW_ANCESTRY pin as observation.evidence_ancestry_pin. The staged checkout must retain the chain JSON and both metadata response blobs. The two-region additive correction applies after Root's five independent frozen-field replacements; recorded offsets describe the unfrozen v1 template, while the before/after regions remain unique.

The whole nine-region inverse restores Native37 controller 2b7166c22aa643c4d616a19182e336b1337f671c exactly. All 25 runtime/restore/import/audit/invoke/transport helpers and the full invocation-loop/exception tail remain byte-identical. The unchanged official runtime download remains; no additional transport fallback or history API call was introduced.

## Evidence and source qualification

Original37 is bound to its exact immutable index, batch, raw receipts, stdout audits and object metadata: 100 selected; 47 consumed; 34 accepted PASS with 133 ordered clean audits; 12 rejected; one timeout; 53 uninvoked. All old 755 accepted provider rows remain unchanged, with 34 authenticated additions for 789 total. No object payload was acquired or replayed during preparation.

The cumulative existing consumption barrier contains 338 unique source IDs; accepted-provider source IDs are also forbidden as targets. Every Original37 target must be classified as adopted, measured repair or uninvoked. A changed uninvoked source requires its separately frozen exact old/current pins, reversible source patch and unchanged declaration/import/option/audit contract. Separately pinned post37 subjects remain permitted.

The template still contains explicit unactivated placeholders. Root's separately frozen selection is 162 sources / 698 ordered audits, including 51 byte-identical uninvoked sources, two qualified uninvoked successors, 13 changed measured repairs and 96 post37 sources. This packet does not claim activation or compiler acceptance for any target.

## Verification limits

99 bounded static metadata, inverse, function-preservation and lexical checks passed. No Python controller execution, Lean invocation, provider rebuild, finite mathematical query, workflow activation or branch mutation occurred. The observation is an immutable Root-authorized history snapshot; no equivalence with a live workflow-history API response is asserted.

## Historical draft

Preserve previous template 0421d8c217ad90b06b9d7eea9eb5166fbe7bff7a and its prior packet as never invoked. Its shallow-ancestry defect is explicitly corrected by SHALLOW_ANCESTRY_CORRECTION.json; it is not an additional measured native outcome.
