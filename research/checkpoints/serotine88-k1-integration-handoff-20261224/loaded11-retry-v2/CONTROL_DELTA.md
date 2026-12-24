# Loaded11 repair-v2 control delta

Parent: 89a9fe0a4afdc9456c23fd0f815fda957db192e6. Original frozen packet remains unchanged.

| File | Change | SHA-256 |
|---|---|---|
| packet/LoadedTables.lean.txt | modified | 39803ef46b40b1b6bc87d6b54be4017af669a444377dd8815303fcbe18daf84d |
| packet/gate.py | modified | 06a7d376d9e87e3ac9a73f6e9c408354567099a0cccb9df6277e14e16961056d |
| packet/manifest.json | modified | 341bbfa9b63c558010f5179897be44cf0abc983d8a9694fbe52a13be00f32a49 |
| workflow.yml.txt | modified | 51fbacd020e544d3964eadfe122277b466aeca2b5971fe195a503b346420ed16 |
| packet/repair/REPAIR_RECEIPT.json | added | 4bcb35c7caac23042710cc54a6d44a411906c20bd6e7155b2cd4178c1bd48d39 |
| packet/repair/LoadedTables.proof-body.patch | added | 0ae37226e441aee3b6c121f6bc6d8f649ef1748d22cdddbcfdb70eb7a31907f1 |
| packet/repair/LOADED11_REPAIR_V2_INDEPENDENT_REVIEW.json | added | 124e1ee7d62b7488b2a80bd1477c0bde31fc4cf120d3de40c7f349329f9a1bd9 |

The controller changes only SOURCE_SHA from01221bb6 to39803ef4. The workflow changes only its two manifest pins. The manifest changes only the target/source/control pins,10528-byte size, publication parent, three pinned repair evidence inputs, 和 explicit repair_context.

Both full11 audits, all six accepted dependency bindings, runtime/provider pins, strict flags, resource limits, native stage order, historical SOURCE_BINDING.json, 和 ARGUMENT.md remain unchanged. The proof-repair receipt preserves its original source-only context; it is not relabeled as a runtime acceptance.

The publication map contains exactly seven changed/new runtime files: four replacements 和 three repair evidence additions. Root separately preserves actual failed run51679592695 evidence in the same child commit. No runtime download, native process, remote mutation, or mathematical acceptance occurred.
