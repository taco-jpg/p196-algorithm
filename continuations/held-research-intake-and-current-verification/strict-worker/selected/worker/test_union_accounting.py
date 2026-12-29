#!/usr/bin/env python3
"""Focused, isolated tests for the new union accounting worker.

These tests never invoke its main function, Git, the repository catalog,
a native tool, a remote endpoint, or a canonical source transaction.
"""
from pathlib import Path, PurePosixPath
import copy
import importlib.util
import json
import re
import tempfile
import unittest
from unittest import mock
from types import SimpleNamespace
import signal
import subprocess


ROOT = Path(__file__).resolve().parent


def load(name, relative):
    path = ROOT / relative
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    exec(compile(path.read_bytes(), str(path), "exec"), result.__dict__)
    return result


W = load("tested_union_worker", "account_union.py")
L = load("tested_exact_edits", "donor/maintenance_preservation_edits.py")
B = load("tested_append_adapter", "union_map_append_adapter.py")
T = load("tested_output_custody", "preserve_outputs.py")


# Exact function extracted from the unchanged a408 physical migration source.
ACTUAL_RESTORE_EDITS_SOURCE = "def restore_edits(after, edits):\n    \"\"\"Invert ordered byte-offset hunks and verify their exact forward replay.\n\n    Each hunk has ``offset`` in the original UTF-8 bytes, ``old`` and ``new``\n    text.  The offset, not a global string replacement, disambiguates repeated\n    references and preexisting occurrences of the destination path.\n    \"\"\"\n    if not isinstance(edits, list) or not edits:\n        raise ValueError(\"content_edits must be a nonempty list\")\n    cursor = 0\n    delta = 0\n    previous_end = 0\n    before_parts = []\n    normalized = []\n    for index, item in enumerate(edits):\n        if not isinstance(item, dict):\n            raise ValueError(\"Invalid content edit at index \" + str(index))\n        offset, old, new = item.get(\"offset\"), item.get(\"old\"), item.get(\"new\")\n        if isinstance(offset, bool) or not isinstance(offset, int) or offset < 0:\n            raise ValueError(\"Invalid original byte offset at edit \" + str(index))\n        if not isinstance(old, str) or not isinstance(new, str) or old == new:\n            raise ValueError(\"Invalid or ineffective content edit at index \" + str(index))\n        old_bytes, new_bytes = old.encode(\"utf-8\"), new.encode(\"utf-8\")\n        if index and offset < previous_end:\n            raise ValueError(\"Overlapping or unordered content edits\")\n        after_offset = offset + delta\n        if after_offset < cursor or after_offset > len(after):\n            raise ValueError(\"Content edit offset is outside the current payload\")\n        if after[after_offset:after_offset + len(new_bytes)] != new_bytes:\n            raise ValueError(\"Current bytes do not match declared replacement at edit \" + str(index))\n        before_parts.extend((after[cursor:after_offset], old_bytes))\n        cursor = after_offset + len(new_bytes)\n        delta += len(new_bytes) - len(old_bytes)\n        previous_end = offset + len(old_bytes)\n        normalized.append((offset, old_bytes, new_bytes))\n    before_parts.append(after[cursor:])\n    before = b\"\".join(before_parts)\n    cursor = 0\n    replay = []\n    for offset, old, new in normalized:\n        if before[offset:offset + len(old)] != old:\n            raise ValueError(\"Recovered bytes do not match declared original fragment\")\n        replay.extend((before[cursor:offset], new))\n        cursor = offset + len(old)\n    replay.append(before[cursor:])\n    if b\"\".join(replay) != after:\n        raise ValueError(\"Content edit forward replay does not recover current bytes\")\n    return before\n"
ACTUAL_RESTORE_EDITS_PIN = {"bytes":2490,"sha256":"6e7d90874a2efbf1d0e896e8afe4307d80086b72e012b4960b0eaa5c806374e7","git_blob":"4273c35ff971f344a8bbda95a87d2c6442dbd997"}
# Exact reviewed dbe tooling after-row; the first failed row remains separately retained.
ACTUAL_TOOLING_AFTER_ROW = "    {\n      \"path\": \"tools/test_checkpoint_migration.py\",\n      \"mode\": \"100644\",\n      \"blob\": \"b5f74ed0bdbb10d1d3508f435608ca1ba6b2fecc\",\n      \"reason\": \"Add the exact reviewed migration validator, regression test, or immutable original fixture from the frozen infrastructure source.\",\n      \"provenance\": {\n        \"source_commit\": \"0deccdd8faef27e657e03e0c4bf8308c72faf250\",\n        \"source_tree\": \"103a3eceaa52091cb4c2e6128dce58ce7cdda2be\",\n        \"initial_frozen_source_commit\": \"04e4dd9ae65bc859f94338688362d3f1be5d683e\",\n        \"reviewed_descendants\": [\n          {\n            \"commit\": \"db77b63d30fd123b1e41b0fd2a51e9e1524a8b92\",\n            \"parent\": \"04e4dd9ae65bc859f94338688362d3f1be5d683e\",\n            \"tree\": \"41cc6f284e13f375785a035d8db231427abf631d\",\n            \"changed_paths\": [\n              \".github/workflows/verify.yml\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/explicit-history-layout-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/layout-bound-historical-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/tooling-frozen-source-manifest.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/tooling-source-freeze-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/unchanged-native-gate-tail.json\",\n              \"docs/audit/migrations/verification-route/ci-runtime-helper-authoring-receipt.json\",\n              \"docs/audit/migrations/verification-route/ci-runtime-helper-exact-lean-pin-receipt.json\",\n              \"docs/audit/migrations/verification-route/ci-runtime-helper-tests-exact-lean-pin.log\",\n              \"docs/audit/migrations/verification-route/ci-runtime-helper-tests.log\",\n              \"docs/audit/migrations/verification-route/import_source_bundle.original.py\",\n              \"docs/audit/migrations/verification-route/import_source_bundle.py\",\n              \"docs/audit/migrations/verification-route/prepare_runtime.py\",\n              \"docs/audit/migrations/verification-route/publish_candidate.py\",\n              \"docs/audit/migrations/verification-route/run_phase.py\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/boundary-tests.json\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/boundary-tests.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/fetch-failure-before-effects.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/follow-tags-probe.json\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/follow-tags-probe.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/follow-tags-regression-before-fix.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/input-identities.json\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/multiple-carrier-import.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/non-fast-forward-publication.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/original-inputs/import_source_bundle.py\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/original-inputs/publish_candidate.py\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/original-inputs/test_import_source_bundle.py\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/original-inputs/test_publish_candidate.py\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/push-failure-before-effects.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/review-receipt.json\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/supplied-tests.json\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/supplied-tests.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/test_transport_boundaries.py\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/tests-after-follow-tags-fix.json\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/tests-after-follow-tags-fix.log\",\n              \"docs/audit/migrations/verification-route/source-transport-review107/transport-expected-tree-mismatch.log\",\n              \"docs/audit/migrations/verification-route/subject-migration-workflow-authoring-receipt.json\",\n              \"docs/audit/migrations/verification-route/subject-migration-workflow-tests.log\",\n              \"docs/audit/migrations/verification-route/subject-migration.original.yml\",\n              \"docs/audit/migrations/verification-route/subject-migration.yml.in\",\n              \"docs/audit/migrations/verification-route/test_ci_runtime_helpers.py\",\n              \"docs/audit/migrations/verification-route/test_import_source_bundle.py\",\n              \"docs/audit/migrations/verification-route/test_publish_candidate.py\",\n              \"docs/audit/migrations/verification-route/test_subject_migration_workflow.py\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/after-identities.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/before-identities.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/checkpoint_history.py\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/focused-checks.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/history-inputs-list.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/history-list.log\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/history-tests.log\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/recorded-history-coverage.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/review-receipt.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/source-manifest-inventory.json\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/subject-migration.yml.in\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/test_checkpoint_history.py\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/test_subject_migration_workflow.py\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/verify.yml\",\n              \"docs/audit/migrations/verification-route/workflow-history-review107/workflow-tests.log\",\n              \"tools/check_repository_layout.py\",\n              \"tools/migration_reference_rewrite.py\",\n              \"tools/test_migration_reference_rewrite.py\",\n              \"tools/test_repository_layout.py\"\n            ]\n          },\n          {\n            \"commit\": \"b35e526c8eda856bf41ca945806a831eae487a1a\",\n            \"parent\": \"db77b63d30fd123b1e41b0fd2a51e9e1524a8b92\",\n            \"tree\": \"1783b768b92930393fd7758591168c626c7eeb73\",\n            \"changed_paths\": [\n              \"docs/audit/migrations/reviews/verification-infrastructure/layout-literal-sprint-tests.log\",\n              \"docs/audit/migrations/verification-route/prepare_runtime.py\",\n              \"docs/audit/migrations/verification-route/runtime-cache-binding/authoring-receipt.json\",\n              \"docs/audit/migrations/verification-route/runtime-cache-binding/original-inputs/prepare_runtime.py\",\n              \"docs/audit/migrations/verification-route/runtime-cache-binding/original-inputs/test_ci_runtime_helpers.py\",\n              \"docs/audit/migrations/verification-route/runtime-cache-binding/tests.log\",\n              \"docs/audit/migrations/verification-route/test_ci_runtime_helpers.py\",\n              \"tools/check_repository_layout.py\",\n              \"tools/test_repository_layout.py\"\n            ]\n          },\n          {\n            \"commit\": \"b8a3ac7a56a9c9bf80e75032743495e9f1bb715a\",\n            \"parent\": \"b35e526c8eda856bf41ca945806a831eae487a1a\",\n            \"tree\": \"964eb608781b36235e9b618ffe9355a415b8df23\",\n            \"changed_paths\": [\n              \".github/workflows/prepare-branch-consolidation.yml\",\n              \".github/workflows/retire-consolidated-branches.yml\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/canonical-live-paths.patch\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/code-only-focused-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/code-only-receipt.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/focused-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/independent-review/after-identities.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/independent-review/before-identities.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/independent-review/patch-checks.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/independent-review/review-receipt.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/patch-validation.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/remote-source-identities.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/retirement-guard-packet.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/retirement-guard-receipt.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/retirement-guard-review.tar.gz\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/retirement-guard.patch\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/branch-retention/reviewed-source-delta.patch\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/README.md\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/after/tools/checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/after/tools/test_checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/before/tools/checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/before/tools/test_checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/checkpoint-history-followup.patch\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/evidence/aaec-right-gate-original.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/evidence/applied-patch-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/evidence/exact-original-manifest-probe.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/evidence/focused-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/evidence/original-aaec-regression.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/evidence/patch-checks.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/input-guards.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-inputs/repair-receipt.json\",\n              \"tools/checkpoint_history.py\",\n              \"tools/reconcile_consolidated_branches.py\",\n              \"tools/retire_consolidated_branches.py\",\n              \"tools/test_checkpoint_history.py\",\n              \"tools/test_reconcile_consolidated_branches.py\",\n              \"tools/test_retire_consolidated_branches.py\"\n            ]\n          },\n          {\n            \"commit\": \"56804890dc0a1108bd5b2ba66fcf05afa63e61f7\",\n            \"parent\": \"b8a3ac7a56a9c9bf80e75032743495e9f1bb715a\",\n            \"tree\": \"b9b34d960fc99298d107af3ac375d9f321c8e3f0\",\n            \"changed_paths\": [\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/after/tools/checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/after/tools/test_checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/authoring-receipt.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/before/tools/checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/before/tools/test_checkpoint_history.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-independent-rereview.tar.gz\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review-v2/focused-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review-v2/review-receipt.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review-v2/role-precedence-probes.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review-v2/role-precedence-probes.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review-v2/role-precedence-probes.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review/focused-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review/review-receipt.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review/role-precedence-probes.json\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review/role-precedence-probes.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/history-collector-review/role-precedence-probes.py\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/precedence-fix.patch\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/history-precedence-correction/tests.log\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/authoring-receipt.json\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/original-inputs/prepare_runtime.py\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/original-inputs/subject-migration.yml.in\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/original-inputs/test_ci_runtime_helpers.py\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/original-inputs/test_subject_migration_workflow.py\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/tests-corrected.log\",\n              \"docs/audit/migrations/verification-route/compiler-selector-fix/tests.log\",\n              \"docs/audit/migrations/verification-route/prepare_runtime.py\",\n              \"docs/audit/migrations/verification-route/subject-migration.yml.in\",\n              \"docs/audit/migrations/verification-route/test_ci_runtime_helpers.py\",\n              \"docs/audit/migrations/verification-route/test_subject_migration_workflow.py\",\n              \"tools/checkpoint_history.py\",\n              \"tools/test_checkpoint_history.py\"\n            ]\n          },\n          {\n            \"commit\": \"0deccdd8faef27e657e03e0c4bf8308c72faf250\",\n            \"parent\": \"56804890dc0a1108bd5b2ba66fcf05afa63e61f7\",\n            \"tree\": \"103a3eceaa52091cb4c2e6128dce58ce7cdda2be\",\n            \"changed_paths\": [\n              \"docs/audit/migrations/reviews/verification-infrastructure/tooling-followup-all-tests.log\",\n              \"docs/audit/migrations/reviews/verification-infrastructure/tooling-followup-test-receipt.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/candidate_source_receipt.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/composed-tests.log\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/composition-receipt.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/evidence.zip\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/independent_root_review.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/materialization-receipt.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/original-run_phase.py\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/original-workflow-tests.py\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/original_failure_summary.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/review_packet.json\",\n              \"docs/audit/migrations/verification-route/phase-runner-fix/run_phase_fix.patch\",\n              \"docs/audit/migrations/verification-route/run_phase.py\",\n              \"docs/audit/migrations/verification-route/test_subject_migration_workflow.py\"\n            ]\n          }\n        ],\n        \"source_receipt_sha256\": \"20fe155d8e289abfc7cbebed860fe97cef628aa95bbc47b3183b8a8af0c902c6\"\n      },\n      \"migration_fragment\": \"external-inputs/own-infrastructure.json\",\n      \"bytes\": 52473,\n      \"sha256\": \"7ef6c5af422ad277ed4b94d44f441f7b792102ab6e1a0807143f598c20cbf145\",\n      \"source_preservation_followups\": [\n        {\n          \"kind\": \"inactive-candidate-recovered-tooling-source\",\n          \"scope\": \"tools/test_checkpoint_migration.py\",\n          \"original_baseline_commit\": \"517b895d18591aaa1fb7730d1e016de89cc23153\",\n          \"candidate_source_boundary\": \"5d01bc927bd0418db4c7052d1bf5b564436ba21f\",\n          \"prior_row\": {\n            \"json_pointer\": \"/new_files/340\",\n            \"bytes\": 18547,\n            \"sha256\": \"1cd2fd742b657be98d96fdcdcf785c1912d82c2fd837d3dff4a0049399724798\",\n            \"git_blob\": \"3f5494f3264670872fa1d18ac88274d6d3b4e9ba\"\n          },\n          \"prior_payload\": {\n            \"bytes\": 30475,\n            \"sha256\": \"5b44ad0e021663c1c12d339e01abdce8f37da680d57ad974a7f505a84f35d1bb\",\n            \"git_blob\": \"87ddd7bb235abaf5708f1213733c33eba6951ea8\",\n            \"mode\": \"100644\"\n          },\n          \"final_payload\": {\n            \"bytes\": 52052,\n            \"sha256\": \"f32986f223893226815f67381fe21a64f1902a485d222e414946d2ff5cef12b2\",\n            \"git_blob\": \"77b8413f430f8329e443029556d1922c2cdd8956\",\n            \"mode\": \"100644\"\n          },\n          \"forward_content_edits\": [\n            {\n              \"offset\": 275,\n              \"old\": \"\",\n              \"new\": \"import checkpoint_history\\n\"\n            },\n            {\n              \"offset\": 354,\n              \"old\": \"\",\n              \"new\": \"# Exact production provenance rows; runtime fixtures below rebind only their\\n# test repository identities and payloads, never the production source records.\\n_POST_BASELINE_EXAMPLES = json.loads(r'''[\\n  {\\n    \\\"component\\\": \\\"report37\\\",\\n    \\\"row\\\": {\\n      \\\"path\\\": \\\"reports/boundaries/uniform-caps/right-three-cell-prefix-report-publication/manifest.json\\\",\\n      \\\"blob\\\": \\\"fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523\\\",\\n      \\\"sha256\\\": \\\"42b0394efc6424fa440e8c76885e64707b9a4c5fc28f847510632ccc3046c9cb\\\",\\n      \\\"bytes\\\": 79301,\\n      \\\"mode\\\": \\\"100644\\\",\\n      \\\"reason\\\": \\\"Exact post-baseline intake of the reviewed report37-payloads; original bytes and execution status are preserved.\\\",\\n      \\\"source_commit\\\": \\\"83e285b487a66b69104602da4a66ecec01b29b4c\\\",\\n      \\\"reference_policy\\\": \\\"historical\\\",\\n      \\\"immutable_evidence\\\": true,\\n      \\\"post_baseline_origin\\\": {\\n        \\\"source_commit\\\": \\\"f9cbfe341d87397c2d486840eae0f3d1d044b398\\\",\\n        \\\"source_path\\\": \\\"reports/research/AAECPrefixThreeReportIntake01/manifest.json\\\",\\n        \\\"source_blob\\\": \\\"fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523\\\",\\n        \\\"source_mode\\\": \\\"100644\\\",\\n        \\\"component_commit\\\": \\\"83e285b487a66b69104602da4a66ecec01b29b4c\\\",\\n        \\\"component_tree\\\": \\\"309ef4919f03df44e28db384984e309d6f18b050\\\",\\n        \\\"reference_policy\\\": \\\"historical\\\",\\n        \\\"original_execution_context\\\": \\\"Storage/reference snapshot: f9cbfe341d87397c2d486840eae0f3d1d044b398; original execution identities, statuses, source pins, archive-member names, helper guards, and original-path contracts remain authoritative and unchanged.\\\"\\n      }\\n    },\\n    \\\"schema\\\": \\\"p196.prefix3_reports.no_ref_input.v1\\\",\\n    \\\"status\\\": null,\\n    \\\"reference_target\\\": \\\"../../../.github/workflows/verify.yml\\\"\\n  },\\n  {\\n    \\\"component\\\": \\\"research77\\\",\\n    \\\"row\\\": {\\n      \\\"path\\\": \\\"research/boundaries/seam228/root-prefix-17-4-13-5-closing-prefix-8-5-6-twelve-edge-integration-20261223/completed/source_manifest.json\\\",\\n      \\\"blob\\\": \\\"0b8858bab06a87b48637f056db29c99413feb4ef\\\",\\n      \\\"sha256\\\": \\\"1c53f998e85f92cdc8e0983ef1354547931289adfbddd93d07426c52651b83a0\\\",\\n      \\\"bytes\\\": 8296,\\n      \\\"mode\\\": \\\"100644\\\",\\n      \\\"reason\\\": \\\"Exact post-baseline intake of the reviewed research77-payloads; original bytes and execution status are preserved.\\\",\\n      \\\"source_commit\\\": \\\"6537168e55ec00c67fce3b86f9f2c602b8157903\\\",\\n      \\\"reference_policy\\\": \\\"historical\\\",\\n      \\\"immutable_evidence\\\": true,\\n      \\\"post_baseline_origin\\\": {\\n        \\\"source_commit\\\": \\\"8a17c5b481aa8e5d06f07f19143caad9594c6506\\\",\\n        \\\"source_path\\\": \\\"research/checkpoints/d64b-whole5-twelve856-main-20261223/completed/source_manifest.json\\\",\\n        \\\"source_blob\\\": \\\"0b8858bab06a87b48637f056db29c99413feb4ef\\\",\\n        \\\"source_mode\\\": \\\"100644\\\",\\n        \\\"component_commit\\\": \\\"6537168e55ec00c67fce3b86f9f2c602b8157903\\\",\\n        \\\"component_tree\\\": \\\"7c9eea483982da2c18fda7c369218af98adc494f\\\",\\n        \\\"reference_policy\\\": \\\"historical\\\",\\n        \\\"original_execution_context\\\": \\\"Exact frozen context retained in the Seam228 component manifest; storage identity is not fresh execution acceptance.\\\"\\n      }\\n    },\\n    \\\"schema\\\": \\\"p196-completed-main-evidence-files-v1\\\",\\n    \\\"status\\\": \\\"CANONICAL_GATE_AND_INDEPENDENT_ACTUAL_REVIEW_PASS\\\",\\n    \\\"reference_target\\\": \\\"../COMPLETED.md\\\"\\n  }\\n]''')\\n\\n\\n\"\n            },\n            {\n              \"offset\": 30427,\n              \"old\": \"\",\n              \"new\": \"    def post_baseline_fixture(self, *, bad_digest=False):\\n        \\\"\\\"\\\"Use both real filename/reference shapes in isolated actual Git contexts.\\\"\\\"\\\"\\n        fixtures, initial = [], {}\\n        for index, example in enumerate(_POST_BASELINE_EXAMPLES):\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n            target = example[\\\"reference_target\\\"]\\n            probe = os.path.normpath((Path(old).parent / target).as_posix())\\n            initial[probe] = (\\\"fixed baseline \\\" + str(index) + \\\"\\\\n\\\").encode()\\n            fixtures.append({\\\"source_path\\\": old, \\\"canonical_path\\\": example[\\\"row\\\"][\\\"path\\\"],\\n                             \\\"target\\\": target, \\\"probe\\\": probe, \\\"example\\\": example})\\n        self.baseline(initial)\\n        for index, fixture in enumerate(fixtures):\\n            original = (\\\"original post-baseline payload \\\" + str(index) + \\\"\\\\n\\\").encode()\\n            fixture[\\\"original_probe\\\"] = original\\n            self.put(fixture[\\\"probe\\\"], original)\\n            expected = b\\\"preserved original mismatch\\\\n\\\" if bad_digest and index == 1 else original\\n            value = {\\\"schema\\\": fixture[\\\"example\\\"][\\\"schema\\\"],\\n                     \\\"files\\\": {fixture[\\\"target\\\"]: {\\n                         \\\"sha256\\\": hashlib.sha256(expected).hexdigest(), \\\"bytes\\\": len(original)}}}\\n            if fixture[\\\"example\\\"][\\\"status\\\"] is not None:\\n                value[\\\"status\\\"] = fixture[\\\"example\\\"][\\\"status\\\"]\\n            raw = json.dumps(value, indent=2).encode()\\n            fixture[\\\"raw\\\"] = raw\\n            self.put(fixture[\\\"source_path\\\"], raw)\\n            self.git(\\\"add\\\", \\\"--all\\\")\\n            self.git(\\\"-c\\\", \\\"user.name=Fixture\\\", \\\"-c\\\", \\\"user.email=fixture@example.invalid\\\",\\n                     \\\"commit\\\", \\\"--quiet\\\", \\\"-m\\\", \\\"original post-baseline context \\\" + str(index))\\n            fixture[\\\"source_commit\\\"] = self.git(\\\"rev-parse\\\", \\\"HEAD\\\").decode().strip()\\n        for index, fixture in enumerate(fixtures):\\n            self.put(fixture[\\\"probe\\\"], initial[fixture[\\\"probe\\\"]])\\n            new_probe = \\\"tools/post-baseline-fixture/current-\\\" + str(index) + \\\".txt\\\"\\n            current_probe = (\\\"different current payload \\\" + str(index) + \\\"\\\\n\\\").encode()\\n            self.move(fixture[\\\"probe\\\"], new_probe, current_probe, policy=\\\"live\\\")\\n            fixture.update(current_probe_path=new_probe, current_probe=current_probe)\\n            destination = self.root / fixture[\\\"canonical_path\\\"]\\n            destination.parent.mkdir(parents=True, exist_ok=True)\\n            (self.root / fixture[\\\"source_path\\\"]).rename(destination)\\n        self.git(\\\"add\\\", \\\"--all\\\")\\n        self.git(\\\"-c\\\", \\\"user.name=Fixture\\\", \\\"-c\\\", \\\"user.email=fixture@example.invalid\\\",\\n                 \\\"commit\\\", \\\"--quiet\\\", \\\"-m\\\", \\\"separate destination component\\\")\\n        component = self.git(\\\"rev-parse\\\", \\\"HEAD\\\").decode().strip()\\n        component_tree = self.git(\\\"rev-parse\\\", \\\"HEAD^{tree}\\\").decode().strip()\\n        self.document[\\\"new_files\\\"] = []\\n        for fixture in fixtures:\\n            row = json.loads(json.dumps(fixture[\\\"example\\\"][\\\"row\\\"]))\\n            row.update(blob=git_blob(fixture[\\\"raw\\\"]), bytes=len(fixture[\\\"raw\\\"]),\\n                       sha256=hashlib.sha256(fixture[\\\"raw\\\"]).hexdigest(),\\n                       source_commit=component,\\n                       reason=\\\"Hermetic identity fixture derived from the exported provenance row.\\\")\\n            row[\\\"post_baseline_origin\\\"].update(\\n                source_commit=fixture[\\\"source_commit\\\"], source_blob=row[\\\"blob\\\"],\\n                component_commit=component, component_tree=component_tree,\\n                original_execution_context=\\\"Hermetic test identities; no production acceptance claim.\\\")\\n            self.document[\\\"new_files\\\"].append(row)\\n        self.save_migration()\\n        return fixtures, component\\n\\n    def test_post_baseline_real_rows_use_separate_original_contexts(self):\\n        fixtures, component = self.post_baseline_fixture()\\n        original = audit_checkpoints._run_snapshot\\n        observed = []\\n        by_old = {fixture[\\\"source_path\\\"]: fixture for fixture in fixtures}\\n\\n        def inspect(*args, **kwargs):\\n            if audit_checkpoints.ROOT != self.root:\\n                self.assertFalse(args[0])\\n                self.assertFalse(kwargs[\\\"include_summary\\\"])\\n                self.assertEqual(len(kwargs[\\\"selected_manifests\\\"]), 1)\\n                old = next(iter(kwargs[\\\"selected_manifests\\\"]))\\n                fixture = by_old[old]\\n                view = audit_checkpoints.ROOT\\n                self.assertEqual(kwargs[\\\"validator_roles\\\"], {old: old})\\n                self.assertEqual((view / old).read_bytes(), fixture[\\\"raw\\\"])\\n                self.assertEqual((view / fixture[\\\"probe\\\"]).read_bytes(), fixture[\\\"original_probe\\\"])\\n                self.assertFalse(os.path.samefile(view / old, self.root / fixture[\\\"canonical_path\\\"]))\\n                observed.append(view)\\n            return original(*args, **kwargs)\\n\\n        with patch.object(audit_checkpoints, \\\"_run_snapshot\\\", side_effect=inspect):\\n            result = self.audit()\\n        self.assertEqual(result[\\\"failure_count\\\"], 0, result)\\n        self.assertEqual(result[\\\"post_baseline_historical_manifest_count\\\"], 2)\\n        self.assertEqual(result[\\\"baseline_historical_manifest_count\\\"], 0)\\n        self.assertEqual(result[\\\"current_manifest_count\\\"], 0)\\n        self.assertEqual(len(observed), 2)\\n        self.assertTrue(all(not view.exists() for view in observed))\\n        for fixture in fixtures:\\n            row = next(row for row in result[\\\"records\\\"]\\n                       if row[\\\"manifest\\\"] == fixture[\\\"canonical_path\\\"])\\n            self.assertEqual(row[\\\"original_validator_path\\\"], fixture[\\\"source_path\\\"])\\n            self.assertEqual(row[\\\"snapshot_commit\\\"], fixture[\\\"source_commit\\\"])\\n            self.assertNotEqual(row[\\\"snapshot_commit\\\"], component)\\n            self.assertEqual(row[\\\"migration_baseline_commit\\\"], self.document[\\\"base_commit\\\"])\\n            self.assertEqual(row[\\\"snapshot_path\\\"], fixture[\\\"probe\\\"])\\n            self.assertIn(\\\"..\\\", row[\\\"original_resolved_path\\\"])\\n            self.assertEqual(row[\\\"resolved_path\\\"], fixture[\\\"current_probe_path\\\"])\\n            self.assertEqual(row[\\\"snapshot_sha256\\\"], hashlib.sha256(fixture[\\\"original_probe\\\"]).hexdigest())\\n            self.assertEqual(row[\\\"actual_sha256\\\"], hashlib.sha256(fixture[\\\"current_probe\\\"]).hexdigest())\\n            self.assertNotEqual(row[\\\"snapshot_sha256\\\"], row[\\\"actual_sha256\\\"])\\n            self.assertEqual(row[\\\"verification_scope\\\"], \\\"historical-post-baseline-only\\\")\\n            self.assertEqual(row[\\\"status\\\"], \\\"verified-historical-git\\\")\\n            self.assertFalse(row[\\\"current_source_acceptance_claimed\\\"])\\n\\n    def test_post_baseline_missing_or_live_policy_keeps_current_scope(self):\\n        self.post_baseline_fixture()\\n        original = json.loads(json.dumps(self.document))\\n        for variant in (\\\"unlisted\\\", \\\"no-origin\\\", \\\"no-policy\\\", \\\"live\\\", \\\"not-immutable\\\",\\n                        \\\"integer-immutable\\\", \\\"live-origin\\\"):\\n            with self.subTest(variant=variant):\\n                self.document = json.loads(json.dumps(original))\\n                if variant == \\\"unlisted\\\":\\n                    self.document[\\\"new_files\\\"] = []\\n                for row in self.document[\\\"new_files\\\"]:\\n                    if variant == \\\"no-origin\\\":\\n                        row.pop(\\\"post_baseline_origin\\\")\\n                    elif variant == \\\"no-policy\\\":\\n                        row.pop(\\\"reference_policy\\\")\\n                    elif variant == \\\"live\\\":\\n                        row[\\\"reference_policy\\\"] = \\\"live\\\"\\n                    elif variant == \\\"not-immutable\\\":\\n                        row[\\\"immutable_evidence\\\"] = False\\n                    elif variant == \\\"integer-immutable\\\":\\n                        row[\\\"immutable_evidence\\\"] = 1\\n                    elif variant == \\\"live-origin\\\":\\n                        row[\\\"post_baseline_origin\\\"][\\\"reference_policy\\\"] = \\\"live\\\"\\n                self.save_migration()\\n                result = self.audit()\\n                self.assertEqual(result[\\\"post_baseline_historical_manifest_count\\\"], 0, result)\\n                self.assertEqual(result[\\\"current_manifest_count\\\"], 2)\\n                self.assertGreater(result[\\\"failure_count\\\"], 0)\\n                self.assertTrue(all(row[\\\"verification_scope\\\"] == \\\"physical-current-tree\\\"\\n                                    for row in result[\\\"records\\\"]))\\n\\n    def test_post_baseline_unbound_metadata_fails_before_any_snapshot(self):\\n        self.post_baseline_fixture()\\n        original = json.loads(json.dumps(self.document))\\n        cases = (\\n            (\\\"source_commit\\\", \\\"abc\\\"),\\n            (\\\"source_commit\\\", True),\\n            (\\\"source_commit\\\", original[\\\"new_files\\\"][0][\\\"blob\\\"]),\\n            (\\\"source_commit\\\", self.document[\\\"base_commit\\\"]),\\n            (\\\"source_path\\\", \\\"../manifest.json\\\"),\\n            (\\\"source_path\\\", \\\"/manifest.json\\\"),\\n            (\\\"source_path\\\", \\\"reports//manifest.json\\\"),\\n            (\\\"source_path\\\", \\\"reports/absent/manifest.json\\\"),\\n            (\\\"source_blob\\\", \\\"0\\\" * 40),\\n            (\\\"source_mode\\\", \\\"100755\\\"),\\n        )\\n        for field, value in cases:\\n            with self.subTest(field=field, value=value):\\n                self.document = json.loads(json.dumps(original))\\n                self.document[\\\"new_files\\\"][0][\\\"post_baseline_origin\\\"][field] = value\\n                self.save_migration()\\n                with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n                    result = self.audit()\\n                snapshot.assert_not_called()\\n                self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n        for field, value in ((\\\"sha256\\\", \\\"0\\\" * 64), (\\\"bytes\\\", True), (\\\"bytes\\\", 1)):\\n            with self.subTest(current_field=field):\\n                self.document = json.loads(json.dumps(original))\\n                self.document[\\\"new_files\\\"][0][field] = value\\n                self.save_migration()\\n                with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n                    result = self.audit()\\n                snapshot.assert_not_called()\\n                self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n\\n    def test_post_baseline_changed_body_cannot_repin_itself_as_frozen(self):\\n        fixtures, _ = self.post_baseline_fixture()\\n        row = self.document[\\\"new_files\\\"][0]\\n        changed = fixtures[0][\\\"raw\\\"] + b\\\"\\\\n\\\"\\n        self.put(row[\\\"path\\\"], changed)\\n        row.update(blob=git_blob(changed), sha256=hashlib.sha256(changed).hexdigest(), bytes=len(changed))\\n        row[\\\"post_baseline_origin\\\"][\\\"source_blob\\\"] = row[\\\"blob\\\"]\\n        self.save_migration()\\n        with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n            result = self.audit()\\n        snapshot.assert_not_called()\\n        self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n        self.assertTrue(any(\\\"exact commit\\\" in error for error in result[\\\"migration_errors\\\"]))\\n\\n    def test_post_baseline_original_failure_is_not_promoted(self):\\n        fixtures, _ = self.post_baseline_fixture(bad_digest=True)\\n        result = self.audit()\\n        row = next(row for row in result[\\\"records\\\"] if row[\\\"manifest\\\"] == fixtures[1][\\\"canonical_path\\\"])\\n        self.assertEqual(result[\\\"failure_count\\\"], 1, result)\\n        self.assertEqual(row[\\\"status\\\"], \\\"digest-mismatch\\\")\\n        self.assertEqual(row[\\\"historical_status\\\"], \\\"digest-mismatch\\\")\\n        self.assertEqual(row[\\\"snapshot_commit\\\"], fixtures[1][\\\"source_commit\\\"])\\n        self.assertFalse(row[\\\"current_source_acceptance_claimed\\\"])\\n\\n    def test_post_baseline_generated_claim_cannot_select_original_execution(self):\\n        self.post_baseline_fixture()\\n        self.document[\\\"new_files\\\"][0][\\\"post_baseline_origin\\\"][\\\"source_path\\\"] = audit_checkpoints.GENERATED_MANIFEST\\n        self.save_migration()\\n        with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n            result = self.audit(verify_generated=True)\\n        snapshot.assert_not_called()\\n        self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n        self.assertTrue(any(\\\"Generated inputs\\\" in error for error in result[\\\"migration_errors\\\"]))\\n\\n    def test_post_baseline_result_normalization_cannot_escape_original_tree(self):\\n        for example in _POST_BASELINE_EXAMPLES:\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n            produced = (Path(old).parent / example[\\\"reference_target\\\"]).as_posix()\\n            self.assertEqual(checkpoint_migration._post_baseline_original_path(produced),\\n                             os.path.normpath(produced))\\n        for name in (\\\"../outside\\\", \\\"a/../../outside\\\", \\\"/outside\\\", \\\"a\\\\\\\\outside\\\",\\n                     \\\"a//outside\\\", \\\"a/\\\\0outside\\\"):\\n            with self.subTest(path=name), self.assertRaises(ValueError):\\n                checkpoint_migration._post_baseline_original_path(name)\\n\\n    def test_post_baseline_history_prefetch_uses_nested_original_commit(self):\\n        production = {\\\"moves\\\": [], \\\"new_files\\\": [example[\\\"row\\\"] for example in _POST_BASELINE_EXAMPLES]}\\n        roles = checkpoint_history.selected_manifests(\\n            production, {row[\\\"path\\\"] for row in production[\\\"new_files\\\"]})\\n        origins = checkpoint_history.post_baseline_origins(production, frozen_only=True)\\n        for row in production[\\\"new_files\\\"]:\\n            self.assertEqual(roles[row[\\\"path\\\"]], row[\\\"post_baseline_origin\\\"][\\\"source_path\\\"])\\n            self.assertEqual(origins[row[\\\"path\\\"]][\\\"source_commit\\\"],\\n                             row[\\\"post_baseline_origin\\\"][\\\"source_commit\\\"])\\n            self.assertNotEqual(origins[row[\\\"path\\\"]][\\\"source_commit\\\"], row[\\\"source_commit\\\"])\\n        fixtures, component = self.post_baseline_fixture()\\n        constants = (\\\"COMPACT21_RECOVERY_SOURCE = \\\" + repr(\\\"1\\\" * 40) + \\\"\\\\n\\\"\\n                     \\\"HISTORICAL_TRANSPORT_BINDINGS = {}\\\\n\\\"\\n                     \\\"HISTORICAL_CHECKPOINT_DOCUMENTS = {}\\\\n\\\"\\n                     \\\"STRICT_PACKET_SCHEMAS = {'fixture-strict'}\\\\n\\\"\\n                     \\\"GENERATED_MANIFEST = \\\" + repr(audit_checkpoints.GENERATED_MANIFEST) + \\\"\\\\n\\\")\\n        self.put(\\\"tools/audit_checkpoints.py\\\", constants.encode())\\n        # Non-manifest frozen payloads also need the commits validated by the\\n        # adapter; ordinary nested commit-looking fields confer no such role.\\n        old_note, new_note = \\\"research/original-context/note.json\\\", \\\"research/retained-context/note.json\\\"\\n        raw = b\\\"{}\\\\n\\\"\\n        self.put(old_note, raw)\\n        self.git(\\\"add\\\", \\\"--all\\\")\\n        self.git(\\\"-c\\\", \\\"user.name=Fixture\\\", \\\"-c\\\", \\\"user.email=fixture@example.invalid\\\",\\n                 \\\"commit\\\", \\\"--quiet\\\", \\\"-m\\\", \\\"original non-manifest frozen payload\\\")\\n        note_commit = self.git(\\\"rev-parse\\\", \\\"HEAD\\\").decode().strip()\\n        (self.root / new_note).parent.mkdir(parents=True, exist_ok=True)\\n        (self.root / old_note).rename(self.root / new_note)\\n        row = json.loads(json.dumps(self.document[\\\"new_files\\\"][0]))\\n        row.update(path=new_note, blob=git_blob(raw), sha256=hashlib.sha256(raw).hexdigest(), bytes=len(raw))\\n        row[\\\"post_baseline_origin\\\"].update(source_commit=note_commit, source_path=old_note,\\n                                          source_blob=git_blob(raw))\\n        self.document[\\\"new_files\\\"].append(row)\\n        self.save_migration()\\n        self.git(\\\"add\\\", \\\"--all\\\")\\n        commits = checkpoint_history.required_commits(self.root)\\n        self.assertTrue({fixture[\\\"source_commit\\\"] for fixture in fixtures} <= set(commits))\\n        self.assertIn(note_commit, commits)\\n        self.assertNotIn(component, commits)\\n        current_path = self.root / fixtures[0][\\\"canonical_path\\\"]\\n        original_raw = current_path.read_bytes()\\n        for changed in (\\\"valid-json-bytes\\\", \\\"executable-mode\\\"):\\n            with self.subTest(prefetch_change=changed):\\n                try:\\n                    if changed == \\\"valid-json-bytes\\\":\\n                        current_path.write_bytes(original_raw + b\\\"\\\\n\\\")\\n                    else:\\n                        current_path.chmod(0o755)\\n                    with self.assertRaisesRegex(ValueError, \\\"current identity differs\\\"):\\n                        checkpoint_history.required_commits(self.root)\\n                finally:\\n                    current_path.write_bytes(original_raw)\\n                    current_path.chmod(0o644)\\n\\n    def test_unbound_live_origin_cannot_alias_a_named_role_or_active_lean(self):\\n        self.post_baseline_fixture()\\n        lean = \\\"lean/P196/Current/PostBaselineFixture.lean\\\"\\n        raw = b\\\"-- representative current renamed Lean input\\\\n\\\"\\n        name = \\\"research/current-inputs/source_manifest.json\\\"\\n        manifest = self.receipt({lean: raw})\\n        self.put(lean, raw)\\n        self.put(name, manifest)\\n        self.document[\\\"new_files\\\"].extend([\\n            {\\\"path\\\": lean, \\\"blob\\\": git_blob(raw), \\\"mode\\\": \\\"100644\\\",\\n             \\\"reason\\\": \\\"Active current input has no historical exception.\\\"},\\n            {\\\"path\\\": name, \\\"blob\\\": git_blob(manifest), \\\"mode\\\": \\\"100644\\\",\\n             \\\"reason\\\": \\\"Unbound live-role negative fixture.\\\",\\n             \\\"reference_policy\\\": \\\"live\\\", \\\"immutable_evidence\\\": False,\\n             \\\"post_baseline_origin\\\": {\\n                 \\\"source_commit\\\": \\\"0\\\" * 40, \\\"source_path\\\": \\\"lean/lake-manifest.json\\\",\\n                 \\\"source_blob\\\": git_blob(manifest), \\\"source_mode\\\": \\\"100644\\\",\\n                 \\\"reference_policy\\\": \\\"live\\\"}}])\\n        self.save_migration()\\n        roles = checkpoint_history.selected_manifests(\\n            self.document, set(checkpoint_migration._inventory(self.root)))\\n        self.assertEqual(roles[name], name)\\n        self.assertNotIn(name, checkpoint_history.post_baseline_origins(\\n            self.document, frozen_only=True))\\n        result = self.audit()\\n        self.assertEqual(result[\\\"failure_count\\\"], 0, result)\\n        entry = next(row for row in result[\\\"manifests\\\"] if row[\\\"path\\\"] == name)\\n        self.assertEqual(entry[\\\"schema\\\"], \\\"relative file hash map\\\")\\n        self.assertEqual(entry[\\\"verification_scope\\\"], \\\"physical-current-tree\\\")\\n        self.assertNotEqual(entry.get(\\\"original_validator_path\\\"), \\\"lean/lake-manifest.json\\\")\\n        row = next(row for row in result[\\\"records\\\"] if row[\\\"manifest\\\"] == name)\\n        self.assertEqual(row[\\\"resolved_path\\\"], lean)\\n        self.assertEqual(row[\\\"actual_sha256\\\"], hashlib.sha256(raw).hexdigest())\\n        self.assertEqual(row[\\\"verification_scope\\\"], \\\"physical-current-tree\\\")\\n        self.assertNotIn(\\\"snapshot_commit\\\", row)\\n        self.assertEqual((self.root / lean).read_bytes(), raw)\\n\\n\"\n            }\n          ],\n          \"inverse_content_edits\": [\n            {\n              \"offset\": 275,\n              \"old\": \"import checkpoint_history\\n\",\n              \"new\": \"\"\n            },\n            {\n              \"offset\": 380,\n              \"old\": \"# Exact production provenance rows; runtime fixtures below rebind only their\\n# test repository identities and payloads, never the production source records.\\n_POST_BASELINE_EXAMPLES = json.loads(r'''[\\n  {\\n    \\\"component\\\": \\\"report37\\\",\\n    \\\"row\\\": {\\n      \\\"path\\\": \\\"reports/boundaries/uniform-caps/right-three-cell-prefix-report-publication/manifest.json\\\",\\n      \\\"blob\\\": \\\"fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523\\\",\\n      \\\"sha256\\\": \\\"42b0394efc6424fa440e8c76885e64707b9a4c5fc28f847510632ccc3046c9cb\\\",\\n      \\\"bytes\\\": 79301,\\n      \\\"mode\\\": \\\"100644\\\",\\n      \\\"reason\\\": \\\"Exact post-baseline intake of the reviewed report37-payloads; original bytes and execution status are preserved.\\\",\\n      \\\"source_commit\\\": \\\"83e285b487a66b69104602da4a66ecec01b29b4c\\\",\\n      \\\"reference_policy\\\": \\\"historical\\\",\\n      \\\"immutable_evidence\\\": true,\\n      \\\"post_baseline_origin\\\": {\\n        \\\"source_commit\\\": \\\"f9cbfe341d87397c2d486840eae0f3d1d044b398\\\",\\n        \\\"source_path\\\": \\\"reports/research/AAECPrefixThreeReportIntake01/manifest.json\\\",\\n        \\\"source_blob\\\": \\\"fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523\\\",\\n        \\\"source_mode\\\": \\\"100644\\\",\\n        \\\"component_commit\\\": \\\"83e285b487a66b69104602da4a66ecec01b29b4c\\\",\\n        \\\"component_tree\\\": \\\"309ef4919f03df44e28db384984e309d6f18b050\\\",\\n        \\\"reference_policy\\\": \\\"historical\\\",\\n        \\\"original_execution_context\\\": \\\"Storage/reference snapshot: f9cbfe341d87397c2d486840eae0f3d1d044b398; original execution identities, statuses, source pins, archive-member names, helper guards, and original-path contracts remain authoritative and unchanged.\\\"\\n      }\\n    },\\n    \\\"schema\\\": \\\"p196.prefix3_reports.no_ref_input.v1\\\",\\n    \\\"status\\\": null,\\n    \\\"reference_target\\\": \\\"../../../.github/workflows/verify.yml\\\"\\n  },\\n  {\\n    \\\"component\\\": \\\"research77\\\",\\n    \\\"row\\\": {\\n      \\\"path\\\": \\\"research/boundaries/seam228/root-prefix-17-4-13-5-closing-prefix-8-5-6-twelve-edge-integration-20261223/completed/source_manifest.json\\\",\\n      \\\"blob\\\": \\\"0b8858bab06a87b48637f056db29c99413feb4ef\\\",\\n      \\\"sha256\\\": \\\"1c53f998e85f92cdc8e0983ef1354547931289adfbddd93d07426c52651b83a0\\\",\\n      \\\"bytes\\\": 8296,\\n      \\\"mode\\\": \\\"100644\\\",\\n      \\\"reason\\\": \\\"Exact post-baseline intake of the reviewed research77-payloads; original bytes and execution status are preserved.\\\",\\n      \\\"source_commit\\\": \\\"6537168e55ec00c67fce3b86f9f2c602b8157903\\\",\\n      \\\"reference_policy\\\": \\\"historical\\\",\\n      \\\"immutable_evidence\\\": true,\\n      \\\"post_baseline_origin\\\": {\\n        \\\"source_commit\\\": \\\"8a17c5b481aa8e5d06f07f19143caad9594c6506\\\",\\n        \\\"source_path\\\": \\\"research/checkpoints/d64b-whole5-twelve856-main-20261223/completed/source_manifest.json\\\",\\n        \\\"source_blob\\\": \\\"0b8858bab06a87b48637f056db29c99413feb4ef\\\",\\n        \\\"source_mode\\\": \\\"100644\\\",\\n        \\\"component_commit\\\": \\\"6537168e55ec00c67fce3b86f9f2c602b8157903\\\",\\n        \\\"component_tree\\\": \\\"7c9eea483982da2c18fda7c369218af98adc494f\\\",\\n        \\\"reference_policy\\\": \\\"historical\\\",\\n        \\\"original_execution_context\\\": \\\"Exact frozen context retained in the Seam228 component manifest; storage identity is not fresh execution acceptance.\\\"\\n      }\\n    },\\n    \\\"schema\\\": \\\"p196-completed-main-evidence-files-v1\\\",\\n    \\\"status\\\": \\\"CANONICAL_GATE_AND_INDEPENDENT_ACTUAL_REVIEW_PASS\\\",\\n    \\\"reference_target\\\": \\\"../COMPLETED.md\\\"\\n  }\\n]''')\\n\\n\\n\",\n              \"new\": \"\"\n            },\n            {\n              \"offset\": 33670,\n              \"old\": \"    def post_baseline_fixture(self, *, bad_digest=False):\\n        \\\"\\\"\\\"Use both real filename/reference shapes in isolated actual Git contexts.\\\"\\\"\\\"\\n        fixtures, initial = [], {}\\n        for index, example in enumerate(_POST_BASELINE_EXAMPLES):\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n            target = example[\\\"reference_target\\\"]\\n            probe = os.path.normpath((Path(old).parent / target).as_posix())\\n            initial[probe] = (\\\"fixed baseline \\\" + str(index) + \\\"\\\\n\\\").encode()\\n            fixtures.append({\\\"source_path\\\": old, \\\"canonical_path\\\": example[\\\"row\\\"][\\\"path\\\"],\\n                             \\\"target\\\": target, \\\"probe\\\": probe, \\\"example\\\": example})\\n        self.baseline(initial)\\n        for index, fixture in enumerate(fixtures):\\n            original = (\\\"original post-baseline payload \\\" + str(index) + \\\"\\\\n\\\").encode()\\n            fixture[\\\"original_probe\\\"] = original\\n            self.put(fixture[\\\"probe\\\"], original)\\n            expected = b\\\"preserved original mismatch\\\\n\\\" if bad_digest and index == 1 else original\\n            value = {\\\"schema\\\": fixture[\\\"example\\\"][\\\"schema\\\"],\\n                     \\\"files\\\": {fixture[\\\"target\\\"]: {\\n                         \\\"sha256\\\": hashlib.sha256(expected).hexdigest(), \\\"bytes\\\": len(original)}}}\\n            if fixture[\\\"example\\\"][\\\"status\\\"] is not None:\\n                value[\\\"status\\\"] = fixture[\\\"example\\\"][\\\"status\\\"]\\n            raw = json.dumps(value, indent=2).encode()\\n            fixture[\\\"raw\\\"] = raw\\n            self.put(fixture[\\\"source_path\\\"], raw)\\n            self.git(\\\"add\\\", \\\"--all\\\")\\n            self.git(\\\"-c\\\", \\\"user.name=Fixture\\\", \\\"-c\\\", \\\"user.email=fixture@example.invalid\\\",\\n                     \\\"commit\\\", \\\"--quiet\\\", \\\"-m\\\", \\\"original post-baseline context \\\" + str(index))\\n            fixture[\\\"source_commit\\\"] = self.git(\\\"rev-parse\\\", \\\"HEAD\\\").decode().strip()\\n        for index, fixture in enumerate(fixtures):\\n            self.put(fixture[\\\"probe\\\"], initial[fixture[\\\"probe\\\"]])\\n            new_probe = \\\"tools/post-baseline-fixture/current-\\\" + str(index) + \\\".txt\\\"\\n            current_probe = (\\\"different current payload \\\" + str(index) + \\\"\\\\n\\\").encode()\\n            self.move(fixture[\\\"probe\\\"], new_probe, current_probe, policy=\\\"live\\\")\\n            fixture.update(current_probe_path=new_probe, current_probe=current_probe)\\n            destination = self.root / fixture[\\\"canonical_path\\\"]\\n            destination.parent.mkdir(parents=True, exist_ok=True)\\n            (self.root / fixture[\\\"source_path\\\"]).rename(destination)\\n        self.git(\\\"add\\\", \\\"--all\\\")\\n        self.git(\\\"-c\\\", \\\"user.name=Fixture\\\", \\\"-c\\\", \\\"user.email=fixture@example.invalid\\\",\\n                 \\\"commit\\\", \\\"--quiet\\\", \\\"-m\\\", \\\"separate destination component\\\")\\n        component = self.git(\\\"rev-parse\\\", \\\"HEAD\\\").decode().strip()\\n        component_tree = self.git(\\\"rev-parse\\\", \\\"HEAD^{tree}\\\").decode().strip()\\n        self.document[\\\"new_files\\\"] = []\\n        for fixture in fixtures:\\n            row = json.loads(json.dumps(fixture[\\\"example\\\"][\\\"row\\\"]))\\n            row.update(blob=git_blob(fixture[\\\"raw\\\"]), bytes=len(fixture[\\\"raw\\\"]),\\n                       sha256=hashlib.sha256(fixture[\\\"raw\\\"]).hexdigest(),\\n                       source_commit=component,\\n                       reason=\\\"Hermetic identity fixture derived from the exported provenance row.\\\")\\n            row[\\\"post_baseline_origin\\\"].update(\\n                source_commit=fixture[\\\"source_commit\\\"], source_blob=row[\\\"blob\\\"],\\n                component_commit=component, component_tree=component_tree,\\n                original_execution_context=\\\"Hermetic test identities; no production acceptance claim.\\\")\\n            self.document[\\\"new_files\\\"].append(row)\\n        self.save_migration()\\n        return fixtures, component\\n\\n    def test_post_baseline_real_rows_use_separate_original_contexts(self):\\n        fixtures, component = self.post_baseline_fixture()\\n        original = audit_checkpoints._run_snapshot\\n        observed = []\\n        by_old = {fixture[\\\"source_path\\\"]: fixture for fixture in fixtures}\\n\\n        def inspect(*args, **kwargs):\\n            if audit_checkpoints.ROOT != self.root:\\n                self.assertFalse(args[0])\\n                self.assertFalse(kwargs[\\\"include_summary\\\"])\\n                self.assertEqual(len(kwargs[\\\"selected_manifests\\\"]), 1)\\n                old = next(iter(kwargs[\\\"selected_manifests\\\"]))\\n                fixture = by_old[old]\\n                view = audit_checkpoints.ROOT\\n                self.assertEqual(kwargs[\\\"validator_roles\\\"], {old: old})\\n                self.assertEqual((view / old).read_bytes(), fixture[\\\"raw\\\"])\\n                self.assertEqual((view / fixture[\\\"probe\\\"]).read_bytes(), fixture[\\\"original_probe\\\"])\\n                self.assertFalse(os.path.samefile(view / old, self.root / fixture[\\\"canonical_path\\\"]))\\n                observed.append(view)\\n            return original(*args, **kwargs)\\n\\n        with patch.object(audit_checkpoints, \\\"_run_snapshot\\\", side_effect=inspect):\\n            result = self.audit()\\n        self.assertEqual(result[\\\"failure_count\\\"], 0, result)\\n        self.assertEqual(result[\\\"post_baseline_historical_manifest_count\\\"], 2)\\n        self.assertEqual(result[\\\"baseline_historical_manifest_count\\\"], 0)\\n        self.assertEqual(result[\\\"current_manifest_count\\\"], 0)\\n        self.assertEqual(len(observed), 2)\\n        self.assertTrue(all(not view.exists() for view in observed))\\n        for fixture in fixtures:\\n            row = next(row for row in result[\\\"records\\\"]\\n                       if row[\\\"manifest\\\"] == fixture[\\\"canonical_path\\\"])\\n            self.assertEqual(row[\\\"original_validator_path\\\"], fixture[\\\"source_path\\\"])\\n            self.assertEqual(row[\\\"snapshot_commit\\\"], fixture[\\\"source_commit\\\"])\\n            self.assertNotEqual(row[\\\"snapshot_commit\\\"], component)\\n            self.assertEqual(row[\\\"migration_baseline_commit\\\"], self.document[\\\"base_commit\\\"])\\n            self.assertEqual(row[\\\"snapshot_path\\\"], fixture[\\\"probe\\\"])\\n            self.assertIn(\\\"..\\\", row[\\\"original_resolved_path\\\"])\\n            self.assertEqual(row[\\\"resolved_path\\\"], fixture[\\\"current_probe_path\\\"])\\n            self.assertEqual(row[\\\"snapshot_sha256\\\"], hashlib.sha256(fixture[\\\"original_probe\\\"]).hexdigest())\\n            self.assertEqual(row[\\\"actual_sha256\\\"], hashlib.sha256(fixture[\\\"current_probe\\\"]).hexdigest())\\n            self.assertNotEqual(row[\\\"snapshot_sha256\\\"], row[\\\"actual_sha256\\\"])\\n            self.assertEqual(row[\\\"verification_scope\\\"], \\\"historical-post-baseline-only\\\")\\n            self.assertEqual(row[\\\"status\\\"], \\\"verified-historical-git\\\")\\n            self.assertFalse(row[\\\"current_source_acceptance_claimed\\\"])\\n\\n    def test_post_baseline_missing_or_live_policy_keeps_current_scope(self):\\n        self.post_baseline_fixture()\\n        original = json.loads(json.dumps(self.document))\\n        for variant in (\\\"unlisted\\\", \\\"no-origin\\\", \\\"no-policy\\\", \\\"live\\\", \\\"not-immutable\\\",\\n                        \\\"integer-immutable\\\", \\\"live-origin\\\"):\\n            with self.subTest(variant=variant):\\n                self.document = json.loads(json.dumps(original))\\n                if variant == \\\"unlisted\\\":\\n                    self.document[\\\"new_files\\\"] = []\\n                for row in self.document[\\\"new_files\\\"]:\\n                    if variant == \\\"no-origin\\\":\\n                        row.pop(\\\"post_baseline_origin\\\")\\n                    elif variant == \\\"no-policy\\\":\\n                        row.pop(\\\"reference_policy\\\")\\n                    elif variant == \\\"live\\\":\\n                        row[\\\"reference_policy\\\"] = \\\"live\\\"\\n                    elif variant == \\\"not-immutable\\\":\\n                        row[\\\"immutable_evidence\\\"] = False\\n                    elif variant == \\\"integer-immutable\\\":\\n                        row[\\\"immutable_evidence\\\"] = 1\\n                    elif variant == \\\"live-origin\\\":\\n                        row[\\\"post_baseline_origin\\\"][\\\"reference_policy\\\"] = \\\"live\\\"\\n                self.save_migration()\\n                result = self.audit()\\n                self.assertEqual(result[\\\"post_baseline_historical_manifest_count\\\"], 0, result)\\n                self.assertEqual(result[\\\"current_manifest_count\\\"], 2)\\n                self.assertGreater(result[\\\"failure_count\\\"], 0)\\n                self.assertTrue(all(row[\\\"verification_scope\\\"] == \\\"physical-current-tree\\\"\\n                                    for row in result[\\\"records\\\"]))\\n\\n    def test_post_baseline_unbound_metadata_fails_before_any_snapshot(self):\\n        self.post_baseline_fixture()\\n        original = json.loads(json.dumps(self.document))\\n        cases = (\\n            (\\\"source_commit\\\", \\\"abc\\\"),\\n            (\\\"source_commit\\\", True),\\n            (\\\"source_commit\\\", original[\\\"new_files\\\"][0][\\\"blob\\\"]),\\n            (\\\"source_commit\\\", self.document[\\\"base_commit\\\"]),\\n            (\\\"source_path\\\", \\\"../manifest.json\\\"),\\n            (\\\"source_path\\\", \\\"/manifest.json\\\"),\\n            (\\\"source_path\\\", \\\"reports//manifest.json\\\"),\\n            (\\\"source_path\\\", \\\"reports/absent/manifest.json\\\"),\\n            (\\\"source_blob\\\", \\\"0\\\" * 40),\\n            (\\\"source_mode\\\", \\\"100755\\\"),\\n        )\\n        for field, value in cases:\\n            with self.subTest(field=field, value=value):\\n                self.document = json.loads(json.dumps(original))\\n                self.document[\\\"new_files\\\"][0][\\\"post_baseline_origin\\\"][field] = value\\n                self.save_migration()\\n                with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n                    result = self.audit()\\n                snapshot.assert_not_called()\\n                self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n        for field, value in ((\\\"sha256\\\", \\\"0\\\" * 64), (\\\"bytes\\\", True), (\\\"bytes\\\", 1)):\\n            with self.subTest(current_field=field):\\n                self.document = json.loads(json.dumps(original))\\n                self.document[\\\"new_files\\\"][0][field] = value\\n                self.save_migration()\\n                with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n                    result = self.audit()\\n                snapshot.assert_not_called()\\n                self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n\\n    def test_post_baseline_changed_body_cannot_repin_itself_as_frozen(self):\\n        fixtures, _ = self.post_baseline_fixture()\\n        row = self.document[\\\"new_files\\\"][0]\\n        changed = fixtures[0][\\\"raw\\\"] + b\\\"\\\\n\\\"\\n        self.put(row[\\\"path\\\"], changed)\\n        row.update(blob=git_blob(changed), sha256=hashlib.sha256(changed).hexdigest(), bytes=len(changed))\\n        row[\\\"post_baseline_origin\\\"][\\\"source_blob\\\"] = row[\\\"blob\\\"]\\n        self.save_migration()\\n        with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n            result = self.audit()\\n        snapshot.assert_not_called()\\n        self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n        self.assertTrue(any(\\\"exact commit\\\" in error for error in result[\\\"migration_errors\\\"]))\\n\\n    def test_post_baseline_original_failure_is_not_promoted(self):\\n        fixtures, _ = self.post_baseline_fixture(bad_digest=True)\\n        result = self.audit()\\n        row = next(row for row in result[\\\"records\\\"] if row[\\\"manifest\\\"] == fixtures[1][\\\"canonical_path\\\"])\\n        self.assertEqual(result[\\\"failure_count\\\"], 1, result)\\n        self.assertEqual(row[\\\"status\\\"], \\\"digest-mismatch\\\")\\n        self.assertEqual(row[\\\"historical_status\\\"], \\\"digest-mismatch\\\")\\n        self.assertEqual(row[\\\"snapshot_commit\\\"], fixtures[1][\\\"source_commit\\\"])\\n        self.assertFalse(row[\\\"current_source_acceptance_claimed\\\"])\\n\\n    def test_post_baseline_generated_claim_cannot_select_original_execution(self):\\n        self.post_baseline_fixture()\\n        self.document[\\\"new_files\\\"][0][\\\"post_baseline_origin\\\"][\\\"source_path\\\"] = audit_checkpoints.GENERATED_MANIFEST\\n        self.save_migration()\\n        with patch.object(audit_checkpoints, \\\"_run_snapshot\\\") as snapshot:\\n            result = self.audit(verify_generated=True)\\n        snapshot.assert_not_called()\\n        self.assertEqual(result[\\\"migration_validation\\\"], \\\"failed\\\")\\n        self.assertTrue(any(\\\"Generated inputs\\\" in error for error in result[\\\"migration_errors\\\"]))\\n\\n    def test_post_baseline_result_normalization_cannot_escape_original_tree(self):\\n        for example in _POST_BASELINE_EXAMPLES:\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n            produced = (Path(old).parent / example[\\\"reference_target\\\"]).as_posix()\\n            self.assertEqual(checkpoint_migration._post_baseline_original_path(produced),\\n                             os.path.normpath(produced))\\n        for name in (\\\"../outside\\\", \\\"a/../../outside\\\", \\\"/outside\\\", \\\"a\\\\\\\\outside\\\",\\n                     \\\"a//outside\\\", \\\"a/\\\\0outside\\\"):\\n            with self.subTest(path=name), self.assertRaises(ValueError):\\n                checkpoint_migration._post_baseline_original_path(name)\\n\\n    def test_post_baseline_history_prefetch_uses_nested_original_commit(self):\\n        production = {\\\"moves\\\": [], \\\"new_files\\\": [example[\\\"row\\\"] for example in _POST_BASELINE_EXAMPLES]}\\n        roles = checkpoint_history.selected_manifests(\\n            production, {row[\\\"path\\\"] for row in production[\\\"new_files\\\"]})\\n        origins = checkpoint_history.post_baseline_origins(production, frozen_only=True)\\n        for row in production[\\\"new_files\\\"]:\\n            self.assertEqual(roles[row[\\\"path\\\"]], row[\\\"post_baseline_origin\\\"][\\\"source_path\\\"])\\n            self.assertEqual(origins[row[\\\"path\\\"]][\\\"source_commit\\\"],\\n                             row[\\\"post_baseline_origin\\\"][\\\"source_commit\\\"])\\n            self.assertNotEqual(origins[row[\\\"path\\\"]][\\\"source_commit\\\"], row[\\\"source_commit\\\"])\\n        fixtures, component = self.post_baseline_fixture()\\n        constants = (\\\"COMPACT21_RECOVERY_SOURCE = \\\" + repr(\\\"1\\\" * 40) + \\\"\\\\n\\\"\\n                     \\\"HISTORICAL_TRANSPORT_BINDINGS = {}\\\\n\\\"\\n                     \\\"HISTORICAL_CHECKPOINT_DOCUMENTS = {}\\\\n\\\"\\n                     \\\"STRICT_PACKET_SCHEMAS = {'fixture-strict'}\\\\n\\\"\\n                     \\\"GENERATED_MANIFEST = \\\" + repr(audit_checkpoints.GENERATED_MANIFEST) + \\\"\\\\n\\\")\\n        self.put(\\\"tools/audit_checkpoints.py\\\", constants.encode())\\n        # Non-manifest frozen payloads also need the commits validated by the\\n        # adapter; ordinary nested commit-looking fields confer no such role.\\n        old_note, new_note = \\\"research/original-context/note.json\\\", \\\"research/retained-context/note.json\\\"\\n        raw = b\\\"{}\\\\n\\\"\\n        self.put(old_note, raw)\\n        self.git(\\\"add\\\", \\\"--all\\\")\\n        self.git(\\\"-c\\\", \\\"user.name=Fixture\\\", \\\"-c\\\", \\\"user.email=fixture@example.invalid\\\",\\n                 \\\"commit\\\", \\\"--quiet\\\", \\\"-m\\\", \\\"original non-manifest frozen payload\\\")\\n        note_commit = self.git(\\\"rev-parse\\\", \\\"HEAD\\\").decode().strip()\\n        (self.root / new_note).parent.mkdir(parents=True, exist_ok=True)\\n        (self.root / old_note).rename(self.root / new_note)\\n        row = json.loads(json.dumps(self.document[\\\"new_files\\\"][0]))\\n        row.update(path=new_note, blob=git_blob(raw), sha256=hashlib.sha256(raw).hexdigest(), bytes=len(raw))\\n        row[\\\"post_baseline_origin\\\"].update(source_commit=note_commit, source_path=old_note,\\n                                          source_blob=git_blob(raw))\\n        self.document[\\\"new_files\\\"].append(row)\\n        self.save_migration()\\n        self.git(\\\"add\\\", \\\"--all\\\")\\n        commits = checkpoint_history.required_commits(self.root)\\n        self.assertTrue({fixture[\\\"source_commit\\\"] for fixture in fixtures} <= set(commits))\\n        self.assertIn(note_commit, commits)\\n        self.assertNotIn(component, commits)\\n        current_path = self.root / fixtures[0][\\\"canonical_path\\\"]\\n        original_raw = current_path.read_bytes()\\n        for changed in (\\\"valid-json-bytes\\\", \\\"executable-mode\\\"):\\n            with self.subTest(prefetch_change=changed):\\n                try:\\n                    if changed == \\\"valid-json-bytes\\\":\\n                        current_path.write_bytes(original_raw + b\\\"\\\\n\\\")\\n                    else:\\n                        current_path.chmod(0o755)\\n                    with self.assertRaisesRegex(ValueError, \\\"current identity differs\\\"):\\n                        checkpoint_history.required_commits(self.root)\\n                finally:\\n                    current_path.write_bytes(original_raw)\\n                    current_path.chmod(0o644)\\n\\n    def test_unbound_live_origin_cannot_alias_a_named_role_or_active_lean(self):\\n        self.post_baseline_fixture()\\n        lean = \\\"lean/P196/Current/PostBaselineFixture.lean\\\"\\n        raw = b\\\"-- representative current renamed Lean input\\\\n\\\"\\n        name = \\\"research/current-inputs/source_manifest.json\\\"\\n        manifest = self.receipt({lean: raw})\\n        self.put(lean, raw)\\n        self.put(name, manifest)\\n        self.document[\\\"new_files\\\"].extend([\\n            {\\\"path\\\": lean, \\\"blob\\\": git_blob(raw), \\\"mode\\\": \\\"100644\\\",\\n             \\\"reason\\\": \\\"Active current input has no historical exception.\\\"},\\n            {\\\"path\\\": name, \\\"blob\\\": git_blob(manifest), \\\"mode\\\": \\\"100644\\\",\\n             \\\"reason\\\": \\\"Unbound live-role negative fixture.\\\",\\n             \\\"reference_policy\\\": \\\"live\\\", \\\"immutable_evidence\\\": False,\\n             \\\"post_baseline_origin\\\": {\\n                 \\\"source_commit\\\": \\\"0\\\" * 40, \\\"source_path\\\": \\\"lean/lake-manifest.json\\\",\\n                 \\\"source_blob\\\": git_blob(manifest), \\\"source_mode\\\": \\\"100644\\\",\\n                 \\\"reference_policy\\\": \\\"live\\\"}}])\\n        self.save_migration()\\n        roles = checkpoint_history.selected_manifests(\\n            self.document, set(checkpoint_migration._inventory(self.root)))\\n        self.assertEqual(roles[name], name)\\n        self.assertNotIn(name, checkpoint_history.post_baseline_origins(\\n            self.document, frozen_only=True))\\n        result = self.audit()\\n        self.assertEqual(result[\\\"failure_count\\\"], 0, result)\\n        entry = next(row for row in result[\\\"manifests\\\"] if row[\\\"path\\\"] == name)\\n        self.assertEqual(entry[\\\"schema\\\"], \\\"relative file hash map\\\")\\n        self.assertEqual(entry[\\\"verification_scope\\\"], \\\"physical-current-tree\\\")\\n        self.assertNotEqual(entry.get(\\\"original_validator_path\\\"), \\\"lean/lake-manifest.json\\\")\\n        row = next(row for row in result[\\\"records\\\"] if row[\\\"manifest\\\"] == name)\\n        self.assertEqual(row[\\\"resolved_path\\\"], lean)\\n        self.assertEqual(row[\\\"actual_sha256\\\"], hashlib.sha256(raw).hexdigest())\\n        self.assertEqual(row[\\\"verification_scope\\\"], \\\"physical-current-tree\\\")\\n        self.assertNotIn(\\\"snapshot_commit\\\", row)\\n        self.assertEqual((self.root / lean).read_bytes(), raw)\\n\\n\",\n              \"new\": \"\"\n            }\n          ],\n          \"source_inventory\": {\n            \"bytes\": 778475,\n            \"sha256\": \"d4347a249f304ee214f24741283b32368fcbeb137aa939f850c3709320262f6a\",\n            \"git_blob\": \"e35192d7227b6739027f0286354c20b336b7e91f\"\n          },\n          \"selected_complete_input_manifest\": {\n            \"bytes\": 43213,\n            \"sha256\": \"b7635709e13ed31f54e7bde4175345ee3d5ddffdc3e71be164ed548ed76eca1d\",\n            \"git_blob\": \"a6431450b5f2411ddef33edcf680ac779f8d11df\"\n          },\n          \"original_tooling_source_review\": \"91b95a1fbf9f53fcd690d413efdfce9fe093a4fc\",\n          \"prior_provenance_preserved\": true,\n          \"execution_status\": \"SOURCE_CORRESPONDENCE_ONLY_NOT_APPLIED\",\n          \"baseline_path_present\": false\n        },\n        {\n          \"kind\": \"adopted-fixture-source-correspondence\",\n          \"scope\": \"tools/test_checkpoint_migration.py\",\n          \"prior_row\": {\n            \"json_pointer\": \"/new_files/340\",\n            \"bytes\": 66815,\n            \"sha256\": \"86bdebb341536aa5937cc07b109b2fbbbbff260eff597c9302473d19baeda5bd\",\n            \"git_blob\": \"ae6174f41fed2dc7499ed22623d49c248ab96577\"\n          },\n          \"prior_payload\": {\n            \"bytes\": 52052,\n            \"sha256\": \"f32986f223893226815f67381fe21a64f1902a485d222e414946d2ff5cef12b2\",\n            \"git_blob\": \"77b8413f430f8329e443029556d1922c2cdd8956\",\n            \"mode\": \"100644\"\n          },\n          \"final_payload\": {\n            \"bytes\": 52473,\n            \"sha256\": \"7ef6c5af422ad277ed4b94d44f441f7b792102ab6e1a0807143f598c20cbf145\",\n            \"git_blob\": \"b5f74ed0bdbb10d1d3508f435608ca1ba6b2fecc\",\n            \"mode\": \"100644\"\n          },\n          \"forward_content_edits\": [\n            {\n              \"offset\": 33728,\n              \"old\": \"        \\\"\\\"\\\"Use both real filename/reference shapes in isolated actual Git contexts.\\\"\\\"\\\"\\n        fixtures, initial = [], {}\\n        for index, example in enumerate(_POST_BASELINE_EXAMPLES):\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n\",\n              \"new\": \"        \\\"\\\"\\\"Use production provenance shapes with synthetic, non-reserved roles.\\\"\\\"\\\"\\n        fixtures, initial = [], {}\\n        for index, example in enumerate(_POST_BASELINE_EXAMPLES):\\n            example = json.loads(json.dumps(example))\\n            if example[\\\"component\\\"] == \\\"report37\\\":\\n                # Synthetic bytes cannot satisfy the exact pinned AAEC delivery.\\n                # Keep the production rows above intact for metadata-only checks.\\n                example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"] = (\\n                    \\\"reports/research/PostBaselineTransportFixture/manifest.json\\\")\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n\"\n            }\n          ],\n          \"inverse_content_edits\": [\n            {\n              \"offset\": 33728,\n              \"old\": \"        \\\"\\\"\\\"Use production provenance shapes with synthetic, non-reserved roles.\\\"\\\"\\\"\\n        fixtures, initial = [], {}\\n        for index, example in enumerate(_POST_BASELINE_EXAMPLES):\\n            example = json.loads(json.dumps(example))\\n            if example[\\\"component\\\"] == \\\"report37\\\":\\n                # Synthetic bytes cannot satisfy the exact pinned AAEC delivery.\\n                # Keep the production rows above intact for metadata-only checks.\\n                example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"] = (\\n                    \\\"reports/research/PostBaselineTransportFixture/manifest.json\\\")\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n\",\n              \"new\": \"        \\\"\\\"\\\"Use both real filename/reference shapes in isolated actual Git contexts.\\\"\\\"\\\"\\n        fixtures, initial = [], {}\\n        for index, example in enumerate(_POST_BASELINE_EXAMPLES):\\n            old = example[\\\"row\\\"][\\\"post_baseline_origin\\\"][\\\"source_path\\\"]\\n\"\n            }\n          ],\n          \"original_tooling\": {\n            \"bytes\": 482041,\n            \"sha256\": \"d769703a83f1038647095e1f9270e1c8c84b869c9cf4f64e90483a93afad9031\",\n            \"git_blob\": \"efcd90a06cfeaecd494e3ec9ad9e8435750a854c\"\n          },\n          \"fixture_proposal\": {\n            \"bytes\": 301610,\n            \"sha256\": \"6f4b93c22afb2ad506bbac1705251aff587cc711b41dbe379a80961cedacd0ab\",\n            \"git_blob\": \"2482e30e9621ddb39c65a55e43fde73154bf64e0\"\n          },\n          \"fixture_independent_review\": {\n            \"bytes\": 11119,\n            \"sha256\": \"09095baab679cb4118f6de7904da54cf6edf9687c89c503c100ed5fa41744fd0\",\n            \"git_blob\": \"6edd75ed7f04c5a36a15f97b7ea927119439f34c\"\n          },\n          \"actual_fixture_adoption\": {\n            \"bytes\": 446190,\n            \"sha256\": \"4bfcbe21513ca10a73e4ffe505cbb19d68314477cecc0ef83dc847a3f25041c6\",\n            \"git_blob\": \"cfe644fd38e21aac6e51fe868df1a72c5699564a\"\n          },\n          \"actual_adopted_commit\": \"d457dc1b523427da422f8a91040cd305c3219586\",\n          \"actual_adopted_tree\": \"17aba87cec2cc13a6a4b293eabd25ef5c3fd4977\",\n          \"prior_provenance_preserved\": true,\n          \"execution_status\": \"SOURCE_DATA_FOR_ACCOUNTING_NOT_OLD_STAGE_EXECUTION\",\n          \"native_acceptance_claimed\": false\n        }\n      ]\n    },\n"
ACTUAL_TOOLING_AFTER_ROW_PIN = {"bytes":71304,"sha256":"a07e2293531ff88088e4e3c52d015fc2b601c657135e4b509e9eab66e7456c72","git_blob":"08daa312102faba8596a509a6f6afbffceb29916"}


def strict_migration():
    if W.identity(ACTUAL_RESTORE_EDITS_SOURCE.encode()) != ACTUAL_RESTORE_EDITS_PIN:
        raise AssertionError("Authentic pure inverse fixture differs")
    migration = mock.Mock()
    migration.restore_edits = mock.Mock(
        wraps=L.restore_function(ACTUAL_RESTORE_EDITS_SOURCE))
    return migration


def origin_entry(raw):
    return {"origin": {"commit": "1" * 40, "tree": "2" * 40,
                       "path": "original/example.txt",
                       "identity": {**W.identity(raw), "mode": "100644"}},
            "policy": "historical"}


# Exact unchanged canonical original-role predicates; executed only by isolated fixtures.
ACTUAL_CHECKPOINT_ORIGINS_SOURCE = "def identity(value):\n    if not isinstance(value, str) or not re.fullmatch(r\"[0-9a-f]{40}\", value):\n        raise ValueError(\"An exact Git commit identity is required\")\n    return value\n\ndef repository_path(value):\n    if not isinstance(value, str) or not value or \"\\0\" in value or \"\\\\\" in value:\n        raise ValueError(\"Unsafe historical manifest path\")\n    path = PurePosixPath(value)\n    if path.is_absolute() or \"..\" in path.parts or str(path) != value or value == \".\":\n        raise ValueError(\"Unsafe historical manifest path\")\n    return value\n\ndef post_baseline_origins(migration, *, frozen_only=False):\n    \"\"\"Read explicit original roles; only fully pinned frozen rows gain context.\"\"\"\n    additions = migration.get(\"new_files\", [])\n    if not isinstance(additions, list):\n        raise ValueError(\"Physical migration new_files must be a list\")\n    origins, sources, destinations = {}, set(), set()\n    for row in additions:\n        if not isinstance(row, dict):\n            raise ValueError(\"Malformed post-baseline new file\")\n        if \"post_baseline_origin\" not in row:\n            continue\n        name = repository_path(row.get(\"path\"))\n        origin = row[\"post_baseline_origin\"]\n        if not isinstance(origin, dict):\n            raise ValueError(\"Malformed post-baseline origin: \" + name)\n        commit = identity(origin.get(\"source_commit\"))\n        source = repository_path(origin.get(\"source_path\"))\n        blob = identity(origin.get(\"source_blob\"))\n        if origin.get(\"source_mode\") not in {\"100644\", \"100755\"}:\n            raise ValueError(\"Unsupported post-baseline source mode: \" + name)\n        if name in destinations or (commit, source) in sources:\n            raise ValueError(\"Duplicate post-baseline destination or original source: \" + name)\n        sources.add((commit, source))\n        destinations.add(name)\n        frozen = (row.get(\"reference_policy\") == \"historical\"\n                  and row.get(\"immutable_evidence\") is True\n                  and origin.get(\"reference_policy\") == \"historical\")\n        if frozen:\n            if (identity(row.get(\"blob\")) != blob or row.get(\"mode\") != origin[\"source_mode\"]\n                    or not isinstance(row.get(\"sha256\"), str)\n                    or re.fullmatch(r\"[0-9a-f]{64}\", row[\"sha256\"]) is None\n                    or type(row.get(\"bytes\")) is not int or row[\"bytes\"] < 0):\n                raise ValueError(\"Unbound frozen post-baseline payload: \" + name)\n        if not frozen_only or frozen:\n            origins[name] = dict(origin)\n    return origins\n"
ACTUAL_CHECKPOINT_ORIGINS_PIN = {"bytes":2555,"sha256":"6c29676878680af8ec7284177133daf788b2073ec204b09cd11810665057d4c6","git_blob":"8a0a1c3f329d0d0443c1efe03e18f377ce82c4ab"}
ACTUAL_RETAINED_DERIVATION_ENTRIES = "[{\"path\":\"reports/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/original-imported-audit.lean.txt\",\"before\":null,\"after\":{\"bytes\":3630,\"git_blob\":\"cceb8c735315aa47574dbf707e2c315db7d849d6\",\"sha256\":\"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4\",\"mode\":\"100644\"},\"immutable\":true,\"policy\":\"historical\",\"origin\":{\"commit\":\"b72c528b4288e9776d6d5c41196e6b3d65858267\",\"tree\":\"be2022df91e808deccf3dc9e15ceff6393d6e5af\",\"path\":\"reports/research/Direct196Nongrowth/MirroredSeventeenNineIncomingR3/51951524217_1/original/r91-mirrored-seventeen-nine-incoming-run/modules/00-ElevenFiveFourMirroredSeventeenNineIncoming/ImportedAudit.lean\",\"identity\":{\"bytes\":3630,\"git_blob\":\"cceb8c735315aa47574dbf707e2c315db7d849d6\",\"sha256\":\"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4\",\"mode\":\"100644\"}},\"source_to_current\":[],\"source_change_spans\":[],\"source_correspondence\":{\"direct_blob\":\"af118a6195e3401c69af6d3558b89e503ee0937f\",\"identity\":{\"bytes\":2307331,\"sha256\":\"2ce2cdaa16d6037a09ed6f6e36d6927f6f0ad36a9ba99eb143fae8c56628b9f4\",\"git_blob\":\"af118a6195e3401c69af6d3558b89e503ee0937f\"},\"complete_literal_readback\":true},\"source_pointer\":\"/files/47\"},{\"path\":\"reproduction/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/ImportedAudit.lean\",\"before\":null,\"after\":{\"bytes\":3622,\"git_blob\":\"4788923898e26d131e631844cb5717aeb750710a\",\"sha256\":\"b3516acc29bb14aeea14c2566af2eab19f26fbc7e3037502f30a335aa644b798\",\"mode\":\"100644\"},\"immutable\":false,\"policy\":\"live\",\"origin\":{\"commit\":\"b72c528b4288e9776d6d5c41196e6b3d65858267\",\"tree\":\"be2022df91e808deccf3dc9e15ceff6393d6e5af\",\"path\":\"reports/research/Direct196Nongrowth/MirroredSeventeenNineIncomingR3/51951524217_1/original/r91-mirrored-seventeen-nine-incoming-run/modules/00-ElevenFiveFourMirroredSeventeenNineIncoming/ImportedAudit.lean\",\"identity\":{\"bytes\":3630,\"git_blob\":\"cceb8c735315aa47574dbf707e2c315db7d849d6\",\"sha256\":\"065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4\",\"mode\":\"100644\"}},\"source_to_current\":[{\"offset\":0,\"old\":\"import P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming\",\"new\":\"import P196.DigitCarry.CarryProfiles.MirroredSeventeenNineIncoming\"}],\"source_change_spans\":[{\"before\":\"import P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming\",\"after\":\"import P196.DigitCarry.CarryProfiles.MirroredSeventeenNineIncoming\",\"before_bytes\":74,\"after_bytes\":66,\"before_offset_utf8\":0,\"after_offset_utf8\":0,\"whole_forward_verified\":true,\"whole_inverse_verified\":true}],\"source_correspondence\":{\"direct_blob\":\"af118a6195e3401c69af6d3558b89e503ee0937f\",\"identity\":{\"bytes\":2307331,\"sha256\":\"2ce2cdaa16d6037a09ed6f6e36d6927f6f0ad36a9ba99eb143fae8c56628b9f4\",\"git_blob\":\"af118a6195e3401c69af6d3558b89e503ee0937f\"},\"complete_literal_readback\":true},\"source_pointer\":\"/files/54\"}]"
ACTUAL_RETAINED_ORIGINAL = "import P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nexample\n    (a e u : Nat → Nat) (A E L m : Nat)\n    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)\n    (hAE : E=A+1) (hEL : L=E+1)\n    (hag : carry a A=1) (heg : carry e E=1)\n    (hae : ∀ p, p<E → nextColumns a A p=e p)\n    (heu : ∀ p, p<L → nextColumns e E p=u p)\n    (hU0 : carry u L=0)\n    (hT0 : carry (nextColumns u L) L=0)\n    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)\n    (hRoom : m+1<A)\n    (hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)\n    (hELow : carry e (m+1)=1)\n    (hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)\n    (hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)\n    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)\n    (hTL : carry (nextColumns u L) (m+1)=1)\n    (hTB : carry (nextColumns u L) (L-(m+1))=0)\n    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)\n    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :\n    let k := m+1\n    let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L\n    e k≤8 ∧ u k=e k+8 ∧ a k=e k+10 ∧\n    carry e (E-k)=0 ∧ carry e (k+1)=0 ∧\n    carry a (A-k)=1 ∧ carry a (k+1)=1 ∧\n    ((u k=9 ∧ e k=1 ∧ a k=11 ∧ carry u (k+1)=0) ∨\n     (u k=12 ∧ e k=4 ∧ a k=14 ∧ carry u (k+1)=1) ∨\n     (u k=13 ∧ e k=5 ∧ a k=15 ∧ carry u (k+1)=1) ∨\n     (u k=14 ∧ e k=6 ∧ a k=16 ∧ carry u (k+1)=1)) ∧\n    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →\n      (((u k)=9 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=0 ∧ (carry T (k+1))=1 ∧ (carry R (k+1))=0) ∨\n    ((u k)=12 ∧ (T k)=4 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=0) ∨\n    ((u k)=13 ∧ (T k)=6 ∧ (R k)=14 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=13 ∧ (T k)=7 ∧ (R k)=15 ∧ (Q k)=10 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=13 ∧ (T k)=7 ∧ (R k)=15 ∧ (Q k)=11 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=14 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=14 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=14 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=1 ∧ (carry R (k+1))=0))) := by\n  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.MirroredSeventeenRows] using\n    (P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hABack hALow hUL hUB hTL hTB hRL hRB)\n\n#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming\n"
ACTUAL_RETAINED_DERIVATIVE = "import P196.DigitCarry.CarryProfiles.MirroredSeventeenNineIncoming\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nexample\n    (a e u : Nat → Nat) (A E L m : Nat)\n    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)\n    (hAE : E=A+1) (hEL : L=E+1)\n    (hag : carry a A=1) (heg : carry e E=1)\n    (hae : ∀ p, p<E → nextColumns a A p=e p)\n    (heu : ∀ p, p<L → nextColumns e E p=u p)\n    (hU0 : carry u L=0)\n    (hT0 : carry (nextColumns u L) L=0)\n    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)\n    (hRoom : m+1<A)\n    (hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)\n    (hELow : carry e (m+1)=1)\n    (hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)\n    (hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)\n    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)\n    (hTL : carry (nextColumns u L) (m+1)=1)\n    (hTB : carry (nextColumns u L) (L-(m+1))=0)\n    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)\n    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :\n    let k := m+1\n    let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L\n    e k≤8 ∧ u k=e k+8 ∧ a k=e k+10 ∧\n    carry e (E-k)=0 ∧ carry e (k+1)=0 ∧\n    carry a (A-k)=1 ∧ carry a (k+1)=1 ∧\n    ((u k=9 ∧ e k=1 ∧ a k=11 ∧ carry u (k+1)=0) ∨\n     (u k=12 ∧ e k=4 ∧ a k=14 ∧ carry u (k+1)=1) ∨\n     (u k=13 ∧ e k=5 ∧ a k=15 ∧ carry u (k+1)=1) ∨\n     (u k=14 ∧ e k=6 ∧ a k=16 ∧ carry u (k+1)=1)) ∧\n    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →\n      (((u k)=9 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=0 ∧ (carry T (k+1))=1 ∧ (carry R (k+1))=0) ∨\n    ((u k)=12 ∧ (T k)=4 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=0) ∨\n    ((u k)=13 ∧ (T k)=6 ∧ (R k)=14 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=13 ∧ (T k)=7 ∧ (R k)=15 ∧ (Q k)=10 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=13 ∧ (T k)=7 ∧ (R k)=15 ∧ (Q k)=11 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=14 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=14 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨\n    ((u k)=14 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=1 ∧ (carry R (k+1))=0))) := by\n  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.MirroredSeventeenRows] using\n    (P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hABack hALow hUL hUB hTL hTB hRL hRB)\n\n#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming\n"

def authentic_checkpoint_origins():
    if W.identity(ACTUAL_CHECKPOINT_ORIGINS_SOURCE.encode()) != ACTUAL_CHECKPOINT_ORIGINS_PIN:
        raise AssertionError("Authentic original-role checker fixture differs")
    namespace = {"re": re, "PurePosixPath": PurePosixPath}
    exec(compile(ACTUAL_CHECKPOINT_ORIGINS_SOURCE, "<authenticated-checkpoint-origins>", "exec"),
         namespace)
    return SimpleNamespace(post_baseline_origins=namespace["post_baseline_origins"])


def retained_derivation_cases(case):
    C = authentic_checkpoint_origins()
    primary_entry, derived_entry = json.loads(ACTUAL_RETAINED_DERIVATION_ENTRIES)
    original = ACTUAL_RETAINED_ORIGINAL.encode()
    current = ACTUAL_RETAINED_DERIVATIVE.encode()
    case.assertEqual(W.identity(original)["git_blob"], primary_entry["after"]["git_blob"])
    case.assertEqual(W.identity(current)["git_blob"], derived_entry["after"]["git_blob"])
    case.assertEqual(primary_entry["origin"], derived_entry["origin"])
    case.assertNotEqual(primary_entry["path"], derived_entry["path"])

    for policy in ("live", "historical"):
        for existing in (False, True):
            with case.subTest(derived_policy=policy, existing_owner_rows=existing):
                with tempfile.TemporaryDirectory() as directory:
                    root = Path(directory)
                    candidate, output = root / "candidate", root / "output"
                    candidate.mkdir()
                    output.mkdir()
                    entries = copy.deepcopy([primary_entry, derived_entry])
                    entries[1]["policy"] = policy
                    bodies = {entries[0]["path"]: original, entries[1]["path"]: current,
                              "unrelated-preserved.txt": b"unrelated complete payload\n"}
                    for name, body in bodies.items():
                        target = candidate / name
                        target.parent.mkdir(parents=True, exist_ok=True)
                        target.write_bytes(body)
                        target.chmod(0o644)
                    observed = {name: {**W.identity(body), "mode": "100644"}
                                for name, body in bodies.items()}
                    migration = strict_migration()
                    measured = mock.Mock()
                    measured.exact_text_hunks.side_effect = AssertionError(
                        "The exact existing source inverse must be reused")
                    original_rows = []
                    for entry, body in zip(entries, (original, current)):
                        origin, proof = W.source_origin(entry, body, L, measured, migration)
                        original_rows.append({
                            "path": entry["path"], "blob": entry["after"]["git_blob"],
                            "mode": "100644", "bytes": len(body),
                            "sha256": W.identity(body)["sha256"],
                            "reference_policy": entry["policy"],
                            "immutable_evidence": entry["immutable"],
                            "reason": "Exact retained original or current derivative fixture",
                            "unknown_history": {"keep": ["complete", 17]},
                            "post_baseline_origin": origin, "source_to_current": proof})
                    with case.assertRaisesRegex(ValueError, "Duplicate post-baseline"):
                        C.post_baseline_origins({"new_files": original_rows})
                    unrelated = {"path": "unrelated-preserved.txt",
                                 "blob": observed["unrelated-preserved.txt"]["git_blob"],
                                 "mode": "100644", "reason": "Unrelated existing owner",
                                 "unknown": {"literal": ["preserved", 23]}}
                    before = {"schema_version": 1, "base_commit": W.BASE,
                              "unknown_top": {"literal": True}, "moves": [], "edits": [],
                              "new_files": [unrelated] + (copy.deepcopy(original_rows) if existing else [])}
                    raw = L.enc(before)
                    chains = {} if existing else {
                        entry["path"]: [{"component": "retained-original-pair",
                                         "source": {"git_blob": "a" * 40}, "entry": entry}]
                        for entry in entries}
                    initial = {name: {key: pin[key] for key in ("git_blob", "mode")}
                               for name, pin in observed.items()} if existing else {}
                    with mock.patch.object(W, "REPO", candidate), \
                         mock.patch.object(W, "OUT", output), \
                         mock.patch.object(W, "clock", return_value=None), \
                         mock.patch.object(W, "blob", side_effect=AssertionError("No Git fixture")):
                        maps = W.scan_map(raw, B)
                        editor = W.Rows(raw, L)
                        W.update_additions(raw, maps, {}, observed, initial, chains,
                                           set(), editor, L, measured, migration)
                        result, evidence = B.update(
                            raw, {"base_commit": W.BASE, "operations": editor.operations}, output, L)
                        decoded = json.loads(result)
                        rows = {row["path"]: row for row in decoded["new_files"]}
                        primary, derived = rows[entries[0]["path"]], rows[entries[1]["path"]]
                        case.assertEqual(rows[unrelated["path"]], unrelated)
                        case.assertEqual(decoded["unknown_top"], before["unknown_top"])
                        if existing:
                            case.assertEqual(primary, original_rows[0])
                            case.assertEqual(derived["unknown_history"], original_rows[1]["unknown_history"])
                        case.assertEqual(primary["post_baseline_origin"],
                                         original_rows[0]["post_baseline_origin"])
                        case.assertNotIn("post_baseline_origin", derived)
                        link = derived["retained_original_derivation"]
                        case.assertEqual(link["original"], original_rows[1]["post_baseline_origin"])
                        case.assertEqual(link["source_to_current"], original_rows[1]["source_to_current"])
                        case.assertEqual(link["retained_path"], primary["path"])
                        validation = W.validate_map(result, observed, {}, L, B, migration, C, [])
                        case.assertEqual(validation["explicit_post_baseline_origins"], 1)
                        case.assertEqual(validation["verified_retained_original_derivations"], 1)
                        case.assertTrue(validation["all_current_tracked_files_owned_except_self_map"])
                        case.assertTrue(evidence["full_inverse_exact"])
                        case.assertEqual(evidence["applied_operations"], 1 if existing else 2)
                        restored, cursor = [], 0
                        for span in evidence["inverse"]:
                            old, new = span["before"].encode(), span["after"].encode()
                            case.assertEqual(result[span["offset"]:span["offset"] + len(old)], old)
                            restored.extend((result[cursor:span["offset"]], new))
                            cursor = span["offset"] + len(old)
                        case.assertEqual(b"".join(restored + [result[cursor:]]), raw)

                        def rejected(change, message=None):
                            bad = copy.deepcopy(decoded)
                            by_path = {row["path"]: row for row in bad["new_files"]}
                            change(bad, by_path[primary["path"]], by_path[derived["path"]])
                            with case.assertRaises(ValueError):
                                W.validate_map(L.enc(bad), observed, {}, L, B, migration, C, [])

                        rejected(lambda _, p, d: d.update(post_baseline_origin=link["original"]))
                        rejected(lambda b, p, d: b["new_files"].append(copy.deepcopy(p)))
                        rejected(lambda _, p, d: d.update(immutable_evidence=True))
                        rejected(lambda _, p, d: p.update(retained_original_derivation={}))
                        rejected(lambda _, p, d: d["retained_original_derivation"].update(
                            retained_path=d["path"]))
                        rejected(lambda _, p, d: d["retained_original_derivation"].update(
                            retained_path="missing-original.txt"))
                        rejected(lambda _, p, d: d["retained_original_derivation"]["original"].update(
                            source_commit="f" * 40))
                        rejected(lambda _, p, d: d["retained_original_derivation"]["original"].update(
                            reference_policy="invented"))
                        rejected(lambda _, p, d: d["retained_original_derivation"]["retained_identity"].update(
                            sha256="f" * 64))
                        rejected(lambda _, p, d: d["retained_original_derivation"]["source_to_current"].update(
                            full_inverse_exact=False))
                        rejected(lambda _, p, d: d["retained_original_derivation"]["source_to_current"]["content_edits"][0].update(
                            new="stale replacement"))
                        for field, value in (("source_bytes", None), ("source_bytes", True),
                                             ("source_bytes", -1), ("source_sha256", None),
                                             ("source_sha256", "not-a-complete-hash")):
                            def unbind_both(_, p, d, field=field, value=value):
                                p["post_baseline_origin"][field] = value
                                d["retained_original_derivation"]["original"][field] = value
                            rejected(unbind_both)
                        for field in ("bytes", "sha256"):
                            rejected(lambda _, p, d, field=field:
                                     d["retained_original_derivation"]["retained_identity"].update(
                                         {field: None}))
                        original_file = candidate / primary["path"]
                        original_file.write_bytes(original + b"\n")
                        try:
                            with case.assertRaises(ValueError):
                                W.validate_map(result, observed, {}, L, B, migration, C, [])
                        finally:
                            original_file.write_bytes(original)
                        owner = {"path": primary["path"], "identity": observed[primary["path"]],
                                 "post_baseline_origin": primary["post_baseline_origin"]}
                        origin = original_rows[1]["post_baseline_origin"]
                        key = (origin["source_commit"], origin["source_path"])
                        with case.assertRaisesRegex(ValueError, "Ambiguous"):
                            W.bind_retained_derivation(original_rows[1], {key: [owner, copy.deepcopy(owner)]},
                                                       observed, L, measured, migration)
                        unchanged = W.bind_retained_derivation(
                            original_rows[1], {}, observed, L, measured, migration)
                        case.assertEqual(unchanged, original_rows[1])
                        with case.assertRaisesRegex(ValueError, "Duplicate post-baseline"):
                            C.post_baseline_origins({"new_files": [primary, unchanged]})
                        for name, body in bodies.items():
                            case.assertEqual((candidate / name).read_bytes(), body)
                    measured.exact_text_hunks.assert_not_called()


GENERATOR_RENAME_OWNER_ROW = "{\n  \"old_path\": \"sprint/agent-02/repro/gen_fwd_agent124.py\",\n  \"new_path\": \"research/prefixes/forward-invariant-census/repro/gen_fwd_agent124.py\",\n  \"old_blob\": \"e3cf679d64fc07f4f76b47b82c68b307dfd21d1d\",\n  \"new_blob\": \"e3cf679d64fc07f4f76b47b82c68b307dfd21d1d\",\n  \"old_mode\": \"100644\",\n  \"new_mode\": \"100644\",\n  \"reason\": \"Width-three through width-nine forward invariants, finite prefix exclusions and certificate generation. Preserve original file bytes and mode.\",\n  \"reference_policy\": \"historical\",\n  \"old_sha256\": \"994d48982d468d7666ceb886241419e41543fceee1704407ab3e3de8602e3b0c\",\n  \"new_sha256\": \"994d48982d468d7666ceb886241419e41543fceee1704407ab3e3de8602e3b0c\",\n  \"content_status\": \"byte-identical\"\n}\n"
GENERATOR_RENAME_BODY = "#!/usr/bin/env python3\n\"\"\"Untrusted generator of the forward-closed code-keyed set F_k for the 196\norbit (Agent #124) and the Lean modules that kernel-check it.\n\nF_k = forward closure, under both inner-carry choices of the exact prefix map\n(mirror of SevenColumnProjection.forwardPrefix), of the first k pair sums of\norbit(196, 100).  Every closure step is re-checked in Lean.\n\nUsage: gen_fwd.py K OUTDIR [--leaf N] [--leaves-per-data M] [--leaves-per-rows R]\n\"\"\"\nimport argparse\nimport hashlib\nimport json\nimport os\nfrom itertools import product\n\n\ndef T(n):\n    return n + int(str(n)[::-1])\n\n\ndef pair_word(n):\n    d = [int(c) for c in str(n)][::-1]\n    L = len(d)\n    return [d[i] + d[L - 1 - i] for i in range(L)]\n\n\ndef forward_prefix(s, inner):\n    k = len(s)\n    low, carry = [], 0\n    for v in s:\n        carry, d = divmod(v + carry, 10)\n        low.append(d)\n    high, c = [0] * k, inner\n    for i in range(k - 1, -1, -1):\n        c, high[i] = divmod(s[i] + c, 10)\n    if c:\n        return (1 + low[0],) + tuple(low[i] + high[i - 1] for i in range(1, k))\n    return tuple(a + b for a, b in zip(low, high))\n\n\ndef word_code(w):\n    a = 1\n    for d in w:\n        a = 19 * a + d\n    return a\n\n\nHEADER = '''import {imports}\n\n/-! Generated by gen_fwd.py (Agent #124); untrusted data, kernel-checked use. -/\nnamespace Agent124.{ns}\nopen Agent124.CodeCert\nset_option maxRecDepth 100000\n'''\n\n\ndef main():\n    ap = argparse.ArgumentParser()\n    ap.add_argument('k', type=int)\n    ap.add_argument('outdir')\n    ap.add_argument('--leaf', type=int, default=1024)\n    ap.add_argument('--leaves-per-data', type=int, default=8)\n    ap.add_argument('--leaves-per-rows', type=int, default=4)\n    ap.add_argument('--count-chunks', type=int, default=9)\n    args = ap.parse_args()\n    k = args.k\n    tag = f'W{k}'\n    ns = f'Fwd{tag}'\n    mod = f'A124{tag}'\n    os.makedirs(args.outdir, exist_ok=True)\n    n = 196\n    for _ in range(100):\n        n = T(n)\n    assert n == 44757771534490515617290699271561508443627774644\n    w0 = tuple(pair_word(n)[:k])\n    seen = {w0}\n    stack = [w0]\n    while stack:\n        w = stack.pop()\n        for inner in (0, 1):\n            p = forward_prefix(w, inner)\n            if p not in seen:\n                seen.add(p)\n                stack.append(p)\n    items = sorted((word_code(w), w) for w in seen)\n    codes = [c for c, _ in items]\n    assert len(set(codes)) == len(codes)\n\n    depth = 0\n    while (len(items) >> depth) > args.leaf:\n        depth += 1\n    leaves, internal = [], []\n\n    def expr(lo, hi):\n        if lo >= hi:\n            return '.empty'\n        mid = (lo + hi) // 2\n        return f'(.node {items[mid][0]} 0 {expr(lo, mid)} {expr(mid + 1, hi)})'\n\n    def top(lo, hi, d):\n        if lo >= hi:\n            return '.empty', 'trivial'\n        if d == depth:\n            name = f'leaf{len(leaves):04d}'\n            leaves.append((name, expr(lo, hi), hi - lo))\n            return name, f'fwd_{name}'\n        mid = (lo + hi) // 2\n        idx = len(internal)\n        internal.append(items[mid][0])\n        le, lp = top(lo, mid, d + 1)\n        re_, rp = top(mid + 1, hi, d + 1)\n        return f'(.node {items[mid][0]} 0 {le} {re_})', f'⟨{lp}, fwd_branch{idx:04d}, {rp}⟩'\n\n    top_expr, top_proof = top(0, len(items), 0)\n    files = {}\n    data_mods = []\n    for i in range(0, len(leaves), args.leaves_per_data):\n        name = f'{mod}Data{i // args.leaves_per_data:03d}'\n        body = HEADER.format(imports='Agent124CodeCert', ns=ns)\n        for lname, lexpr, cnt in leaves[i:i + args.leaves_per_data]:\n            body += f'\\n/-- {cnt} keys. -/\\ndef {lname} : CodeTree := {lexpr}\\n'\n        body += f'\\nend Agent124.{ns}\\n'\n        files[name] = body\n        data_mods.append(name)\n    tree_mod = f'{mod}Tree'\n    body = HEADER.format(imports='\\nimport '.join(data_mods), ns=ns)\n    body += (f'\\n/-- Forward closure of the first {k} pair sums of the 196 orbit at time 100: '\n             f'{len(items)} words. -/\\ndef fset : CodeTree := {top_expr}\\n\\nend Agent124.{ns}\\n')\n    files[tree_mod] = body\n    row_mods = []\n    for i in range(0, len(leaves), args.leaves_per_rows):\n        name = f'{mod}Fwd{i // args.leaves_per_rows:03d}'\n        body = HEADER.format(imports=f'{tree_mod}\\nimport Agent124Forward', ns=ns)\n        body += 'open Agent124.Forward\\n'\n        for lname, _, cnt in leaves[i:i + args.leaves_per_rows]:\n            body += (f'\\ntheorem fwd_{lname} : {lname}.All (fun c _ => fwdOK fset {k} c = true) :=\\n'\n                     f'  allFwd_sound (by decide +kernel)\\n')\n        body += f'\\nend Agent124.{ns}\\n'\n        files[name] = body\n        row_mods.append(name)\n    br_mod = f'{mod}Branch'\n    body = HEADER.format(imports=f'{tree_mod}\\nimport Agent124Forward', ns=ns)\n    body += 'open Agent124.Forward\\n'\n    for idx, code in enumerate(internal):\n        body += (f'\\ntheorem fwd_branch{idx:04d} : fwdOK fset {k} {code} = true := by\\n'\n                 f'  decide +kernel\\n')\n    body += f'\\nend Agent124.{ns}\\n'\n    files[br_mod] = body\n    # closure assembly, initial membership, endpoint\n    fin_mod = f'{mod}Final'\n    body = HEADER.format(imports='\\nimport '.join(row_mods + [br_mod]), ns=ns)\n    body += 'open Lychrel196 Agent124.Forward Agent124.PrefixL SevenColumn.Certificate SevenColumnProjection\\n'\n    body += (f'\\nset_option maxHeartbeats 100000000 in\\n'\n             f'theorem closed : fset.All (fun c _ => fwdOK fset {k} c = true) :=\\n  {top_proof}\\n'\n             f'\\nset_option maxHeartbeats 0 in\\n'\n             f'theorem init : Mem fset (wordPrefix q100 {k}) := by\\n'\n             f'  show (lookupC fset (wordCode (wordPrefix q100 {k}))).isSome = true\\n'\n             f'  decide +kernel\\n'\n             f'\\n/-- No state of the 196 orbit, at any time, is a palindrome beginning with a {k}-digit\\n'\n             f'word missing from `fset` (when a final overflow into it is impossible). -/\\n'\n             f'theorem no_196_outside_fset : ∀ T pre, pre.length = {k} → noOverflowPre pre = true →\\n'\n             f'    lookupC fset (wordCode pre) = none → ¬ PalStartsL pre (orbit 196 T) :=\\n'\n             f'  no_196_outside (by decide) (by decide) (by decide) closed init\\n'\n             f'\\n#print axioms closed\\n#print axioms init\\n#print axioms no_196_outside_fset\\n'\n             f'end Agent124.{ns}\\n')\n    files[fin_mod] = body\n    # explicit counts of excluded leading words, one module per leading digit\n    digit_words = [w for w in product(range(10), repeat=k) if w[0] > 0]\n    excluded = [w for w in digit_words if w not in seen]\n    def nov(w):\n        return w[0] >= 2 or any(x >= 3 for x in w)\n    excl_nov = [w for w in excluded if nov(w)]\n    cnt_mods, counts = [], {}\n    for a in range(1, 10):\n        name = f'{mod}Count{a}'\n        c_a = sum(1 for w in excl_nov if w[0] == a)\n        counts[a] = c_a\n        body = HEADER.format(imports=f'{tree_mod}\\nimport Agent124Forward', ns=ns)\n        body += 'open Agent124.PrefixK Agent124.PrefixL SevenColumn.Certificate\\n'\n        body += (f'\\n/-- Leading digit {a}: the {k}-digit words missing from `fset` with no possible final\\n'\n                 f'overflow. -/\\ndef excluded{a} : List (List Nat) :=\\n'\n                 f'  ((digitLists {k - 1}).map ([{a}] ++ ·)).filter (fun w =>\\n'\n                 f'    noOverflowPre w && (lookupC fset (wordCode w)).isNone)\\n'\n                 f'\\nset_option maxHeartbeats 0 in\\n'\n                 f'theorem excluded{a}_length : excluded{a}.length = {c_a} := by\\n  decide +kernel\\n'\n                 f'\\nend Agent124.{ns}\\n')\n        files[name] = body\n        cnt_mods.append(name)\n    sum_mod = f'{mod}Summary'\n    body = HEADER.format(imports='\\nimport '.join([fin_mod] + cnt_mods), ns=ns)\n    body += 'open Lychrel196 Agent124.Forward Agent124.PrefixL SevenColumn.Certificate\\n'\n    nest = 'excluded9'\n    for a in range(8, 0, -1):\n        nest = f'excluded{a} ++ ({nest})'\n    body += (f'\\n/-- All excluded {k}-digit leading words, listed by leading digit. -/\\n'\n             f'def excluded : List (List Nat) := {nest}\\n'\n             f'\\ntheorem excluded_length : excluded.length = {len(excl_nov)} := by\\n'\n             f'  simp only [excluded, List.length_append, ' + ', '.join(f'excluded{a}_length' for a in range(1, 10)) + ']\\n'\n             f'\\n/-- The 196 orbit never contains a palindrome beginning with any listed word. -/\\n'\n             f'theorem no_196_excluded : ∀ T, ∀ w ∈ excluded, ¬ PalStartsL w (orbit 196 T) := by\\n'\n             f'  intro T w hw\\n'\n             f'  simp only [excluded, List.mem_append] at hw\\n'\n             f'  have h : w.length = {k} ∧ noOverflowPre w = true ∧ lookupC fset (wordCode w) = none := by\\n'\n             f'    rcases hw with ' + ' | '.join(['hw'] * 9) + '\\n'\n             f'    all_goals exact mem_excluded_props (by decide) hw\\n'\n             f'  exact no_196_outside_fset T w h.1 h.2.1 h.2.2\\n'\n             f'\\n#print axioms excluded_length\\n#print axioms no_196_excluded\\nend Agent124.{ns}\\n')\n    files[sum_mod] = body\n\n    for name, text in files.items():\n        with open(os.path.join(args.outdir, name + '.lean'), 'w') as f:\n            f.write(text)\n    order = data_mods + [tree_mod, br_mod] + row_mods + [fin_mod] + cnt_mods + [sum_mod]\n    meta = {'k': k, 'tag': tag, 'w0': list(w0), 'words': len(items), 'leaves': len(leaves),\n            'internal': len(internal), 'digit_words_in_F': len(digit_words) - len(excluded),\n            'excluded_digit_words': len(excluded), 'excluded_no_overflow': len(excl_nov),\n            'excluded_by_leading_digit': counts, 'build_order': order,\n            'sha256': {nm: hashlib.sha256(files[nm].encode()).hexdigest() for nm in order}}\n    with open(os.path.join(args.outdir, f'{mod}-meta.json'), 'w') as f:\n        json.dump(meta, f, indent=1)\n    print(json.dumps({x: meta[x] for x in ('k', 'w0', 'words', 'leaves', 'digit_words_in_F',\n                                            'excluded_digit_words', 'excluded_no_overflow')}))\n    print(' '.join(order))\n\n\nif __name__ == '__main__':\n    main()\n"

def generator_rename_cases(case):
    """Use the real owner row and literal body without Git or generator execution."""
    old = "research/prefixes/forward-invariant-census/repro/gen_fwd_agent124.py"
    new = "research/prefixes/forward-invariant-census/repro/generate_forward_invariant_census.py"
    original = "sprint/agent-02/repro/gen_fwd_agent124.py"
    body = GENERATOR_RENAME_BODY.encode()
    move = json.loads(GENERATOR_RENAME_OWNER_ROW)
    literal = {**W.identity(body), "mode": "100644"}
    owner_pin = W.identity(GENERATOR_RENAME_OWNER_ROW.encode())
    entry = {"path": new, "rename_from": old, "baseline_original_path": original,
             "before": literal, "after": literal, "rename_owner_preimage": owner_pin,
             "origin": None, "source_to_current": [], "immutable": True,
             "policy": "historical", "source_pointer": "/literal_move"}
    case.assertEqual(W.generator_relocation(entry), old)
    ordinary = {"path": "kept.txt", "before": None,
                "after": {"git_blob": "4" * 40, "mode": "100644"}}
    case.assertIsNone(W.generator_relocation(ordinary))
    component = {"name": "exact-generator-name", "source": {"git_blob": "a" * 40},
                 "entries": [copy.deepcopy(entry)]}
    kept_body = b"Unrelated complete source stays literal.\n"
    kept = {**W.identity(kept_body), "mode": "100644"}
    initial = {old: {key: literal[key] for key in ("git_blob", "mode")},
               "kept.txt": {key: kept[key] for key in ("git_blob", "mode")}}
    saved_initial = copy.deepcopy(initial)
    earlier = {"name": "earlier-literal-context", "source": {"git_blob": "b" * 40},
               "entries": [{"path": old, "before": literal, "after": literal,
                            "source_pointer": "/earlier"}]}
    expected, chains = W.compose_inventory(initial, [earlier, component])
    case.assertEqual(initial, saved_initial)
    case.assertNotIn(old, expected)
    case.assertEqual(expected[new], initial[old])
    case.assertEqual(expected["kept.txt"], initial["kept.txt"])
    case.assertEqual([x["component"] for x in chains[new]],
                     ["earlier-literal-context", "exact-generator-name"])
    case.assertEqual(chains[new][0]["entry"]["path"], old)
    case.assertNotIn(old, chains)
    for label, key, value in (
        ("null source", "rename_from", None),
        ("different source", "rename_from", old + ".other"),
        ("different destination", "path", new + ".other"),
        ("different baseline", "baseline_original_path", original + ".other"),
        ("nonhistorical", "policy", "live"),
        ("mutable", "immutable", False),
        ("invented origin", "origin", {"commit": "e" * 40}),
        ("content edit", "source_to_current", [{"offset": 0, "old": "a", "new": "b"}]),
        ("wrong owner", "rename_owner_preimage", {**owner_pin, "bytes": owner_pin["bytes"] + 1}),
        ("changed body", "after", {**literal, "git_blob": "f" * 40}),
        ("changed mode", "after", {**literal, "mode": "100755"}),
    ):
        bad = copy.deepcopy(entry)
        bad[key] = value
        with case.subTest(rename_rejection=label):
            with case.assertRaises(ValueError):
                W.generator_relocation(bad)
    for label, state, parts in (
        ("absent source", {"kept.txt": initial["kept.txt"]}, [component]),
        ("destination occupied", {**initial, new: initial[old]}, [component]),
        ("changed preimage", {**initial, old: {"git_blob": "f" * 40, "mode": "100644"}}, [component]),
        ("duplicate rename", initial, [component, copy.deepcopy(component)]),
        ("file prefix collision", {**initial, new.rsplit("/", 1)[0]: initial[old]}, [component]),
    ):
        with case.subTest(inventory_rejection=label):
            with case.assertRaises(ValueError):
                W.compose_inventory(state, parts)

    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        candidate, output = root / "candidate", root / "output"
        candidate.mkdir()
        output.mkdir()
        generator = candidate / new
        generator.parent.mkdir(parents=True)
        generator.write_bytes(body)
        generator.chmod(0o644)
        (candidate / "kept.txt").write_bytes(kept_body)
        (candidate / "kept.txt").chmod(0o644)
        observed = {new: literal, "kept.txt": kept}
        baseline = {original: {key: literal[key] for key in ("git_blob", "mode")}}
        unrelated = {"path": "kept.txt", "blob": kept["git_blob"], "mode": "100644",
                     "reason": "Unrelated original fixture owner",
                     "unknown_history": {"unchanged": [1, "complete"]}}
        source_map = {"schema_version": 1, "base_commit": W.BASE,
                      "unknown_top": {"unchanged": True}, "moves": [move], "edits": [],
                      "new_files": [unrelated]}
        raw = L.enc(source_map)
        migration = strict_migration()
        measured = SimpleNamespace(exact_text_hunks=mock.Mock(
            side_effect=AssertionError("Literal rename must not diff source bytes")))
        C = authentic_checkpoint_origins()
        with mock.patch.object(W, "REPO", candidate), \
             mock.patch.object(W, "OUT", output), \
             mock.patch.object(W, "clock", return_value=None), \
             mock.patch.object(W, "blob", side_effect=AssertionError("No Git fixture")):
            maps = W.scan_map(raw, B)
            editor = W.Rows(raw, L)
            W.relocate_generator_owner(raw, maps, baseline, observed, chains, editor)
            case.assertEqual(len(editor.operations), 1)
            case.assertEqual(editor.operations[0]["selector"],
                             {"old_path": original, "new_path": old})
            case.assertEqual(maps[3][original], new)
            case.assertIn(new, maps[0])
            case.assertNotIn(old, maps[0])
            W.update_baseline(raw, maps, baseline, observed, initial, chains,
                              set(), editor, L, measured, migration)
            W.update_additions(raw, maps, baseline, observed, initial, chains,
                               set(), editor, L, measured, migration)
            case.assertEqual(len(editor.operations), 1)
            result, proof = B.update(raw, {"base_commit": W.BASE,
                                          "operations": editor.operations}, output, L)
            decoded = json.loads(result)
            current_move = decoded["moves"][0]
            case.assertEqual(current_move["old_path"], original)
            case.assertEqual(current_move["new_path"], new)
            for key, value in move.items():
                if key != "new_path":
                    case.assertEqual(current_move[key], value)
            followup = current_move["source_preservation_followups"][-1]
            case.assertTrue(followup["content_bytes_unchanged"])
            case.assertTrue(followup["one_hop_original_owner"])
            case.assertFalse(followup["native_acceptance_claimed"])
            case.assertEqual(decoded["new_files"], [unrelated])
            case.assertEqual(decoded["edits"], [])
            case.assertEqual(decoded["unknown_top"], source_map["unknown_top"])
            validation = W.validate_map(result, observed, baseline, L, B, migration, C, [])
            case.assertEqual(validation["baseline_files"], 1)
            case.assertEqual(validation["moves"], 1)
            case.assertEqual(validation["new_files"], 1)
            case.assertTrue(validation["all_current_tracked_files_owned_except_self_map"])
            case.assertTrue(proof["full_inverse_exact"])
            case.assertTrue(proof["all_other_map_bytes_preserved"])
            restored, cursor = [], 0
            for span in proof["inverse"]:
                offset, removed = span["offset"], span["before"].encode()
                case.assertEqual(result[offset:offset + len(removed)], removed)
                restored.extend((result[cursor:offset], span["after"].encode()))
                cursor = offset + len(removed)
            case.assertEqual(b"".join(restored + [result[cursor:]]), raw)
            case.assertEqual(generator.read_bytes(), body)
            case.assertFalse((candidate / old).exists())
            measured.exact_text_hunks.assert_not_called()

            for label in ("old endpoint present", "wrong baseline", "edited owner",
                          "new destination owner", "changed complete owner", "changed current tuple"):
                bad_map = copy.deepcopy(source_map)
                bad_baseline = copy.deepcopy(baseline)
                bad_observed = copy.deepcopy(observed)
                if label == "old endpoint present":
                    bad_observed[old] = literal
                elif label == "wrong baseline":
                    bad_baseline[original]["git_blob"] = "e" * 40
                elif label == "edited owner":
                    bad_map["edits"] = [{"path": old, "original_path": original,
                                         "old_blob": literal["git_blob"], "new_blob": literal["git_blob"]}]
                elif label == "new destination owner":
                    bad_map["new_files"].append({"path": new, "blob": literal["git_blob"],
                                                 "mode": "100644", "reason": "collision"})
                elif label == "changed complete owner":
                    bad_map["moves"][0]["reason"] += " changed"
                elif label == "changed current tuple":
                    bad_observed[new] = {**literal, "sha256": "0" * 64}
                bad_raw = L.enc(bad_map)
                with case.subTest(owner_rejection=label):
                    with case.assertRaises(ValueError):
                        W.relocate_generator_owner(
                            bad_raw, W.scan_map(bad_raw, B), bad_baseline, bad_observed,
                            chains, W.Rows(bad_raw, L))
            generator.write_bytes(body + b"changed")
            try:
                with case.assertRaises(ValueError):
                    W.relocate_generator_owner(
                        raw, W.scan_map(raw, B), baseline, observed, chains, W.Rows(raw, L))
            finally:
                generator.write_bytes(body)
            with case.assertRaises(ValueError):
                W.relocate_generator_owner(raw, maps, baseline, observed, chains, editor)
            empty_editor = W.Rows(raw, L)
            unchanged_maps = W.scan_map(raw, B)
            W.relocate_generator_owner(raw, unchanged_maps, baseline, {}, {}, empty_editor)
            case.assertEqual(empty_editor.operations, [])
            case.assertEqual(unchanged_maps[3][original], old)

ARCHIVAL_MOVE_ENTRIES = "[{\"path\":\"docs/history/infrastructure/workflows/audit-repository-organization.yml\",\"archival_rename_from\":\".github/workflows/audit-repository-organization.yml\",\"before\":{\"mode\":\"100644\",\"bytes\":7305,\"sha256\":\"e50d769341c0f3a8f9c922664258cee3079d7dee1f79eb147983b9f3dc530bdc\",\"git_blob\":\"e4d5d17df0be0a6e54b98c53c5d3b44882f85c49\"},\"after\":{\"mode\":\"100644\",\"bytes\":7305,\"sha256\":\"e50d769341c0f3a8f9c922664258cee3079d7dee1f79eb147983b9f3dc530bdc\",\"git_blob\":\"e4d5d17df0be0a6e54b98c53c5d3b44882f85c49\"},\"policy\":\"historical\",\"immutable\":true,\"origin\":null,\"source_to_current\":[],\"source_pointer\":\"/operations/4\",\"retired_source_pointer\":\"/operations/3\"},{\"path\":\"docs/history/infrastructure/organization-audits/run_organization_audits.py\",\"archival_rename_from\":\"tools/maintenance/run_organization_audits.py\",\"before\":{\"mode\":\"100644\",\"bytes\":4724,\"sha256\":\"4c9134b9caa1daddf31aa77152007e122c25645163a4ae96455118fc793574d0\",\"git_blob\":\"3b186c8191f4132b4ec2e334ebc1edbca73f9175\"},\"after\":{\"mode\":\"100644\",\"bytes\":4724,\"sha256\":\"4c9134b9caa1daddf31aa77152007e122c25645163a4ae96455118fc793574d0\",\"git_blob\":\"3b186c8191f4132b4ec2e334ebc1edbca73f9175\"},\"policy\":\"historical\",\"immutable\":true,\"origin\":null,\"source_to_current\":[],\"source_pointer\":\"/operations/6\",\"retired_source_pointer\":\"/operations/5\"}]"
ARCHIVAL_OBSERVED_ROWS = "[{\"id\":\"moves:13\",\"raw_utf8\":\"    {\\n      \\\"old_path\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n      \\\"new_path\\\": \\\".github/workflows/audit-repository-organization.yml\\\",\\n      \\\"old_blob\\\": \\\"ff4f762b1081b6e90e2f996cebf00cef0927c478\\\",\\n      \\\"new_blob\\\": \\\"e4d5d17df0be0a6e54b98c53c5d3b44882f85c49\\\",\\n      \\\"old_mode\\\": \\\"100644\\\",\\n      \\\"new_mode\\\": \\\"100644\\\",\\n      \\\"reason\\\": \\\"Use a descriptive mathematical or functional workflow filename.\\\",\\n      \\\"action\\\": \\\"move\\\",\\n      \\\"reference_policy\\\": \\\"live\\\",\\n      \\\"content_status\\\": \\\"reversible-current-path-edit\\\",\\n      \\\"requires_current_self_path_repair\\\": true,\\n      \\\"transformation\\\": {\\n        \\\"kind\\\": \\\"exact_text_substitutions\\\",\\n        \\\"replacements\\\": [\\n          {\\n            \\\"old_text\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n            \\\"new_text\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n          }\\n        ]\\n      },\\n      \\\"content_edits\\\": [\\n        {\\n          \\\"offset\\\": 371,\\n          \\\"old\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n          \\\"new\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n        }\\n      ],\\n      \\\"current_reference_context\\\": \\\"push path filter\\\",\\n      \\\"old_bytes\\\": 7300,\\n      \\\"new_bytes\\\": 7305\\n    }\",\"raw_identity\":{\"bytes\":1190,\"sha256\":\"74360be0a21fc948322a929c3dee511663959b38d164db60226cbae0f6c9d3bc\",\"git_blob\":\"3a3a67799515adce5c96ce48ede6ab6afccd4f3f\"},\"worker_encoded_utf8\":\"{\\n  \\\"old_path\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n  \\\"new_path\\\": \\\".github/workflows/audit-repository-organization.yml\\\",\\n  \\\"old_blob\\\": \\\"ff4f762b1081b6e90e2f996cebf00cef0927c478\\\",\\n  \\\"new_blob\\\": \\\"e4d5d17df0be0a6e54b98c53c5d3b44882f85c49\\\",\\n  \\\"old_mode\\\": \\\"100644\\\",\\n  \\\"new_mode\\\": \\\"100644\\\",\\n  \\\"reason\\\": \\\"Use a descriptive mathematical or functional workflow filename.\\\",\\n  \\\"action\\\": \\\"move\\\",\\n  \\\"reference_policy\\\": \\\"live\\\",\\n  \\\"content_status\\\": \\\"reversible-current-path-edit\\\",\\n  \\\"requires_current_self_path_repair\\\": true,\\n  \\\"transformation\\\": {\\n    \\\"kind\\\": \\\"exact_text_substitutions\\\",\\n    \\\"replacements\\\": [\\n      {\\n        \\\"old_text\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n        \\\"new_text\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n      }\\n    ]\\n  },\\n  \\\"content_edits\\\": [\\n    {\\n      \\\"offset\\\": 371,\\n      \\\"old\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n      \\\"new\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n    }\\n  ],\\n  \\\"current_reference_context\\\": \\\"push path filter\\\",\\n  \\\"old_bytes\\\": 7300,\\n  \\\"new_bytes\\\": 7305\\n}\\n\",\"worker_encoded_identity\":{\"bytes\":1063,\"sha256\":\"16e1bee04df9fb79f69f90c4956e36e559c23e7696812b59b5b61b0542f24a05\",\"git_blob\":\"6dc836db3c8a976e342c24c3de8668f4d775fa00\"}},{\"id\":\"edits:0\",\"raw_utf8\":\"    {\\n      \\\"old_blob\\\": \\\"ff4f762b1081b6e90e2f996cebf00cef0927c478\\\",\\n      \\\"new_blob\\\": \\\"e4d5d17df0be0a6e54b98c53c5d3b44882f85c49\\\",\\n      \\\"old_mode\\\": \\\"100644\\\",\\n      \\\"new_mode\\\": \\\"100644\\\",\\n      \\\"reason\\\": \\\"Use a descriptive mathematical or functional workflow filename.\\\",\\n      \\\"action\\\": \\\"move\\\",\\n      \\\"reference_policy\\\": \\\"live\\\",\\n      \\\"content_status\\\": \\\"reversible-current-path-edit\\\",\\n      \\\"requires_current_self_path_repair\\\": true,\\n      \\\"transformation\\\": {\\n        \\\"kind\\\": \\\"exact_text_substitutions\\\",\\n        \\\"replacements\\\": [\\n          {\\n            \\\"old_text\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n            \\\"new_text\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n          }\\n        ]\\n      },\\n      \\\"content_edits\\\": [\\n        {\\n          \\\"offset\\\": 371,\\n          \\\"old\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n          \\\"new\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n        }\\n      ],\\n      \\\"current_reference_context\\\": \\\"push path filter\\\",\\n      \\\"old_bytes\\\": 7300,\\n      \\\"new_bytes\\\": 7305,\\n      \\\"path\\\": \\\".github/workflows/audit-repository-organization.yml\\\",\\n      \\\"union_normalization\\\": {\\n        \\\"source_fragment\\\": \\\"docs/audit/migrations/workflow-filenames.json\\\",\\n        \\\"old_path\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n        \\\"source_baseline\\\": \\\"4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1\\\",\\n        \\\"validated_method\\\": \\\"owner-content-edits\\\"\\n      }\\n    }\",\"raw_identity\":{\"bytes\":1425,\"sha256\":\"ccb3706c846b947666d59bc59b7a4b9cfa3596eff2a0fa1d70160c830033db4e\",\"git_blob\":\"62796994c0a5afca74ec6652453ee545d9768a26\"},\"worker_encoded_utf8\":\"{\\n  \\\"old_blob\\\": \\\"ff4f762b1081b6e90e2f996cebf00cef0927c478\\\",\\n  \\\"new_blob\\\": \\\"e4d5d17df0be0a6e54b98c53c5d3b44882f85c49\\\",\\n  \\\"old_mode\\\": \\\"100644\\\",\\n  \\\"new_mode\\\": \\\"100644\\\",\\n  \\\"reason\\\": \\\"Use a descriptive mathematical or functional workflow filename.\\\",\\n  \\\"action\\\": \\\"move\\\",\\n  \\\"reference_policy\\\": \\\"live\\\",\\n  \\\"content_status\\\": \\\"reversible-current-path-edit\\\",\\n  \\\"requires_current_self_path_repair\\\": true,\\n  \\\"transformation\\\": {\\n    \\\"kind\\\": \\\"exact_text_substitutions\\\",\\n    \\\"replacements\\\": [\\n      {\\n        \\\"old_text\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n        \\\"new_text\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n      }\\n    ]\\n  },\\n  \\\"content_edits\\\": [\\n    {\\n      \\\"offset\\\": 371,\\n      \\\"old\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n      \\\"new\\\": \\\".github/workflows/audit-repository-organization.yml\\\"\\n    }\\n  ],\\n  \\\"current_reference_context\\\": \\\"push path filter\\\",\\n  \\\"old_bytes\\\": 7300,\\n  \\\"new_bytes\\\": 7305,\\n  \\\"path\\\": \\\".github/workflows/audit-repository-organization.yml\\\",\\n  \\\"union_normalization\\\": {\\n    \\\"source_fragment\\\": \\\"docs/audit/migrations/workflow-filenames.json\\\",\\n    \\\"old_path\\\": \\\".github/workflows/organization-final-audit.yml\\\",\\n    \\\"source_baseline\\\": \\\"4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1\\\",\\n    \\\"validated_method\\\": \\\"owner-content-edits\\\"\\n  }\\n}\\n\",\"worker_encoded_identity\":{\"bytes\":1278,\"sha256\":\"e367a854498d8941bfbb940a172c818ee6edeeec29ff47c2def2edbb4b73050e\",\"git_blob\":\"dcf4700cd6818fd12b809bb26304e9886fa10db2\"}}]"
ARCHIVAL_WORKFLOW_ORIGINAL = "# Final source review: classify the 26 previously generic backlog records; retain the failed metadata-naming attempt.\n# Scope: merged e879 LEFT5 and RIGHT24 evidence with accepted archive preservation; all whole-tree gates remain mandatory.\nname: Organization final independent audit\non:\n  push:\n    branches: [maintenance/organization-final-20261223]\n    paths:\n      - .github/workflows/organization-final-audit.yml\n      - tools/maintenance/finalize_organization.py\n      - tools/maintenance/run_organization_audits.py\n      - tools/audit_catalog_payloads.py\n      - tools/audit_organization_snapshot.py\n      - tools/audit_checkpoints.py\n      - tools/research_catalog.py\n      - tools/test_research_catalog.py\n  workflow_dispatch:\npermissions:\n  contents: write\n  actions: read\nconcurrency:\n  group: organization-final-audit\n  cancel-in-progress: false\njobs:\n  audit:\n    runs-on: ubuntu-latest\n    timeout-minutes: 45\n    steps:\n      - uses: actions/checkout@v4\n        with:\n          fetch-depth: 0\n      - name: Recover exact historical source objects\n        run: |\n          python3 - <<'PY'\n          import json, re, subprocess\n          from pathlib import Path\n          commits = {\n              'f0226331937874c910faa84d6bf48c4f426e94a3',\n              'ac6c154bdc8d5c9a4dafc08ffba9e34579f28476',\n              '6fc94219c960aa020db5b655f49dc0790e2b6b50',\n              '4d4dd7f7a6b7310187c28fd19a79ecd81b584b27',\n              '8c5dc0244a1106a1f4a543fb109d75f07477cebf',\n          }\n          for path in Path('.').rglob('source_manifest.json'):\n              record = json.loads(path.read_text())\n              value = record.get('verified_source_commit') or record.get('source_commit')\n              if value is None:\n                  continue\n              if not isinstance(value, str) or not re.fullmatch('[0-9a-f]{40}', value):\n                  raise SystemExit('Invalid historical commit in ' + str(path))\n              commits.add(value)\n          for commit in sorted(commits):\n              check = subprocess.run(['git', 'cat-file', '-e', commit + '^{commit}'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n              if check.returncode:\n                  subprocess.run(['git', 'fetch', '--no-tags', '--depth=1', 'origin', commit], check=True)\n          PY\n      - name: Regenerate and independently audit the entire repository twice\n        env:\n          GH_TOKEN: ${{ github.token }}\n          PYTHONDONTWRITEBYTECODE: '1'\n        run: python3 -B tools/maintenance/run_organization_audits.py\n      - name: Commit the checked tree and publish with an unchanged-main guard\n        run: |\n          python3 - <<'PY'\n          import hashlib, json, os, subprocess\n          from pathlib import Path\n          out = Path(os.environ['RUNNER_TEMP']) / 'p196-organization-final'\n          gates = json.loads((out / 'pipeline.json').read_text())\n          required = {'catalog-check-final','composition-final','identity-final','references-final','reference-inventory-current','checkpoints-final','preservation-final','scope-final','payload-final'}\n          assert required <= {r['name'] for r in gates}\n          assert all(r['exit_code'] == 0 for r in gates)\n          scope = json.loads((out / 'scope-final/physical_source_audit.json').read_text())\n          payload = json.loads((out / 'payload-final.json').read_text())\n          assert scope['status'] == payload['status'] == 'passed'\n          assert not scope['errors'] and not scope['endpoint_package_mapping_warnings'] and not payload['errors']\n          subprocess.run(['git','add','--all'], check=True)\n          tree = subprocess.check_output(['git','write-tree'], text=True).strip()\n          subprocess.run(['git','config','user.name','github-actions[bot]'], check=True)\n          subprocess.run(['git','config','user.email','41898282+github-actions[bot]@users.noreply.github.com'], check=True)\n          counts = json.loads(Path('docs/audit/lean_ci_verification.json').read_text())['counts']\n          attestation = {'workflow_run_id':os.environ['GITHUB_RUN_ID'],'workflow_head':os.environ['GITHUB_SHA'],'checked_tree':tree,'proof_counts':counts,'scope_counts':scope['counts'],'payload_counts':payload['counts'],'pipeline_sha256':hashlib.sha256((out/'pipeline.json').read_bytes()).hexdigest(),'source_audit_sha256':hashlib.sha256((out/'scope-final/physical_source_audit.json').read_bytes()).hexdigest(),'payload_audit_sha256':hashlib.sha256((out/'payload-final.json').read_bytes()).hexdigest(),'all_final_gates_passed':True}\n          body = out / 'commit-message.txt'\n          body.write_text('Organize the complete P196 research inventory and pass independent whole-tree audits\\n\\n'\n                          'Preserve original sources, unique history, failed approaches and exact proof scopes.\\n'\n                          'Regenerate the canonical catalogs and centralized formalization backlog.\\n'\n                          'Validate all current proof identities, source mappings, archived payloads,\\n'\n                          'duplicate records, references, checkpoints and preservation in two passes.\\n\\n'\n                          + json.dumps(attestation,sort_keys=True) + '\\n')\n          subprocess.run(['git','commit','--file',str(body)], check=True)\n          head = subprocess.check_output(['git','rev-parse','HEAD'], text=True).strip()\n          subprocess.run(['git','push','origin','HEAD:refs/heads/'+os.environ['GITHUB_REF_NAME']], check=True)\n          expected = 'e879d8e8ca113534f8f0ad56649d1719d42c3b74'\n          live = subprocess.check_output(['git','ls-remote','origin','refs/heads/main'],text=True).split()[0]\n          publication = dict(attestation,commit=head,branch=os.environ['GITHUB_REF_NAME'],observed_main=live,expected_main=expected)\n          if live == expected:\n              subprocess.run(['git','merge-base','--is-ancestor',expected,'HEAD'],check=True)\n              subprocess.run(['git','push','origin','HEAD:refs/heads/main'],check=True)\n              actual = subprocess.check_output(['git','ls-remote','origin','refs/heads/main'],text=True).split()[0]\n              assert actual == head, 'Main moved after publication; review the new head'\n              publication['main_publication'] = 'published-without-force'\n              print('ORGANIZATION_PUBLISHED_MAIN',head)\n          else:\n              publication['main_publication'] = 'deferred-main-advanced-no-overwrite'\n              print('ORGANIZATION_CHECKED_MAIN_MOVED',head,live)\n          (out/'publication.json').write_text(json.dumps(publication,indent=2)+'\\n')\n          PY\n      - name: Preserve attempt diagnostics\n        if: always()\n        run: |\n          mkdir -p \"$RUNNER_TEMP/p196-organization-final\"\n          git diff --binary > \"$RUNNER_TEMP/p196-organization-final/uncommitted.patch\"\n          git status --short > \"$RUNNER_TEMP/p196-organization-final/worktree-status.txt\"\n      - name: Retain immutable full-audit evidence\n        if: always()\n        uses: actions/upload-artifact@v4\n        with:\n          name: organization-final-audit-${{ github.run_id }}-${{ github.run_attempt }}\n          path: |\n            ${{ runner.temp }}/p196-organization-final\n            docs/audit/checkpoint_audit.json\n          if-no-files-found: error\n          retention-days: 90\n"
ARCHIVAL_WORKFLOW_CURRENT = "# Final source review: classify the 26 previously generic backlog records; retain the failed metadata-naming attempt.\n# Scope: merged e879 LEFT5 and RIGHT24 evidence with accepted archive preservation; all whole-tree gates remain mandatory.\nname: Organization final independent audit\non:\n  push:\n    branches: [maintenance/organization-final-20261223]\n    paths:\n      - .github/workflows/audit-repository-organization.yml\n      - tools/maintenance/finalize_organization.py\n      - tools/maintenance/run_organization_audits.py\n      - tools/audit_catalog_payloads.py\n      - tools/audit_organization_snapshot.py\n      - tools/audit_checkpoints.py\n      - tools/research_catalog.py\n      - tools/test_research_catalog.py\n  workflow_dispatch:\npermissions:\n  contents: write\n  actions: read\nconcurrency:\n  group: organization-final-audit\n  cancel-in-progress: false\njobs:\n  audit:\n    runs-on: ubuntu-latest\n    timeout-minutes: 45\n    steps:\n      - uses: actions/checkout@v4\n        with:\n          fetch-depth: 0\n      - name: Recover exact historical source objects\n        run: |\n          python3 - <<'PY'\n          import json, re, subprocess\n          from pathlib import Path\n          commits = {\n              'f0226331937874c910faa84d6bf48c4f426e94a3',\n              'ac6c154bdc8d5c9a4dafc08ffba9e34579f28476',\n              '6fc94219c960aa020db5b655f49dc0790e2b6b50',\n              '4d4dd7f7a6b7310187c28fd19a79ecd81b584b27',\n              '8c5dc0244a1106a1f4a543fb109d75f07477cebf',\n          }\n          for path in Path('.').rglob('source_manifest.json'):\n              record = json.loads(path.read_text())\n              value = record.get('verified_source_commit') or record.get('source_commit')\n              if value is None:\n                  continue\n              if not isinstance(value, str) or not re.fullmatch('[0-9a-f]{40}', value):\n                  raise SystemExit('Invalid historical commit in ' + str(path))\n              commits.add(value)\n          for commit in sorted(commits):\n              check = subprocess.run(['git', 'cat-file', '-e', commit + '^{commit}'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n              if check.returncode:\n                  subprocess.run(['git', 'fetch', '--no-tags', '--depth=1', 'origin', commit], check=True)\n          PY\n      - name: Regenerate and independently audit the entire repository twice\n        env:\n          GH_TOKEN: ${{ github.token }}\n          PYTHONDONTWRITEBYTECODE: '1'\n        run: python3 -B tools/maintenance/run_organization_audits.py\n      - name: Commit the checked tree and publish with an unchanged-main guard\n        run: |\n          python3 - <<'PY'\n          import hashlib, json, os, subprocess\n          from pathlib import Path\n          out = Path(os.environ['RUNNER_TEMP']) / 'p196-organization-final'\n          gates = json.loads((out / 'pipeline.json').read_text())\n          required = {'catalog-check-final','composition-final','identity-final','references-final','reference-inventory-current','checkpoints-final','preservation-final','scope-final','payload-final'}\n          assert required <= {r['name'] for r in gates}\n          assert all(r['exit_code'] == 0 for r in gates)\n          scope = json.loads((out / 'scope-final/physical_source_audit.json').read_text())\n          payload = json.loads((out / 'payload-final.json').read_text())\n          assert scope['status'] == payload['status'] == 'passed'\n          assert not scope['errors'] and not scope['endpoint_package_mapping_warnings'] and not payload['errors']\n          subprocess.run(['git','add','--all'], check=True)\n          tree = subprocess.check_output(['git','write-tree'], text=True).strip()\n          subprocess.run(['git','config','user.name','github-actions[bot]'], check=True)\n          subprocess.run(['git','config','user.email','41898282+github-actions[bot]@users.noreply.github.com'], check=True)\n          counts = json.loads(Path('docs/audit/lean_ci_verification.json').read_text())['counts']\n          attestation = {'workflow_run_id':os.environ['GITHUB_RUN_ID'],'workflow_head':os.environ['GITHUB_SHA'],'checked_tree':tree,'proof_counts':counts,'scope_counts':scope['counts'],'payload_counts':payload['counts'],'pipeline_sha256':hashlib.sha256((out/'pipeline.json').read_bytes()).hexdigest(),'source_audit_sha256':hashlib.sha256((out/'scope-final/physical_source_audit.json').read_bytes()).hexdigest(),'payload_audit_sha256':hashlib.sha256((out/'payload-final.json').read_bytes()).hexdigest(),'all_final_gates_passed':True}\n          body = out / 'commit-message.txt'\n          body.write_text('Organize the complete P196 research inventory and pass independent whole-tree audits\\n\\n'\n                          'Preserve original sources, unique history, failed approaches and exact proof scopes.\\n'\n                          'Regenerate the canonical catalogs and centralized formalization backlog.\\n'\n                          'Validate all current proof identities, source mappings, archived payloads,\\n'\n                          'duplicate records, references, checkpoints and preservation in two passes.\\n\\n'\n                          + json.dumps(attestation,sort_keys=True) + '\\n')\n          subprocess.run(['git','commit','--file',str(body)], check=True)\n          head = subprocess.check_output(['git','rev-parse','HEAD'], text=True).strip()\n          subprocess.run(['git','push','origin','HEAD:refs/heads/'+os.environ['GITHUB_REF_NAME']], check=True)\n          expected = 'e879d8e8ca113534f8f0ad56649d1719d42c3b74'\n          live = subprocess.check_output(['git','ls-remote','origin','refs/heads/main'],text=True).split()[0]\n          publication = dict(attestation,commit=head,branch=os.environ['GITHUB_REF_NAME'],observed_main=live,expected_main=expected)\n          if live == expected:\n              subprocess.run(['git','merge-base','--is-ancestor',expected,'HEAD'],check=True)\n              subprocess.run(['git','push','origin','HEAD:refs/heads/main'],check=True)\n              actual = subprocess.check_output(['git','ls-remote','origin','refs/heads/main'],text=True).split()[0]\n              assert actual == head, 'Main moved after publication; review the new head'\n              publication['main_publication'] = 'published-without-force'\n              print('ORGANIZATION_PUBLISHED_MAIN',head)\n          else:\n              publication['main_publication'] = 'deferred-main-advanced-no-overwrite'\n              print('ORGANIZATION_CHECKED_MAIN_MOVED',head,live)\n          (out/'publication.json').write_text(json.dumps(publication,indent=2)+'\\n')\n          PY\n      - name: Preserve attempt diagnostics\n        if: always()\n        run: |\n          mkdir -p \"$RUNNER_TEMP/p196-organization-final\"\n          git diff --binary > \"$RUNNER_TEMP/p196-organization-final/uncommitted.patch\"\n          git status --short > \"$RUNNER_TEMP/p196-organization-final/worktree-status.txt\"\n      - name: Retain immutable full-audit evidence\n        if: always()\n        uses: actions/upload-artifact@v4\n        with:\n          name: organization-final-audit-${{ github.run_id }}-${{ github.run_attempt }}\n          path: |\n            ${{ runner.temp }}/p196-organization-final\n            docs/audit/checkpoint_audit.json\n          if-no-files-found: error\n          retention-days: 90\n"
ARCHIVAL_HELPER_LITERAL = "#!/usr/bin/env python3\n\"\"\"Run and record every organization gate before committing final bytes.\"\"\"\nimport hashlib,json,os,subprocess,sys\nfrom pathlib import Path\nROOT=Path(os.environ.get('GITHUB_WORKSPACE','.')).resolve()\nOUT=Path(os.environ.get('RUNNER_TEMP','/tmp'))/'p196-organization-final'\nOUT.mkdir(parents=True,exist_ok=True)\nenv=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',TMPDIR=str(OUT))\nrecords=[]\ndef run(name,args,allow_failure=False):\n path=OUT/(name+'.log')\n with path.open('wb') as f:p=subprocess.run(args,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT)\n data=path.read_bytes()\n records.append({'name':name,'argv':args,'exit_code':p.returncode,'log_sha256':hashlib.sha256(data).hexdigest()})\n (OUT/'pipeline.json').write_text(json.dumps(records,indent=2)+'\\n')\n print('GATE',name,'EXIT',p.returncode,flush=True)\n lines=data.decode('utf-8','replace').splitlines()\n print('\\n'.join(lines[-60 if p.returncode else -8:]),flush=True)\n if p.returncode and name.startswith('scope-'):\n  report=OUT/name/'physical_source_audit.json'\n  if report.is_file():\n   detail=json.loads(report.read_text())\n   print('SCOPE_FAILURE_DETAIL',json.dumps({k:detail.get(k) for k in ['status','errors','endpoint_package_mapping_warnings','counts']},sort_keys=True),flush=True)\n if p.returncode and not allow_failure:raise SystemExit(p.returncode)\n return p.returncode\ndef python(name,path,*args,allow_failure=False):\n return run(name,[sys.executable,'-B',path,*map(str,args)],allow_failure)\ndef scope(name):\n receipt=json.loads((ROOT/'docs/audit/lean_ci_verification.json').read_text())\n review=json.loads((ROOT/'docs/audit/organization_merge_sources.json').read_text())['annotation']\n counts=receipt['counts']\n return python(name,'tools/audit_organization_snapshot.py','--output',OUT/name,'--fetch-missing-history','--snapshot',receipt['audited_commit'],'--expected-reviews',review['reviews'],'--expected-clusters',review['clusters'],'--expected-modules',counts['active_lean_modules'],'--expected-projects',counts['registered_projects'],'--expected-endpoint-entries',counts['endpoint_entries'],'--expected-inputs',counts['mathematical_inputs'],allow_failure=name.endswith('first'))\npython('prepare','tools/maintenance/finalize_organization.py','prepare')\npython('maintenance','-m','unittest','discover','-s','tools','-p','test_*.py')\npython('source-rules','tools/verify.py','--rules-only','--report-json',OUT/'source-rules.json')\npython('composition-first','tools/check_composed_evidence.py','--include-inputs')\npython('identity-first','tools/check_lean_evidence.py')\npython('catalog-write-first','tools/research_catalog.py','--write')\nfailure=python('references-first','tools/check_references.py','--write','--json',OUT/'references-first.json',allow_failure=True)\nfailure |= python('checkpoints-first','tools/audit_checkpoints.py','--write','--check',allow_failure=True)\npython('catalog-after-audits','tools/research_catalog.py','--write')\npython('catalog-check-first','tools/research_catalog.py','--check')\n\nfailure |= python('preservation-first','tools/audit_preservation.py','--check',allow_failure=True)\nfailure |= scope('scope-first')\nfailure |= python('payload-first','tools/audit_catalog_payloads.py','--output',OUT/'payload-first.json',allow_failure=True)\nif failure:raise SystemExit('An independent gate failed; no completion record or commit is produced.')\npython('record','tools/maintenance/finalize_organization.py','record')\npython('catalog-after-record','tools/research_catalog.py','--write')\npython('references-refresh','tools/check_references.py','--write')\npython('checkpoints-refresh','tools/audit_checkpoints.py','--write','--check')\npython('catalog-write-final','tools/research_catalog.py','--write')\npython('catalog-check-final','tools/research_catalog.py','--check')\npython('composition-final','tools/check_composed_evidence.py','--include-inputs')\npython('identity-final','tools/check_lean_evidence.py')\npython('references-final','tools/check_references.py','--check','--json',OUT/'references-final.json')\npython('reference-inventory-current','-c',\"import json,sys; from pathlib import Path; current=json.loads(Path('docs/audit/reference_audit.json').read_text()); final=json.loads(Path(sys.argv[1]).read_text()); assert current==final, 'Saved reference inventory differs from final scan'; print('Saved reference inventory exactly matches the final independent scan')\",OUT/'references-final.json')\npython('checkpoints-final','tools/audit_checkpoints.py','--check')\npython('preservation-final','tools/audit_preservation.py','--check')\nscope('scope-final')\npython('payload-final','tools/audit_catalog_payloads.py','--output',OUT/'payload-final.json')\nprint('ALL_FINAL_ORGANIZATION_GATES_PASSED',flush=True)\n"
ARCHIVAL_CANONICAL_READER_SOURCE = "#!/usr/bin/env python3\n\"\"\"Resolve and verify exact physical repository migrations.\n\nThe manifest is a path/byte correspondence, never evidence of Lean acceptance.\nOld identities are bound to the named Git tree.  Changed payloads additionally\nneed an explicit edit record and recoverable old bytes; a replacement digest\nalone does not establish what changed.  Optional reversible UTF-8 edit hunks\nmake that correspondence independently checkable without storing a second copy\nof every migrated source.\n\"\"\"\n\nfrom pathlib import Path, PurePosixPath\nimport argparse\nimport hashlib\nimport json\nimport re\nimport stat\nimport subprocess\n\n\nDEFAULT_MANIFEST = \"docs/history/physical_migration.json\"\n_BLOB = re.compile(r\"[0-9a-f]{40}\\Z\")\n_MODES = {\"100644\", \"100755\"}\n_ARCHIVE_ENDINGS = (\".zip\", \".tar\", \".tar.gz\", \".tgz\", \".tar.bz2\", \".tbz2\",\n                    \".tar.xz\", \".txz\", \".gz\", \".bz2\", \".xz\", \".zst\",\n                    \".7z\", \".bin\", \".olean\", \".ilean\")\n_GENERATED_COMPRESSED = {\"docs/catalog/archives.csv.gz\"}\n\n\ndef git_blob(data):\n    return hashlib.sha1(b\"blob \" + str(len(data)).encode() + b\"\\0\" + data).hexdigest()\n\n\ndef repository_path(name):\n    \"\"\"Reject ambiguous, escaping and platform-dependent repository names.\"\"\"\n    if not isinstance(name, str) or not name or \"\\0\" in name or \"\\\\\" in name:\n        raise ValueError(\"Unsafe repository path: \" + repr(name))\n    path = PurePosixPath(name)\n    if path.is_absolute() or \"..\" in path.parts or not path.parts or str(path) != name:\n        raise ValueError(\"Unsafe repository path: \" + repr(name))\n    return name\n\n\ndef restore_edits(after, edits):\n    \"\"\"Invert ordered byte-offset hunks and verify their exact forward replay.\n\n    Each hunk has ``offset`` in the original UTF-8 bytes, ``old`` and ``new``\n    text.  The offset, not a global string replacement, disambiguates repeated\n    references and preexisting occurrences of the destination path.\n    \"\"\"\n    if not isinstance(edits, list) or not edits:\n        raise ValueError(\"content_edits must be a nonempty list\")\n    cursor = 0\n    delta = 0\n    previous_end = 0\n    before_parts = []\n    normalized = []\n    for index, item in enumerate(edits):\n        if not isinstance(item, dict):\n            raise ValueError(\"Invalid content edit at index \" + str(index))\n        offset, old, new = item.get(\"offset\"), item.get(\"old\"), item.get(\"new\")\n        if isinstance(offset, bool) or not isinstance(offset, int) or offset < 0:\n            raise ValueError(\"Invalid original byte offset at edit \" + str(index))\n        if not isinstance(old, str) or not isinstance(new, str) or old == new:\n            raise ValueError(\"Invalid or ineffective content edit at index \" + str(index))\n        old_bytes, new_bytes = old.encode(\"utf-8\"), new.encode(\"utf-8\")\n        if index and offset < previous_end:\n            raise ValueError(\"Overlapping or unordered content edits\")\n        after_offset = offset + delta\n        if after_offset < cursor or after_offset > len(after):\n            raise ValueError(\"Content edit offset is outside the current payload\")\n        if after[after_offset:after_offset + len(new_bytes)] != new_bytes:\n            raise ValueError(\"Current bytes do not match declared replacement at edit \" + str(index))\n        before_parts.extend((after[cursor:after_offset], old_bytes))\n        cursor = after_offset + len(new_bytes)\n        delta += len(new_bytes) - len(old_bytes)\n        previous_end = offset + len(old_bytes)\n        normalized.append((offset, old_bytes, new_bytes))\n    before_parts.append(after[cursor:])\n    before = b\"\".join(before_parts)\n    cursor = 0\n    replay = []\n    for offset, old, new in normalized:\n        if before[offset:offset + len(old)] != old:\n            raise ValueError(\"Recovered bytes do not match declared original fragment\")\n        replay.extend((before[cursor:offset], new))\n        cursor = offset + len(old)\n    replay.append(before[cursor:])\n    if b\"\".join(replay) != after:\n        raise ValueError(\"Content edit forward replay does not recover current bytes\")\n    return before\n\n\nclass PhysicalMigration:\n    \"\"\"One exact migration from ``base_commit`` to the current physical tree.\"\"\"\n\n    def __init__(self, root, document=None):\n        self.root = Path(root).resolve()\n        self.document = document\n        self.present = document is not None\n        self.moves = {}\n        self.edits = {}\n        self.new_files = {}\n        self._old_for_new = {}\n        self._baseline = None\n        if document is None:\n            return\n        if not isinstance(document, dict) or document.get(\"schema_version\") != 1:\n            raise ValueError(\"Unsupported physical migration manifest schema\")\n        if not _BLOB.fullmatch(str(document.get(\"base_commit\", \"\"))):\n            raise ValueError(\"Physical migration requires an exact base_commit\")\n        for field in (\"moves\", \"edits\"):\n            if not isinstance(document.get(field), list):\n                raise ValueError(\"Physical migration requires a \" + field + \" list\")\n        for row in document[\"moves\"]:\n            if not isinstance(row, dict):\n                raise ValueError(\"Invalid migration move record\")\n            old = repository_path(row.get(\"old_path\"))\n            new = repository_path(row.get(\"new_path\"))\n            if old in self.moves:\n                raise ValueError(\"Duplicate migration source: \" + old)\n            if new in self._old_for_new:\n                raise ValueError(\"Multiple migration sources share a destination: \" + new)\n            self._check_record(row, old)\n            if row.get(\"old_mode\") not in _MODES or row.get(\"new_mode\") not in _MODES:\n                raise ValueError(\"Unsupported migration file mode: \" + old)\n            self.moves[old] = row\n            self._old_for_new[new] = old\n        for row in document[\"edits\"]:\n            if not isinstance(row, dict):\n                raise ValueError(\"Invalid migration edit record\")\n            name = repository_path(row.get(\"path\"))\n            current = self.resolve(name)\n            if current in self.edits:\n                raise ValueError(\"Duplicate migration edit destination: \" + current)\n            self._check_record(row, name)\n            move = self.moves.get(self._old_for_new.get(current, \"\"))\n            if move and any(move[key] != row[key] for key in (\"old_blob\", \"new_blob\")):\n                raise ValueError(\"Move/edit identity disagreement: \" + current)\n            if row[\"old_blob\"] == row[\"new_blob\"]:\n                raise ValueError(\"Stale migration edit record: \" + current)\n            self.edits[current] = row\n        additions = document.get(\"new_files\", [])\n        if not isinstance(additions, list):\n            raise ValueError(\"Physical migration new_files must be a list\")\n        for row in additions:\n            if not isinstance(row, dict):\n                raise ValueError(\"Invalid declared new file\")\n            name = repository_path(row.get(\"path\"))\n            if name in self.new_files:\n                raise ValueError(\"Duplicate declared new file: \" + name)\n            if not _BLOB.fullmatch(str(row.get(\"blob\", \"\"))):\n                raise ValueError(\"Missing exact new-file blob: \" + name)\n            if row.get(\"mode\") not in _MODES:\n                raise ValueError(\"Unsupported new-file mode: \" + name)\n            if not isinstance(row.get(\"reason\"), str) or not row[\"reason\"].strip():\n                raise ValueError(\"Missing new-file reason: \" + name)\n            self.new_files[name] = row\n\n    @staticmethod\n    def _check_record(row, name):\n        for key in (\"old_blob\", \"new_blob\"):\n            if not _BLOB.fullmatch(str(row.get(key, \"\"))):\n                raise ValueError(\"Missing exact \" + key + \" for \" + name)\n        if not isinstance(row.get(\"reason\"), str) or not row[\"reason\"].strip():\n            raise ValueError(\"Missing migration reason: \" + name)\n\n    def resolve(self, name):\n        name = repository_path(name)\n        return self.moves.get(name, {}).get(\"new_path\", name)\n\n    def original_path(self, current):\n        \"\"\"Return the exact pre-migration owner of a current destination.\"\"\"\n        current = repository_path(current)\n        return self._old_for_new.get(current, current)\n\n    def baseline_entries(self):\n        \"\"\"Expose immutable Git-tree identities without returning mutable state.\"\"\"\n        return {name: {\"git_blob_sha1\": blob, \"git_mode\": mode, \"kind\": kind}\n                for name, (blob, mode, kind) in self._tree().items()}\n\n    def _path(self, name):\n        name = repository_path(name)\n        path = self.root / name\n        if not path.resolve().is_relative_to(self.root):\n            raise ValueError(\"Migration path escapes the repository: \" + name)\n        current = path\n        while current != self.root:\n            if current.is_symlink():\n                raise ValueError(\"Migration path is or traverses a symbolic link: \" + name)\n            current = current.parent\n        if not path.is_file():\n            raise ValueError(\"Migration destination is missing or is not a regular file: \" + name)\n        return path\n\n    def _tree(self):\n        if self._baseline is not None:\n            return self._baseline\n        if not self.present:\n            self._baseline = {}\n            return self._baseline\n        command = [\"git\", \"ls-tree\", \"-r\", \"-z\", self.document[\"base_commit\"]]\n        result = subprocess.run(command, cwd=self.root, capture_output=True)\n        if result.returncode:\n            raise ValueError(\"Migration baseline Git tree is unavailable: \" + self.document[\"base_commit\"])\n        rows = {}\n        for entry in result.stdout.split(b\"\\0\"):\n            if not entry:\n                continue\n            header, name = entry.split(b\"\\t\", 1)\n            mode, kind, blob = header.decode(\"ascii\").split(\" \")\n            rows[name.decode(\"utf-8\")] = (blob, mode, kind)\n        self._baseline = rows\n        return rows\n\n    def _bind_before(self, old, row):\n        entry = self._tree().get(old)\n        if entry is None or entry[2] != \"blob\" or entry[0] != row[\"old_blob\"]:\n            raise ValueError(\"Migration source does not match the baseline Git tree: \" + old)\n        if \"old_mode\" in row and entry[1] != row[\"old_mode\"]:\n            raise ValueError(\"Migration old mode does not match the baseline Git tree: \" + old)\n        return entry[1]\n\n    def _original_blob(self, old, row):\n        self._bind_before(old, row)\n        result = subprocess.run([\"git\", \"cat-file\", \"blob\", row[\"old_blob\"]],\n                                cwd=self.root, capture_output=True)\n        if result.returncode:\n            raise ValueError(\"Migration original Git blob is unavailable: \" + old)\n        if git_blob(result.stdout) != row[\"old_blob\"]:\n            raise ValueError(\"Migration recovered blob has the wrong identity: \" + old)\n        return result.stdout\n\n    def read_before(self, name):\n        \"\"\"Read the exact pre-migration payload named by an old/current path.\n\n        For legacy preservation guards, pass their pre-migration current path\n        after applying any older prefix mapping.  A path without a move/edit\n        entry still has to exist physically; the map cannot supply missing data.\n        \"\"\"\n        name = repository_path(name)\n        current = self.resolve(name)\n        old = self._old_for_new.get(current, name)\n        move = self.moves.get(old)\n        edit = self.edits.get(current)\n        row = move or edit\n        path = self._path(current)\n        after = path.read_bytes()\n        if row is None:\n            if self.present:\n                baseline = self._tree().get(old)\n                if baseline is None:\n                    raise ValueError(\"No pre-migration payload exists in the baseline Git tree: \" + old)\n                if baseline[2] != \"blob\" or git_blob(after) != baseline[0]:\n                    raise ValueError(\"Undeclared edit of a baseline file: \" + old)\n                mode = \"100755\" if path.stat().st_mode & stat.S_IXUSR else \"100644\"\n                if mode != baseline[1]:\n                    raise ValueError(\"Unpreserved baseline file mode: \" + current)\n            return after\n        old_mode = self._bind_before(old, row)\n        mode = \"100755\" if path.stat().st_mode & stat.S_IXUSR else \"100644\"\n        expected_mode = move[\"new_mode\"] if move else old_mode\n        if mode != expected_mode:\n            raise ValueError(\"Migration destination has an unrecorded file mode: \" + current)\n        if git_blob(after) != row[\"new_blob\"]:\n            raise ValueError(\"Migration destination bytes differ from the reviewed new blob: \" + current)\n        if move and move[\"new_mode\"] != move[\"old_mode\"]:\n            raise ValueError(\"Physical migration may not change executable modes: \" + current)\n        if row[\"old_blob\"] == row[\"new_blob\"]:\n            return after\n        if edit is None:\n            raise ValueError(\"Content-changed move has no reviewed edit record: \" + current)\n        immutable = (row.get(\"immutable\", False) or edit.get(\"immutable\", False)\n                     or row.get(\"reference_policy\") == \"historical\"\n                     or edit.get(\"reference_policy\") == \"historical\"\n                     or (old.lower().endswith(_ARCHIVE_ENDINGS)\n                         and old not in _GENERATED_COMPRESSED))\n        if immutable:\n            raise ValueError(\"Immutable archive or saved binary payload was edited: \" + old)\n        if \"content_edits\" in edit:\n            before = restore_edits(after, edit[\"content_edits\"])\n        else:\n            before = self._original_blob(old, row)\n        if git_blob(before) != row[\"old_blob\"]:\n            raise ValueError(\"Declared content edits do not recover the original blob: \" + old)\n        return before\n\n    def validate(self):\n        \"\"\"Return all correspondence failures without certifying proof meaning.\"\"\"\n        errors = []\n        if not self.present:\n            return errors\n        try:\n            baseline = self._tree()\n        except ValueError as error:\n            return [str(error)]\n        destinations = set(self._old_for_new)\n        for old, row in self.moves.items():\n            if old != row[\"new_path\"] and old not in destinations:\n                path = self.root / old\n                if path.exists() or path.is_symlink():\n                    errors.append(\"Migrated source remains at its old path: \" + old)\n        owners = {}\n        for old, (blob, mode, kind) in baseline.items():\n            current = self.resolve(old)\n            if current in owners:\n                errors.append(\"Multiple baseline files map to one destination: \" + current)\n            owners[current] = old\n            try:\n                if kind != \"blob\" or mode not in _MODES:\n                    raise ValueError(\"Unsupported baseline entry type or mode: \" + old)\n                before = self.read_before(old)\n                if git_blob(before) != blob:\n                    raise ValueError(\"Undeclared edit of a baseline file: \" + old)\n                path = self._path(current)\n                current_mode = \"100755\" if path.stat().st_mode & stat.S_IXUSR else \"100644\"\n                if current_mode != mode:\n                    raise ValueError(\"Unpreserved baseline file mode: \" + current)\n            except (ValueError, OSError, UnicodeError) as error:\n                errors.append(str(error))\n        # Entries not belonging to the base are errors, not a way to disguise\n        # an addition, deletion or unrelated historical blob as a migration.\n        for old in self.moves.keys() - baseline.keys():\n            errors.append(\"Migration source is absent from the baseline Git tree: \" + old)\n        for current in self.edits.keys() - destinations:\n            if current not in baseline:\n                errors.append(\"Edited source is absent from the baseline Git tree: \" + current)\n        for current, row in self.new_files.items():\n            if current in baseline or current in owners or current in self.edits:\n                errors.append(\"Declared new file collides with a baseline or migrated source: \" + current)\n            try:\n                path = self._path(current)\n                if git_blob(path.read_bytes()) != row[\"blob\"]:\n                    raise ValueError(\"Declared new-file bytes differ from its exact blob: \" + current)\n                mode = \"100755\" if path.stat().st_mode & stat.S_IXUSR else \"100644\"\n                if mode != row[\"mode\"]:\n                    raise ValueError(\"Declared new-file mode differs: \" + current)\n            except (ValueError, OSError) as error:\n                errors.append(str(error))\n        return errors\n\n\ndef load_migration(root, manifest_path=None, *, required=False):\n    \"\"\"Load the shared manifest; legacy trees may legitimately have none.\"\"\"\n    root = Path(root)\n    path = root / (manifest_path or DEFAULT_MANIFEST)\n    if not path.exists():\n        if required:\n            raise ValueError(\"Physical migration manifest is missing: \" + str(path))\n        return PhysicalMigration(root)\n    if path.is_symlink():\n        raise ValueError(\"Physical migration manifest must not be a symbolic link\")\n    return PhysicalMigration(root, json.loads(path.read_text()))\n\n\ndef main():\n    parser = argparse.ArgumentParser(description=__doc__)\n    parser.add_argument(\"--check\", action=\"store_true\", required=True)\n    parser.add_argument(\"--manifest\", default=DEFAULT_MANIFEST)\n    args = parser.parse_args()\n    try:\n        migration = load_migration(Path(__file__).resolve().parents[1], args.manifest, required=True)\n        errors = migration.validate()\n    except (ValueError, OSError) as error:\n        errors = [str(error)]\n    if errors:\n        print(\"\\n\".join(errors))\n        return 1\n    print(\"PASS: \" + str(len(migration.moves)) + \" exact file mappings and \"\n          + str(len(migration.edits)) + \" reviewed content edits; no proof verification implied\")\n    return 0\n\n\nif __name__ == \"__main__\":\n    raise SystemExit(main())\n"
ARCHIVAL_CANONICAL_READER_PIN = {"bytes":18001,"sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece","git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"}

def archival_rename_cases(case):
    """Exercise the observed two-owner shapes and the unchanged canonical reader."""
    entries = json.loads(ARCHIVAL_MOVE_ENTRIES)
    observations = json.loads(ARCHIVAL_OBSERVED_ROWS)
    move, edit = [json.loads(row["raw_utf8"]) for row in observations]
    for row in observations:
        case.assertEqual(W.identity(row["raw_utf8"].encode()), row["raw_identity"])
        case.assertEqual(W.identity(row["worker_encoded_utf8"].encode()),
                         row["worker_encoded_identity"])
        case.assertEqual(W.encoded(json.loads(row["raw_utf8"])),
                         row["worker_encoded_utf8"].encode())
    case.assertEqual(W.identity(ARCHIVAL_CANONICAL_READER_SOURCE.encode()),
                     ARCHIVAL_CANONICAL_READER_PIN)
    namespace = {"__name__": "archival_canonical_reader_fixture",
                 "__file__": str(ROOT / "physical_migration.fixture.py")}
    exec(compile(ARCHIVAL_CANONICAL_READER_SOURCE,
                 "<authenticated-physical-migration>", "exec"), namespace)
    migration = SimpleNamespace(**namespace)
    C = authentic_checkpoint_origins()
    source_pin = {"bytes": 320536,
                  "sha256": "add817c1c67e22610f5e44b67d781cd1437ea029e6a4760762be9ce6474498e1",
                  "git_blob": "ffb5638a6e16cede67b92ccbc2c2416815837f27"}
    component = {
        "name": "C45-research-navigation-and-historical-verification-infrastructure",
        "source": source_pin, "entries": copy.deepcopy(entries)}
    workflow_entry, helper_entry = entries
    old_workflow, new_workflow = (workflow_entry["archival_rename_from"],
                                  workflow_entry["path"])
    old_helper, new_helper = (helper_entry["archival_rename_from"], helper_entry["path"])
    original_workflow = move["old_path"]
    workflow_body, original_body, helper_body = (
        ARCHIVAL_WORKFLOW_CURRENT.encode(), ARCHIVAL_WORKFLOW_ORIGINAL.encode(),
        ARCHIVAL_HELPER_LITERAL.encode())
    case.assertEqual(W.identity(workflow_body), W.triple(workflow_entry["after"]))
    case.assertEqual(W.identity(helper_body), W.triple(helper_entry["after"]))
    case.assertEqual(migration.restore_edits(workflow_body, edit["content_edits"]), original_body)
    for entry in entries:
        case.assertEqual(W.archival_relocation(entry), entry["archival_rename_from"])
    case.assertIsNone(W.archival_relocation({"path": "ordinary.txt"}))
    for label, key, value in (
        ("null source", "archival_rename_from", None),
        ("unsupported source", "archival_rename_from", "other.py"),
        ("different destination", "path", new_workflow + ".other"),
        ("mutable", "immutable", False),
        ("live disposition", "policy", "live"),
        ("invented origin", "origin", {"commit": "a" * 40}),
        ("content edit", "source_to_current", [{"offset": 0, "old": "a", "new": "b"}]),
        ("wrong current selector", "source_pointer", "/operations/5"),
        ("wrong retired selector", "retired_source_pointer", "/operations/4"),
        ("general deletion", "after", None),
        ("wrong current blob", "after", {**workflow_entry["after"], "git_blob": "1" * 40}),
        ("wrong current mode", "after", {**workflow_entry["after"], "mode": "100755"}),
        ("untyped byte count", "after", {**workflow_entry["after"], "bytes": 7305.0}),
        ("mixed generator marker", "rename_from", old_workflow),
    ):
        bad = copy.deepcopy(workflow_entry)
        bad[key] = value
        with case.subTest(archival_entry_rejection=label):
            with case.assertRaises(ValueError):
                W.archival_relocation(bad)

    generator_old = "research/prefixes/forward-invariant-census/repro/gen_fwd_agent124.py"
    generator_new = "research/prefixes/forward-invariant-census/repro/generate_forward_invariant_census.py"
    generator_original = "sprint/agent-02/repro/gen_fwd_agent124.py"
    generator_body = GENERATOR_RENAME_BODY.encode()
    generator_row = json.loads(GENERATOR_RENAME_OWNER_ROW)
    generator_tuple = {**W.identity(generator_body), "mode": "100644"}
    generator_entry = {
        "path": generator_new, "rename_from": generator_old,
        "baseline_original_path": generator_original,
        "before": generator_tuple, "after": generator_tuple,
        "rename_owner_preimage": W.identity(GENERATOR_RENAME_OWNER_ROW.encode()),
        "origin": None, "source_to_current": [], "immutable": True,
        "policy": "historical", "source_pointer": "/literal_move"}
    generator_component = {"name": "exact-generator-name",
                           "source": {"git_blob": "a" * 40}, "entries": [generator_entry]}
    initial = {
        old_workflow: {key: workflow_entry["before"][key] for key in ("git_blob", "mode")},
        old_helper: {key: helper_entry["before"][key] for key in ("git_blob", "mode")},
        generator_old: {key: generator_tuple[key] for key in ("git_blob", "mode")},
    }
    kept_body = b"Complete unrelated owner and metadata stay literal.\n"
    kept_pin = {**W.identity(kept_body), "mode": "100644"}
    initial["kept.txt"] = {key: kept_pin[key] for key in ("git_blob", "mode")}
    earlier = {"name": "prior-exact-source-context", "source": {"git_blob": "b" * 40},
               "entries": [{"path": old_workflow, "before": workflow_entry["before"],
                            "after": workflow_entry["before"], "source_pointer": "/prior"}]}
    original_initial = copy.deepcopy(initial)
    for label, state, parts in (
        ("missing source", {k: v for k, v in initial.items() if k != old_helper}, [component]),
        ("changed source", {**initial, old_helper: {"git_blob": "1" * 40, "mode": "100644"}},
         [component]),
        ("occupied destination", {**initial, new_helper: initial[old_helper]}, [component]),
        ("duplicate archival component", initial, [component, copy.deepcopy(component)]),
        ("file prefix", {**initial, new_helper.rsplit("/", 1)[0]: initial[old_helper]}, [component]),
        ("case collision", {**initial, new_helper.upper(): initial[old_helper]}, [component]),
    ):
        with case.subTest(archival_inventory_rejection=label):
            with case.assertRaises(ValueError):
                W.compose_inventory(state, parts)
    delete = {"name": "unsupported-delete", "source": {}, "entries": [
        {"path": old_helper, "before": helper_entry["before"], "after": None}]}
    with case.assertRaises((ValueError, TypeError, KeyError)):
        W.compose_inventory(initial, [delete])

    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        candidate, output = root / "candidate", root / "output"
        candidate.mkdir()
        output.mkdir()
        observed = {
            new_workflow: workflow_entry["after"], new_helper: helper_entry["after"],
            generator_new: generator_tuple, "kept.txt": kept_pin}
        bodies = {new_workflow: workflow_body, new_helper: helper_body,
                  generator_new: generator_body, "kept.txt": kept_body}
        baseline = {
            original_workflow: {"git_blob": W.identity(original_body)["git_blob"], "mode": "100644"},
            old_helper: initial[old_helper], generator_original: initial[generator_old]}
        dummy_moves = []
        # Exact observed workflow owner index13 remains exercised, with the
        # unchanged generator owner at0 and12 unrelated complete baseline owners.
        for index in range(12):
            old, new = "original/kept-" + str(index), "archive/kept-" + str(index)
            body = ("Unrelated baseline body " + str(index) + "\n").encode()
            pin = {**W.identity(body), "mode": "100644"}
            row = {"old_path": old, "new_path": new, "old_blob": pin["git_blob"],
                   "new_blob": pin["git_blob"], "old_mode": "100644", "new_mode": "100644",
                   "reason": "Unrelated fixture correspondence",
                   "unknown_history": {"preserved": [index, "complete"]}}
            dummy_moves.append(row)
            initial[new] = {key: pin[key] for key in ("git_blob", "mode")}
            observed[new] = pin
            baseline[old] = initial[new]
            bodies[new] = body
        for name, body in bodies.items():
            path = candidate / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(body)
            path.chmod(0o644)
        preserved_initial = copy.deepcopy(initial)
        expected, chains = W.compose_inventory(
            initial, [earlier, generator_component, component])
        case.assertEqual(initial, preserved_initial)
        case.assertEqual(expected, {name: {key: pin[key] for key in ("git_blob", "mode")}
                                    for name, pin in observed.items()})
        case.assertEqual(chains[new_workflow][0]["entry"]["path"], old_workflow)
        case.assertEqual(chains[new_workflow][-1]["component"], component["name"])
        unrelated = {"path": "kept.txt", "blob": kept_pin["git_blob"], "mode": "100644",
                     "reason": "Unrelated addition", "unknown": {"complete": True}}
        source_map = {"schema_version": 1, "base_commit": W.BASE,
                      "unknown_top": {"preserved": ["full", 2]},
                      "moves": [generator_row, *dummy_moves, move],
                      "edits": [edit], "new_files": [unrelated]}
        raw = L.enc(source_map)
        measured = SimpleNamespace(exact_text_hunks=mock.Mock(
            side_effect=AssertionError("Literal archival move must not rediff payloads")))
        def original_blob(oid):
            if oid != W.identity(original_body)["git_blob"]:
                raise AssertionError("Unexpected Git blob request in isolated fixture")
            return original_body
        with mock.patch.object(W, "REPO", candidate), \
             mock.patch.object(W, "OUT", output), \
             mock.patch.object(W, "clock", return_value=None), \
             mock.patch.object(W, "blob", side_effect=original_blob), \
             mock.patch.object(subprocess, "run", side_effect=AssertionError("No real process/Git fixture")):
            maps = W.scan_map(raw, B)
            editor = W.Rows(raw, L)
            W.relocate_generator_owner(raw, maps, baseline, observed, chains, editor)
            held = W.relocate_archival_owners(
                raw, maps, baseline, observed, initial, chains, set(), editor, L, migration)
            case.assertEqual(held, {new_workflow, new_helper})
            case.assertEqual(len(editor.operations), 4)
            case.assertEqual(editor.operations[1]["selector"],
                             {"old_path": original_workflow, "new_path": old_workflow})
            case.assertEqual(editor.operations[2]["selector"], {"path": old_workflow})
            case.assertEqual(editor.operations[3]["selector"],
                             {"old_path": old_helper, "new_path": new_helper})
            case.assertEqual(maps[3][original_workflow], new_workflow)
            case.assertEqual(maps[3][old_helper], new_helper)
            W.update_baseline(raw, maps, baseline, observed, initial, chains,
                              held, editor, L, measured, migration)
            W.update_additions(raw, maps, baseline, observed, initial, chains,
                               held, editor, L, measured, migration)
            case.assertEqual(len(editor.operations), 4)
            result, proof = B.update(raw, {"base_commit": W.BASE,
                                          "operations": editor.operations}, output, L)
            decoded = json.loads(result)
            case.assertEqual(decoded["unknown_top"], source_map["unknown_top"])
            case.assertEqual(decoded["new_files"], [unrelated])
            case.assertEqual(decoded["moves"][1:13], dummy_moves)
            for before, after, path_key in (
                (move, decoded["moves"][13], "new_path"),
                (edit, decoded["edits"][0], "path"),
            ):
                case.assertEqual(after[path_key], new_workflow)
                for key, value in before.items():
                    if key != path_key:
                        case.assertEqual(after[key], value)
                followup = after["source_preservation_followups"][-1]
                case.assertTrue(followup["current_archival_payload_immutable"])
                case.assertTrue(followup["prior_baseline_content_inverse_preserved"])
                case.assertFalse(followup["native_acceptance_claimed"])
                case.assertEqual(followup["original_execution_status"], "UNKNOWN")
                case.assertEqual(followup["original_reference_policy_retained"], "live")
            case.assertEqual(decoded["moves"][14]["old_path"], old_helper)
            case.assertEqual(decoded["moves"][14]["new_path"], new_helper)
            case.assertEqual(decoded["moves"][14]["old_blob"], decoded["moves"][14]["new_blob"])
            validation = W.validate_map(result, observed, baseline, L, B, migration, C, [])
            case.assertEqual(validation["baseline_files"], 15)
            case.assertEqual(validation["moves"], 15)
            case.assertEqual(validation["edits"], 1)
            case.assertTrue(validation["all_current_tracked_files_owned_except_self_map"])
            reader = migration.PhysicalMigration(candidate, document=decoded)
            reader._baseline = {old: (pin["git_blob"], pin["mode"], "blob")
                                for old, pin in baseline.items()}
            case.assertEqual(reader.validate(), [])
            case.assertEqual(reader.read_before(original_workflow), original_body)
            case.assertEqual(reader.read_before(old_helper), helper_body)
            case.assertEqual(reader.original_path(new_workflow), original_workflow)
            case.assertTrue(proof["full_inverse_exact"])
            case.assertTrue(proof["all_other_map_bytes_preserved"])
            restored, cursor = [], 0
            for span in proof["inverse"]:
                removed = span["before"].encode()
                case.assertEqual(result[span["offset"]:span["offset"] + len(removed)], removed)
                restored.extend((result[cursor:span["offset"]], span["after"].encode()))
                cursor = span["offset"] + len(removed)
            case.assertEqual(b"".join(restored + [result[cursor:]]), raw)
            measured.exact_text_hunks.assert_not_called()
            case.assertFalse((candidate / old_workflow).exists())
            case.assertFalse((candidate / old_helper).exists())
            for name, body in bodies.items():
                case.assertEqual((candidate / name).read_bytes(), body)
            # The canonical inverse gate must still reject a falsely frozen
            # earlier live edit; the new worker does not relax that gate.
            frozen_document = copy.deepcopy(decoded)
            frozen_document["moves"][13]["reference_policy"] = "historical"
            frozen_reader = migration.PhysicalMigration(candidate, document=frozen_document)
            frozen_reader._baseline = reader._baseline
            case.assertTrue(any("Immutable" in x for x in frozen_reader.validate()))

            # The streaming adapter permits only this exact helper append.
            # Its ordinary edit/new-file and whole-map inverse checks remain active.
            for index, (label, mutate) in enumerate((
                ("unsupported move source", lambda row: row.update(old_path="other.py")),
                ("unsupported move destination", lambda row: row.update(new_path=new_helper + ".other")),
                ("changed original payload", lambda row: row.update(old_blob="0" * 40)),
                ("changed current payload", lambda row: row.update(new_blob="1" * 40)),
                ("untyped original bytes", lambda row: row.update(old_bytes=4724.0)),
                ("untyped current bytes", lambda row: row.update(new_bytes=4724.0)),
                ("mutable append", lambda row: row.update(immutable=False)),
                ("missing provenance", lambda row: row.pop("source_preservation_followups")),
                ("invented execution credit", lambda row:
                    row["source_preservation_followups"][0].update(original_execution_status="PASS")),
                ("wrong component source", lambda row:
                    row["source_preservation_followups"][0]["source"]["components"][-1]
                       ["source"].update(git_blob="2" * 40)),
            )):
                bad_after = copy.deepcopy(decoded["moves"][14])
                mutate(bad_after)
                rejected_output = root / ("adapter-rejected-" + str(index))
                rejected_output.mkdir()
                with case.subTest(archival_adapter_rejection=label), \
                     mock.patch.object(W, "OUT", rejected_output):
                    bad_editor = W.Rows(raw, L)
                    bad_editor.put("moves", None, bad_after)
                    with case.assertRaises(ValueError):
                        B.update(raw, {"base_commit": W.BASE,
                                       "operations": bad_editor.operations}, rejected_output, L)

            labels = (
                "missing workflow move", "missing workflow edit", "wrong complete owner",
                "wrong original workflow", "wrong original helper", "invented same-path baseline",
                "helper prior move", "helper prior edit", "destination addition",
                "retired observed endpoint", "wrong observed payload", "wrong initial source",
                "held original", "held destination", "wrong component", "wrong source",
                "only one move", "later stage", "invalid inverse", "invalid forward",
                "selected owner twice",
            )
            for index, label in enumerate(labels):
                bad_map, bad_base, bad_observed = (copy.deepcopy(source_map),
                                                  copy.deepcopy(baseline), copy.deepcopy(observed))
                bad_initial, bad_chains, bad_held = copy.deepcopy(initial), copy.deepcopy(chains), set()
                if label == "missing workflow move":
                    bad_map["moves"].pop()
                elif label == "missing workflow edit":
                    bad_map["edits"] = []
                elif label == "wrong complete owner":
                    bad_map["moves"][13]["reason"] += " changed"
                elif label == "wrong original workflow":
                    bad_base[original_workflow]["git_blob"] = "a" * 40
                elif label == "wrong original helper":
                    bad_base[old_helper]["git_blob"] = "b" * 40
                elif label == "invented same-path baseline":
                    bad_base[old_workflow] = initial[old_workflow]
                elif label == "helper prior move":
                    bad_map["moves"].append({"old_path": old_helper, "new_path": old_helper,
                        "old_blob": helper_entry["before"]["git_blob"],
                        "new_blob": helper_entry["before"]["git_blob"],
                        "old_mode": "100644", "new_mode": "100644", "reason": "unexpected"})
                elif label == "helper prior edit":
                    bad_map["edits"].append({"path": old_helper,
                        "old_blob": helper_entry["before"]["git_blob"],
                        "new_blob": helper_entry["before"]["git_blob"], "reason": "unexpected"})
                elif label == "destination addition":
                    bad_map["new_files"].append({"path": new_workflow,
                        "blob": workflow_entry["after"]["git_blob"], "mode": "100644",
                        "reason": "colliding owner"})
                elif label == "retired observed endpoint":
                    bad_observed[old_workflow] = workflow_entry["before"]
                elif label == "wrong observed payload":
                    bad_observed[new_helper]["sha256"] = "0" * 64
                elif label == "wrong initial source":
                    bad_initial[old_helper]["git_blob"] = "c" * 40
                elif label == "held original":
                    bad_held.add(old_workflow)
                elif label == "held destination":
                    bad_held.add(new_helper)
                elif label == "wrong component":
                    bad_chains[new_workflow][-1]["component"] = "not-C45"
                elif label == "wrong source":
                    bad_chains[new_workflow][-1]["source"]["git_blob"] = "d" * 40
                elif label == "only one move":
                    del bad_chains[new_helper]
                elif label == "later stage":
                    bad_chains[new_workflow].append({"component": "later", "source": {},
                        "entry": {"path": new_workflow, "before": workflow_entry["after"],
                                  "after": workflow_entry["after"], "source_pointer": "/later"}})
                bad_raw = L.enc(bad_map)
                rejected_output = root / ("rejected-" + str(index))
                rejected_output.mkdir()
                with case.subTest(archival_owner_rejection=label), \
                     mock.patch.object(W, "OUT", rejected_output):
                    bad_editor = W.Rows(bad_raw, L)
                    bad_maps = W.scan_map(bad_raw, B)
                    if label == "selected owner twice":
                        bad_editor.put("moves", move, copy.deepcopy(move), bad_maps[0][old_workflow])
                    with case.assertRaises(ValueError):
                        if label == "invalid inverse":
                            with mock.patch.object(migration, "restore_edits", return_value=b"wrong"):
                                W.relocate_archival_owners(bad_raw, bad_maps, bad_base, bad_observed,
                                    bad_initial, bad_chains, bad_held, bad_editor, L, migration)
                        elif label == "invalid forward":
                            with mock.patch.object(L, "forward", return_value=b"wrong"):
                                W.relocate_archival_owners(bad_raw, bad_maps, bad_base, bad_observed,
                                    bad_initial, bad_chains, bad_held, bad_editor, L, migration)
                        else:
                            W.relocate_archival_owners(bad_raw, bad_maps, bad_base, bad_observed,
                                bad_initial, bad_chains, bad_held, bad_editor, L, migration)
            for old, current in ((old_workflow, new_workflow), (old_helper, new_helper)):
                retired = candidate / old
                retired.parent.mkdir(parents=True, exist_ok=True)
                retired.symlink_to(candidate / current)
                try:
                    with case.assertRaises(ValueError):
                        W.relocate_archival_owners(raw, W.scan_map(raw, B), baseline, observed,
                            initial, chains, set(), W.Rows(raw, L), L, migration)
                finally:
                    retired.unlink()
            (candidate / new_workflow).write_bytes(workflow_body + b"changed")
            try:
                with case.assertRaises(ValueError):
                    W.relocate_archival_owners(raw, W.scan_map(raw, B), baseline, observed,
                        initial, chains, set(), W.Rows(raw, L), L, migration)
            finally:
                (candidate / new_workflow).write_bytes(workflow_body)
            with case.assertRaises(ValueError):
                W.relocate_archival_owners(raw, maps, baseline, observed,
                    initial, chains, held, editor, L, migration)
            empty = W.Rows(raw, L)
            case.assertEqual(W.relocate_archival_owners(
                raw, W.scan_map(raw, B), baseline, observed, initial, {}, set(),
                empty, L, migration), set())
            case.assertEqual(empty.operations, [])


class UnionAccountingTests(unittest.TestCase):
    def test_source_chain_rejects_stale_preimage(self):
        initial = {"x.txt": {"git_blob": "1" * 40, "mode": "100644"}}
        components = [{"name": "one", "source": {},
                       "entries": [{"path": "x.txt", "before": {"git_blob": "2" * 40,
                         "mode": "100644"}, "after": {"git_blob": "3" * 40,
                         "mode": "100644"}}]}]
        with self.assertRaisesRegex(ValueError, "preimage"):
            W.compose_inventory(initial, components)

    def test_source_chain_rejects_existing_addition(self):
        initial = {"x.txt": {"git_blob": "1" * 40, "mode": "100644"}}
        component = {"name": "one", "source": {}, "entries": [
            {"path": "x.txt", "before": None,
             "after": {"git_blob": "2" * 40, "mode": "100644"}}]}
        with self.assertRaisesRegex(ValueError, "already exists"):
            W.compose_inventory(initial, [component])

    def test_source_chain_preserves_unrelated_and_prior_stage(self):
        initial = {"x.txt": {"git_blob": "1" * 40, "mode": "100644"},
                   "kept.txt": {"git_blob": "4" * 40, "mode": "100644"}}
        before = copy.deepcopy(initial)
        components = [
            {"name": "one", "source": {"git_blob": "a" * 40}, "entries": [
                {"path": "x.txt", "before": initial["x.txt"],
                 "after": {"git_blob": "2" * 40, "mode": "100644"}}]},
            {"name": "two", "source": {"git_blob": "b" * 40}, "entries": [
                {"path": "x.txt", "before": {"git_blob": "2" * 40, "mode": "100644"},
                 "after": {"git_blob": "3" * 40, "mode": "100644"}}]}]
        result, chains = W.compose_inventory(initial, components)
        self.assertEqual(initial, before)
        self.assertEqual(result["kept.txt"], before["kept.txt"])
        self.assertEqual(result["x.txt"]["git_blob"], "3" * 40)
        self.assertEqual([item["component"] for item in chains["x.txt"]], ["one", "two"])

        # Exercise the actual aggregate component gate without a native invocation.
        self.assertEqual(W.MAX_CHANGES, 32768)
        self.assertEqual(W.MAX_COMPONENTS, 64)
        def parts_for(counts):
            components = [{"name": "capacity-" + str(i), "source": {"git_blob": "s"},
                           "entries": [{}] * count} for i, count in enumerate(counts)]
            packets = {"p": {"schema": "p196.complete-union-accounting.component-data.v1",
                             "components": components}, "s": {}}
            plan = {"schema": "p196.complete-union-accounting.input-plan.v1",
                    "preservation_base": W.BASE,
                    "source_cut": {"commit": W.SOURCE_CUT, "tree": W.SOURCE_TREE,
                                   "map": {"path": W.MAP, **W.MAP_PIN}},
                    "parts": [{"git_blob": "p"}],
                    "counts": {"change_records": sum(counts)}}
            inputs = SimpleNamespace(packet=lambda pin: packets[pin["git_blob"]])
            return plan, inputs
        for counts in ([4097], [4096, 4096], [256] * 32,
                       [8193], [4096, 4097], [16384], [8192, 8192], [512] * 32,
                       [16385], [8192, 8193], [512] * 31 + [513],
                       [32768], [16384, 16384], [1024] * 32,
                       [1] * 33, [1] * 64, [512] * 64):
            plan, inputs = parts_for(counts)
            with self.subTest(admitted_counts=counts):
                result = W.source_parts(plan, inputs)
                self.assertEqual(sum(len(c["entries"]) for c in result), sum(counts))
        for counts in ([32769], [16384, 16385], [1024] * 31 + [1025],
                       [1] * 65, [512] * 63 + [513]):
            plan, inputs = parts_for(counts)
            with self.subTest(rejected_counts=counts):
                with self.assertRaisesRegex(ValueError, "Finite source component bound"):
                    W.source_parts(plan, inputs)
        plan, inputs = parts_for([1])
        plan["counts"]["change_records"] = 2
        with self.assertRaisesRegex(ValueError, "Component count differs"):
            W.source_parts(plan, inputs)
        generator_rename_cases(self)

    def test_source_chain_rejects_file_directory_collision(self):
        with self.assertRaisesRegex(ValueError, "prefix collision"):
            W.compose_inventory({"a": {"git_blob": "1" * 40, "mode": "100644"}}, [
                {"name": "one", "source": {}, "entries": [
                    {"path": "a/b", "before": None,
                     "after": {"git_blob": "2" * 40, "mode": "100644"}}]}])

    def test_strict_json_rejects_duplicate_and_nonfinite(self):
        for raw in (b'{"a":1,"a":2}', b'{"a":NaN}'):
            with self.assertRaises(ValueError):
                W.parse(raw)

    def test_full_identity_checks_present_metadata(self):
        actual = {"git_blob": "a" * 40, "mode": "100644", "bytes": 10, "sha256": "b" * 64}
        W.tuple_matches(actual, {**actual, "sha256": None})
        with self.assertRaisesRegex(ValueError, "full identity"):
            W.tuple_matches(actual, {**actual, "bytes": 11})

        # Call the real tracked-tree parser with explicit synthetic Git output.
        # The Git subprocess is mocked; no repository or native command is run.
        self.assertEqual(W.MAX_TRACKED, 65536)
        commit, oid = "a" * 40, "b" * 40
        def tracked_bytes(count):
            return b"".join((
                ("100755" if i == count - 1 else "100644") + " blob " + oid
                + "\ttracked/file-" + str(i) + ".txt\0").encode()
                for i in range(count))
        for count in (30000, 30001, 32768, 32769, 65536):
            with self.subTest(admitted_tracked_paths=count):
                with mock.patch.object(W, "git", return_value=tracked_bytes(count)) as call:
                    observed = W.tree(commit)
                call.assert_called_once_with("ls-tree", "-r", "-z", commit)
                self.assertEqual(len(observed), count)
                self.assertEqual(observed["tracked/file-0.txt"],
                                 {"git_blob": oid, "mode": "100644"})
                self.assertEqual(observed["tracked/file-" + str(count - 1) + ".txt"],
                                 {"git_blob": oid, "mode": "100755"})
        with mock.patch.object(W, "git", return_value=tracked_bytes(65537)):
            with self.assertRaisesRegex(ValueError, "Tracked file bound"):
                W.tree(commit)
        ordinary = ("100644 blob " + oid + "\ttracked/one.txt\0").encode()
        for raw in (("120000 blob " + oid + "\ttracked/link\0").encode(),
                    ("160000 commit " + oid + "\ttracked/submodule\0").encode(),
                    ordinary + ordinary):
            with self.subTest(rejected_tracked_entry=raw):
                with mock.patch.object(W, "git", return_value=raw):
                    with self.assertRaisesRegex(ValueError, "Unsupported or duplicate tracked entry"):
                        W.tree(commit)

        self.assertEqual(W.MAX_INPUT, 32 * 1024 ** 2)
        self.assertEqual(W.MAX_INPUT_TOTAL, 320 * 1024 ** 2)
        self.assertEqual(T.MAX_FILES, 32768)
        self.assertEqual(T.MAX_EXPANDED, 1024 ** 3)
        self.assertEqual(T.MAX_ARCHIVE, 256 * 1024 ** 2)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            file = root / "carrier.json"
            raw = b" " * (W.MAX_INPUT - 3) + b"{}\n"
            file.write_bytes(raw)
            with mock.patch.object(W, "INPUT_STAMPS", {}):
                self.assertEqual(W.bound(file, W.identity(raw)), raw)
                wrong = {**W.identity(raw), "sha256": "f" * 64}
                with self.assertRaisesRegex(ValueError, "Complete source identity"):
                    W.bound(file, wrong)
            with file.open("r+b") as stream:
                stream.truncate(W.MAX_INPUT + 1)
            with self.assertRaisesRegex(ValueError, "oversized"):
                W.stable_read(file)
            def table(sizes):
                return {format(i, "040x"): {
                    "file": "objects/" + format(i, "040x") + ".json",
                    "identity": {"bytes": size, "sha256": "0" * 64,
                                 "git_blob": format(i, "040x")}}
                        for i, size in enumerate(sizes)}
            self.assertEqual(len(W.Inputs(root, table([W.MAX_INPUT] * 10)).descriptors), 10)
            for count in (128, 129, 256):
                with self.subTest(admitted_input_aliases=count):
                    self.assertEqual(len(W.Inputs(root, table([1] * count)).descriptors), count)
            with self.assertRaisesRegex(ValueError, "Finite input table required"):
                W.Inputs(root, table([1] * 257))
            with self.assertRaisesRegex(ValueError, "Finite input table required"):
                W.Inputs(root, [])
            for sizes in ([W.MAX_INPUT + 1], [-1], [True],
                          [W.MAX_INPUT] * 10 + [1]):
                with self.subTest(rejected_sizes=sizes):
                    with self.assertRaisesRegex(ValueError, "aggregate input byte bounds"):
                        W.Inputs(root, table(sizes))
            regular = root / "ordinary"
            regular.write_bytes(b"")
            regular_stat, root_stat = regular.lstat(), root.lstat()
            def fake_stat(path):
                return root_stat if path == root else regular_stat
            # The iterator and lstat are explicit synthetic fixtures; inventory()
            # itself applies its real count/ownership/type/size checks.
            def entries(count):
                context = mock.MagicMock()
                context.__enter__.return_value = (
                    SimpleNamespace(name="file-" + str(i)) for i in range(count))
                return context
            for count in (8193, T.MAX_FILES):
                with self.subTest(admitted_entries=count):
                    with mock.patch.object(T, "real", return_value=root), \
                         mock.patch.object(Path, "lstat", fake_stat), \
                         mock.patch.object(T.os, "scandir", return_value=entries(count)):
                        rows, observed, total = T.inventory(root, "fixture")
                    self.assertEqual((len(rows), observed, total), (count, count, 0))
            with mock.patch.object(T, "real", return_value=root), \
                 mock.patch.object(Path, "lstat", fake_stat), \
                 mock.patch.object(T.os, "scandir", return_value=entries(T.MAX_FILES + 1)):
                with self.assertRaisesRegex(ValueError, "Finite filesystem entry bound"):
                    T.inventory(root, "fixture")

    def test_map_additions_and_edits_append_with_complete_inverse(self):
        value = {"schema_version": 1, "base_commit": W.BASE,
                 "opaque_top_level": {"keep": [1, "original"]},
                 "moves": [{"old_path": "a", "new_path": "b",
                            "old_blob": "1" * 40, "new_blob": "1" * 40,
                            "old_mode": "100644", "new_mode": "100644",
                            "reason": "Original move", "unknown": {"preserved": True}}],
                 "edits": [{"path": "existing", "old_blob": "2" * 40,
                            "new_blob": "3" * 40, "reason": "Existing edit"}],
                 "new_files": [{"path": "existing-new", "blob": "4" * 40,
                                "mode": "100644", "reason": "Existing new file"}]}
        raw = L.enc(value)
        new_edit = {"path": "added-edit", "old_blob": "5" * 40,
                    "new_blob": "6" * 40, "reason": "A separate exact edit"}
        new_file = {"path": "added-file", "blob": "7" * 40, "mode": "100644",
                    "reason": "A new reviewed payload", "post_baseline_origin": {
                        "source_commit": "8" * 40, "source_path": "original",
                        "source_blob": "7" * 40, "source_mode": "100644"}}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            operations = []
            for collection, row in (("edits", new_edit), ("new_files", new_file)):
                name = collection + ".json"
                body = L.enc(row)
                (root / name).write_bytes(body)
                operations.append({"operation": "append", "collection": collection,
                                   "selector": {"path": row["path"]},
                                   "after": {"file": name, "identity": L.ident(body)}})
            result, evidence = B.update(raw, {"base_commit": W.BASE,
                                              "operations": operations}, root, L)
            expected = copy.deepcopy(value)
            expected["edits"].append(new_edit)
            expected["new_files"].append(new_file)
            self.assertEqual(json.loads(result), expected)
            self.assertTrue(evidence["full_inverse_exact"])
            self.assertEqual(evidence["applied_operations"], 2)
            self.assertEqual(evidence["already_identical_operations"], 0)
            restored, cursor = [], 0
            for span in evidence["inverse"]:
                before, after = span["before"].encode(), span["after"].encode()
                self.assertEqual(result[span["offset"]:span["offset"] + len(before)], before)
                restored.extend((result[cursor:span["offset"]], after))
                cursor = span["offset"] + len(before)
            self.assertEqual(b"".join(restored + [result[cursor:]]), raw)

        retained_derivation_cases(self)
        archival_rename_cases(self)

    def test_existing_metadata_is_not_replaced_by_append(self):
        value = {"schema_version": 1, "base_commit": W.BASE,
                 "moves": [], "edits": [{"path": "old", "reason": "Keep"}],
                 "new_files": [{"path": "target", "blob": "1" * 40,
                                "mode": "100644", "reason": "Original"}]}
        proposed = {"path": "target", "blob": "2" * 40,
                    "mode": "100644", "reason": "Unapproved replacement"}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            body = L.enc(proposed)
            (root / "after.json").write_bytes(body)
            with self.assertRaisesRegex(ValueError, "Changed selected record"):
                B.update(L.enc(value), {"base_commit": W.BASE, "operations": [
                    {"operation": "append", "collection": "new_files",
                     "selector": {"path": "target"},
                     "after": {"file": "after.json", "identity": L.ident(body)}}]}, root, L)


    def test_signal_during_child_construction_is_forwarded_and_retained(self):
        class Child:
            pid = 424242
            returncode = None
            def poll(self):
                return self.returncode
            def wait(self, timeout):
                self.returncode = -signal.SIGTERM
                return self.returncode

        child = Child()
        def construct(*args, **kwargs):
            W.request_stop(signal.SIGTERM, None)
            return child

        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.multiple(W, OUT=Path(directory), STOP_SIGNAL=None,
                                     RETAINING=False, IN_GATE_FINALIZATION=False,
                                     RUNTIME=None, COMMANDS=[]):
                with mock.patch.object(W.subprocess, "Popen", side_effect=construct), \
                     mock.patch.object(W.os, "killpg") as kill:
                    with self.assertRaisesRegex(ValueError, "failed or stopped"):
                        W.run_gate("signal-fixture", ["never-executed"], 30)
                    record = W.COMMANDS[-1]
                    self.assertEqual(kill.call_args_list,
                                     [mock.call(child.pid, signal.SIGTERM)])
                    self.assertTrue(record["owned_gate_cleanup_complete"])
                    self.assertTrue(record["direct_child_reaped"])
                    self.assertEqual(record["returncode"], -signal.SIGTERM)
                    self.assertEqual(record["stop_signal_observed"], signal.SIGTERM)
                    self.assertFalse(record["timed_out"])
                    self.assertTrue((Path(directory) /
                                     "commands/signal-fixture.json").is_file())

    def test_failed_kill_reap_has_one_budget_and_never_claims_cleanup(self):
        waits = []
        class Child:
            pid = 424243
            returncode = None
            def poll(self):
                return self.returncode
            def wait(self, timeout):
                waits.append(timeout)
                raise subprocess.TimeoutExpired(["never-executed"], timeout)

        child = Child()
        def construct(*args, **kwargs):
            W.request_stop(signal.SIGTERM, None)
            return child

        with tempfile.TemporaryDirectory() as directory:
            with mock.patch.multiple(W, OUT=Path(directory), STOP_SIGNAL=None,
                                     RETAINING=False, IN_GATE_FINALIZATION=False,
                                     RUNTIME=None, COMMANDS=[]):
                with mock.patch.object(W, "clock", return_value=None), \
                     mock.patch.object(W.time, "monotonic", side_effect=[0, 0, 61, 61]), \
                     mock.patch.object(W.subprocess, "Popen", side_effect=construct), \
                     mock.patch.object(W.os, "killpg") as kill:
                    with self.assertRaises(subprocess.TimeoutExpired):
                        W.run_gate("unreaped-fixture", ["never-executed"], 30)
                    record = W.COMMANDS[-1]
                    self.assertEqual(waits, [0.5, 10])
                    self.assertEqual(kill.call_args_list, [
                        mock.call(child.pid, signal.SIGTERM),
                        mock.call(child.pid, signal.SIGKILL)])
                    self.assertTrue(record["kill_reap_attempted"])
                    self.assertFalse(record["direct_child_reaped"])
                    self.assertFalse(record["owned_gate_cleanup_complete"])
                    self.assertIsNone(record["returncode"])


    def test_actual_array_owner_framing_preserves_complete_raw_identity(self):
        raw = ACTUAL_TOOLING_AFTER_ROW.encode()
        self.assertEqual(W.identity(raw), ACTUAL_TOOLING_AFTER_ROW_PIN)
        self.assertTrue(raw.endswith(b",\n"))
        with self.assertRaises(json.JSONDecodeError):
            W.parse(raw)
        value = W.parse_map_row(raw)
        self.assertEqual(value["path"], "tools/test_checkpoint_migration.py")
        self.assertEqual(value, W.parse(raw[:-2]))
        self.assertEqual(W.identity(raw), ACTUAL_TOOLING_AFTER_ROW_PIN)

    def test_owner_framing_accepts_one_object_and_preserves_unknown_fields(self):
        value = {"path": "example.txt", "opaque": {"kept": [1, "source", True]}}
        standalone = W.encoded(value)
        framed = standalone[:-1] + b",\n"
        self.assertEqual(W.parse_map_row(standalone), value)
        self.assertEqual(W.parse_map_row(framed), value)
        self.assertEqual(W.parse_map_row(b'{"path":"example.txt"}'), {"path": "example.txt"})

    def test_owner_framing_rejects_extra_material_duplicates_nonfinite_and_nonobjects(self):
        bad = (b'{"a":1},,\n', b'{"a":1},\n\n', b'{"a":1}, \n',
               b'{"a":1},', b'{"a":1} {"b":2}', b'{"a":1},{"b":2},\n',
               b'{"a":1,"a":2},\n', b'{"a":NaN},\n',
               b'{"a":Infinity},\n', b'{"a":-Infinity},\n',
               b'[],\n', b'null,\n', b'true,\n', b'"owner",\n')
        for raw in bad:
            with self.subTest(raw=raw):
                with self.assertRaises(ValueError):
                    W.parse_map_row(raw)
        with self.assertRaisesRegex(ValueError, "Raw map owner bytes"):
            W.parse_map_row('{"a":1},\n')

    def test_owner_body_binding_authenticates_separator_bytes_before_parse(self):
        raw = b'{"path":"example.txt","unknown":{"keep":true}},\n'
        inputs = W.Inputs.__new__(W.Inputs)
        inputs.packet = mock.Mock(return_value={"body": raw.decode()})
        entry = {"carrier": {}, "selector": "/body", "identity": W.identity(raw)}
        self.assertEqual(inputs.body(entry), raw)
        self.assertEqual(W.parse_map_row(inputs.body(entry))["unknown"], {"keep": True})
        wrong = copy.deepcopy(entry)
        wrong["identity"] = W.identity(raw[:-2])
        with self.assertRaisesRegex(ValueError, "Embedded body identity"):
            inputs.body(wrong)

    def test_exact_source_origin_uses_identity_inverse_without_empty_restore_call(self):
        body = b"unchanged original\n"
        entry = origin_entry(body)
        migration = strict_migration()
        tools = mock.Mock()
        tools.exact_text_hunks.side_effect = AssertionError("No diff for identical source")
        with mock.patch.object(W, "blob", side_effect=AssertionError("No Git for identical source")):
            origin, evidence = W.source_origin(entry, body, L, tools, migration)
        migration.restore_edits.assert_not_called()
        tools.exact_text_hunks.assert_not_called()
        self.assertEqual(origin["source_blob"], W.identity(body)["git_blob"])
        self.assertEqual(origin["source_path"], entry["origin"]["path"])
        self.assertEqual(origin["source_tree"], entry["origin"]["tree"])
        self.assertEqual(evidence["original"], W.identity(body))
        self.assertEqual(evidence["current"], W.identity(body))
        self.assertEqual(evidence["content_edits"], [])
        self.assertTrue(evidence["full_inverse_exact"])

    def test_exact_source_identity_still_checks_declared_bytes_and_sha(self):
        body = b"unchanged original\n"
        for field, wrong in (("bytes", len(body) + 1), ("sha256", "f" * 64)):
            entry = origin_entry(body)
            entry["origin"]["identity"][field] = wrong
            with self.subTest(field=field):
                with mock.patch.object(W, "blob", side_effect=AssertionError("No Git")):
                    with self.assertRaisesRegex(ValueError, "full identity"):
                        W.source_origin(entry, body, L, mock.Mock(), strict_migration())

    def test_changed_source_rejects_empty_declared_hunks(self):
        entry = origin_entry(b"before\n")
        entry["source_to_current"] = []
        with mock.patch.object(W, "blob", side_effect=AssertionError("No Git")):
            with self.assertRaisesRegex(ValueError, "nonempty list"):
                W.source_origin(entry, b"after\n", L, mock.Mock(), strict_migration())

    def test_changed_source_declared_hunks_use_authentic_strict_inverse(self):
        original, current = b"before\n", b"after\n"
        hunks = [{"offset": 0, "old": "before", "new": "after"}]
        entry = origin_entry(original)
        entry["source_to_current"] = hunks
        migration = strict_migration()
        with mock.patch.object(W, "blob", side_effect=AssertionError("No Git")):
            origin, evidence = W.source_origin(entry, current, L, mock.Mock(), migration)
        self.assertEqual(migration.restore_edits.call_args_list,
                         [mock.call(current, hunks), mock.call(current, hunks)])
        self.assertEqual(origin["source_sha256"], W.identity(original)["sha256"])
        self.assertEqual(evidence["original"], W.identity(original))
        self.assertEqual(evidence["content_edits"], hunks)
        self.assertTrue(evidence["full_inverse_exact"])

    def test_changed_source_stale_replacement_is_rejected(self):
        entry = origin_entry(b"before\n")
        entry["source_to_current"] = [{"offset": 0, "old": "before", "new": "stale"}]
        with mock.patch.object(W, "blob", side_effect=AssertionError("No Git")):
            with self.assertRaisesRegex(ValueError, "Current bytes"):
                W.source_origin(entry, b"after\n", L, mock.Mock(), strict_migration())

    def test_changed_source_measured_hunks_still_require_full_inverse(self):
        original, current = b"before\n", b"after\n"
        hunks = [{"offset": 0, "old": "before", "new": "after"}]
        entry = origin_entry(original)
        migration = strict_migration()
        tools = mock.Mock()
        tools.exact_text_hunks.return_value = hunks
        with mock.patch.object(W, "blob", return_value=original) as read_blob:
            origin, evidence = W.source_origin(entry, current, L, tools, migration)
        read_blob.assert_called_once_with(W.identity(original)["git_blob"])
        tools.exact_text_hunks.assert_called_once_with(original, current)
        migration.restore_edits.assert_called_once_with(current, hunks)
        self.assertEqual(origin["source_bytes"], len(original))
        self.assertTrue(evidence["full_inverse_exact"])




if __name__ == "__main__":
    unittest.main()
