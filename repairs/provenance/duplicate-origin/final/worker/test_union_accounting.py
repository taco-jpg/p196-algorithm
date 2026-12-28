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
