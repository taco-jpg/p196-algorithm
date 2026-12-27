#!/usr/bin/env python3
"""Validate retained full-source or exact composed proof coverage without running Lean.

This is a read-only evidence/identity check. It does not invoke Lean, rebuild an
olean, replay a kernel proof, or create a verification receipt. The accepted full
baseline remains authoritative only for its unchanged original sources. Every
new source and every changed/new registry contract needs the exact later report.
Ordered extensions retain their own execution scopes. Intermediate contracts
must match current scoped contracts except exact pinned scope-prose corrections
whose corrected contracts were already audited. Original report bytes remain intact.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tarfile
from registry_fragments import RegistryError, decode_registry, fragment_paths, parse_fragment


DEFAULT_BASELINE = "docs/audit/history/active_ci_7550153.tar.gz"
DEFAULT_EXTENSIONS = ('docs/audit/history/extension_56820e9_report.json',
 'reports/research/PeriodicCapReturn/verification.json',
 'reports/research/W20ScalarT240OuterThird49/integration-verification.json',
 'reports/research/Actual196PositiveSampleProvenance/verification.json',
 'reports/research/Actual196TwentyOneQueryAssignments/verification.json',
 'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
 'reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json',
 'reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json',
 'reports/research/Actual196NativeSuffixCore/verification.json',
 'docs/audit/history/structural_cap_696a4dd_report.json',
 'reports/research/NativeVendorClosureCompleteness/verification.json',
 'reports/research/NativeCNFClauseCompleteness/verification.json',
 'reports/research/PeriodicLeftFiveExclusion/verification.json')

# These complete GitHub comparisons were independently read before recording
# the equivalences. They change only documentation/catalog/receipt paths. Pin the
# mathematical and verifier fingerprints too; commit proximity is not evidence.
CONTEXT_BINDINGS = {('906458d586bf16d6b0717afaa9f8c3516a873377', '176aec86de8fc458671e44bfc73cbb11d6b70888'): {'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/906458d586bf16d6b0717afaa9f8c3516a873377...176aec86de8fc458671e44bfc73cbb11d6b70888',
                                                                                            'status': 'ahead',
                                                                                            'ahead_by': 1,
                                                                                            'behind_by': 0,
                                                                                            'total_commits': 1,
                                                                                            'merge_base': '906458d586bf16d6b0717afaa9f8c3516a873377',
                                                                                            'complete_changed_paths': ['docs/FILE_INDEX.md',
                                                                                                                       'docs/FORMALIZATION_BACKLOG.md',
                                                                                                                       'docs/RESEARCH_INDEX.md',
                                                                                                                       'docs/catalog/files.csv',
                                                                                                                       'docs/catalog/projects.json',
                                                                                                                       'docs/catalog/sources.json',
                                                                                                                       'docs/catalog/summary.json',
                                                                                                                       'reports/P8ReturnReachability.md',
                                                                                                                       'reports/P8SharpShield240.md',
                                                                                                                       'reports/research/P8ReturnReachability/verification.json'],
                                                                                            'source_tree_sha256': 'cf3446aaeae129bf07b4c50413539485d1ddeb546df76b2d554e52d1417c41b6',
                                                                                            'registry_sha256': 'fed9b22c4057edf6b02c337e93bf0a32a1c955991dccebed18deca2e9489a5ce',
                                                                                            'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                                                                                            'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}},
 ('6fc94219c960aa020db5b655f49dc0790e2b6b50', '3fb3653c53ff1d628d3a7a3dfb9a0cc1c810a218'): {'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/6fc94219c960aa020db5b655f49dc0790e2b6b50...3fb3653c53ff1d628d3a7a3dfb9a0cc1c810a218',
                                                                                            'status': 'ahead',
                                                                                            'ahead_by': 1,
                                                                                            'behind_by': 0,
                                                                                            'total_commits': 1,
                                                                                            'merge_base': '6fc94219c960aa020db5b655f49dc0790e2b6b50',
                                                                                            'complete_changed_paths': ['docs/FILE_INDEX.md',
                                                                                                                       'docs/FORMALIZATION_BACKLOG.md',
                                                                                                                       'docs/RESEARCH_INDEX.md',
                                                                                                                       'docs/catalog/duplicates.json',
                                                                                                                       'docs/catalog/files.csv',
                                                                                                                       'docs/catalog/projects.json',
                                                                                                                       'docs/catalog/sources.json',
                                                                                                                       'docs/catalog/summary.json',
                                                                                                                       'reports/W20ScalarT240.md',
                                                                                                                       'reports/research/W20ScalarT240/source_manifest.json',
                                                                                                                       'reports/research/W20ScalarT240/verification.json'],
                                                                                            'source_tree_sha256': '37f075b3f481dab3947366adcbd36f522336496ceb0b364e97f9c2c988fecd68',
                                                                                            'registry_sha256': 'd89800fa486e40ef04d13037ec2457249a95359b068b8a0520c53faa6283f679',
                                                                                            'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                                                                                            'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}},
 ('cbd16ead7f1aaa024d5c66e379b2c1b4933a7006', 'e90b4aa665b53ed9d215c5327150278fee803a95'): {'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/cbd16ead7f1aaa024d5c66e379b2c1b4933a7006...e90b4aa665b53ed9d215c5327150278fee803a95',
                                                                                            'status': 'ahead',
                                                                                            'ahead_by': 1,
                                                                                            'behind_by': 0,
                                                                                            'total_commits': 1,
                                                                                            'merge_base': 'cbd16ead7f1aaa024d5c66e379b2c1b4933a7006',
                                                                                            'complete_changed_paths': ['docs/FILE_INDEX.md',
                                                                                                                       'docs/FORMALIZATION_BACKLOG.md',
                                                                                                                       'docs/RESEARCH_INDEX.md',
                                                                                                                       'docs/catalog/duplicates.json',
                                                                                                                       'docs/catalog/files.csv',
                                                                                                                       'docs/catalog/projects.json',
                                                                                                                       'docs/catalog/sources.json',
                                                                                                                       'docs/catalog/summary.json',
                                                                                                                       'reports/W20OuterTriple.md',
                                                                                                                       'reports/research/W20OuterTriple/source_manifest.json',
                                                                                                                       'reports/research/W20OuterTriple/verification.json'],
                                                                                            'source_tree_sha256': 'de957aca0142111a39294152561948b74872ce6743027f255835ecde0d12bf7e',
                                                                                            'registry_sha256': '0bc7713db514d1b4a7c804fedc1020faa3674feb3309d5a25fd806803292ec75',
                                                                                            'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                                                                                            'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}}

# Exact reviewed metadata contexts; original report bytes remain authoritative.
PINNED_REGISTRY_SCOPE_EDITS = json.loads("{\"PeriodicCapGluing\":{\"current_blob\":\"c2dbde992f90257d5d8eb4112e3ae3313dbee084\",\"current_scope\":\"Exact previously published prerequisite sources reused for the spatial-three research branch. No new proof or source novelty claimed here. Exact nonconstant finite-cap factorization for complete original frames, with actual directional normalization exits, distinct boundary digits, preserved physical guards and an aligned-cut converse. The existing spatial-four bulk supplies the concrete collars and shared output; this yields original First228 iff independent cap cycles under left-cut alignment. One-cell spatial extensions align independently found caps to any cut with at most three added coefficients per side, retaining phase227-to0 and all independently indexed laps. The original ordinary all-time assembly is reused conditionally. At unshifted advancing phases the actual first right-cap coefficient and inward tail carry are pinned by the bulk. No returning cap, accepted First228 instance, decimal Lychrel witness, general exclusion,196 reachability or P196 verdict is asserted. Existing uniform gluing, periodic bulk and normalization results retain their original attribution. New generic physical modulo-nine mass balance retains both actual terminal carries and original pads. Canonical-path verification status is recorded separately in source-bound receipts. Reuses the generic actual right-cap peeling converse.\",\"original_blob\":\"3c07111f4ead9d427730d39230cbc4201634cff7\",\"original_scope\":\"Exact previously published prerequisite sources reused for the spatial-three research branch. No new proof or source novelty claimed here. Exact nonconstant finite-cap factorization for complete original frames, with actual directional normalization exits, distinct boundary digits, preserved physical guards and an aligned-cut converse. The existing spatial-four bulk supplies the concrete collars and shared output; this yields original First228 iff independent cap cycles under left-cut alignment. One-cell spatial extensions align independently found caps to any cut with at most three added coefficients per side, retaining phase227-to0 and all independently indexed laps. The original ordinary all-time assembly is reused conditionally. At unshifted advancing phases the actual first right-cap coefficient and inward tail carry are pinned by the bulk. No returning cap, accepted First228 instance, decimal Lychrel witness, general exclusion,196 reachability or P196 verdict is asserted. Existing uniform gluing, periodic bulk and normalization results retain their original attribution. New generic physical modulo-nine mass balance retains both actual terminal carries and original pads. Canonical path verification is pending at this checkpoint. Reuses the generic actual right-cap peeling converse.\",\"path\":\"lean/registry.d/PeriodicCapGluing.json\"},\"W20ScalarPairing\":{\"current_blob\":\"5d60774a36d26722d20946eacbf24e900e12d250\",\"current_scope\":\"Direct list identities reuse pairs_frame for clock-zero stock and clock-one one/two-cell stock. Independent normalized side blocks and the original physical window are retained. These six identities support the completed conditional W20Assembly bridge: an accepted capsB cycle gives a240-step raw return and ordinary all-time safety at every reserve q>=1. This package itself supplies list identities, not an accepted cap or concrete return witness.\",\"original_blob\":\"582fa7ad665a91524a6fa45de98ba8b3f786c860\",\"original_scope\":\"Direct list identities reuse pairs_frame for clock-zero stock and clock-one one/two-cell stock. Independent normalized side blocks and the original physical window are retained. This is a dependency of the unfinished global assembly, not a cap or return witness.\",\"path\":\"lean/registry.d/W20ScalarPairing.json\"}}")
PINNED_METADATA_REPORTS = json.loads("{\"41df88515639f3ce8e5b6cc07602ce235885f15f\":{\"current_scoped_inputs_fingerprint_sha256\":\"f6cf53db8a1afb9407fe03006ec8265d823ae568615a510ecdba5bb73fb766d4\",\"current_scoped_registry_sha256\":\"b7ae1dbcd6680634209c2f4247d9c95140325cd061a00f1e9db629b097b9e460\",\"lean_tree\":\"608d4064ecbc7a9e37777e26b19ed4b0807a4239\",\"patches\":[\"W20ScalarPairing\",\"PeriodicCapGluing\"],\"report_base\":\"ea9e7f0847c2bcb7d2a96fc129c85890b084a721\",\"report_sha256\":\"a2e8127d5dffaea673c4364df9fcb02a6a641f3a871da479d099c41740cc4bed\",\"reported_inputs_fingerprint_sha256\":\"3d8580589e00cdf1d029993819ad5ed5d4b1b14b98a9a4429b7777fa395c5729\",\"reported_registry_sha256\":\"ad69281f4d03dbdb9740181cf20adadd2be6fdc180207e40f511349222f28409\",\"reported_source_tree_sha256\":\"12b107c23badd444c7c2fa2c0d751f148f950d7ac499d8c540c884918dccc51e\"},\"ce08abdc8fb38df160bf546bd282d8dcaf24864a\":{\"current_scoped_inputs_fingerprint_sha256\":\"745ed436bd092268687dccd2db04c55958d8553fb20064a94343b934dcf8c3f5\",\"current_scoped_registry_sha256\":\"79ef12b28111b4c113e6733cfc31bd682af184b906e4ce9c8bacff030c95d80d\",\"lean_tree\":\"7ccbb3308a292dc5ce1f184eb751a9d90f822742\",\"patches\":[\"W20ScalarPairing\",\"PeriodicCapGluing\"],\"report_base\":\"56820e91df06aeb21b2b03c57011c094828f2862\",\"report_sha256\":\"d6f3d5d4601de6e5d73430963e183190ad87936f1d00830ce44526242e45168c\",\"reported_inputs_fingerprint_sha256\":\"8dbabc875e07f4768bba894e8104d96c97338fb9153777df708adc622a7c1145\",\"reported_registry_sha256\":\"605f5f56f84aeb3105242cda3dd396d8b14be3f585efec5612d31debe4b4f229\",\"reported_source_tree_sha256\":\"93a04f219cf6b272b29186a4668f5fefbc133b58eb87decfd9734112c205c91e\"},\"92b132fd24e822fe66b126212211f4af77851e6e\":{\"report_sha256\":\"1a1ef2b4a2b1cc0ab28317a82296b78ec0b7a2b63428ea59b381b3d519103799\",\"report_base\":\"4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13\",\"reported_registry_sha256\":\"9e9b840ee243ce958b0104a33d83060287cc7435e11c8afcd842b8e809cedb0d\",\"reported_source_tree_sha256\":\"a474614eea5443b2533f84b63ec9a4cafb22c8e28cde739624061d6008e80f69\",\"current_scoped_registry_sha256\":\"0ca60d971b4c1af2c91864ca76609fc396b24d6b0932fc8d3312486b3bee28fd\",\"reported_inputs_fingerprint_sha256\":\"38bc196f6a17d3a8db9de746dbde7158223c58a3e36172112d426127a1eff2bd\",\"current_scoped_inputs_fingerprint_sha256\":\"19ea2a7da7bf400b579d46b06dd849bf25a3af4c1324c014571b372c78117f58\",\"lean_tree\":\"6444d8c2c755439fc0d7df8d9fd57495de0f60bb\",\"patches\":[\"PeriodicCapGluing\",\"W20ScalarPairing\"]}}")
PINNED_METADATA_BASE_CONTEXTS = {("7f20009aa6a8733109ac593740d57d9a2a535654", "56820e91df06aeb21b2b03c57011c094828f2862"): json.loads("{\"base_commit\":\"56820e91df06aeb21b2b03c57011c094828f2862\",\"base_input_count\":6874,\"base_inputs_fingerprint_sha256\":\"a16091090d110ae83b974f0381d2a616dd5bee1e450396954cc0ac831fe017ff\",\"base_lean_tree\":\"0a647d0ecee112b1c00730f5ab2508cefecc6ad6\",\"changed_inputs\":{\"lean/registry.d/PeriodicCapGluing.json\":{\"base_blob\":\"3c07111f4ead9d427730d39230cbc4201634cff7\",\"source_blob\":\"c2dbde992f90257d5d8eb4112e3ae3313dbee084\"},\"lean/registry.d/W20ScalarPairing.json\":{\"base_blob\":\"582fa7ad665a91524a6fa45de98ba8b3f786c860\",\"source_blob\":\"5d60774a36d26722d20946eacbf24e900e12d250\"}},\"kind\":\"pinned-complete-input-map-prose-only\",\"note\":\"Direct complete input-map comparison, not merge-base diff: branches diverge; only these two exact scope strings differ.\",\"registry_sha256\":\"f7375689ffc5aa24e052fac8613b1aa41619d266fe5bd5fcb5488daedebd515c\",\"source_commit\":\"7f20009aa6a8733109ac593740d57d9a2a535654\",\"source_input_count\":6874,\"source_inputs_fingerprint_sha256\":\"aa19021688aad86a2ffb9b38bacb3fea9bb0755c16976e9862e5867bed6e76b8\",\"source_tree_sha256\":\"d1e0df7bfa4899dacbb998ee3776d8448b3b2ed49093eca865e99289a0a89d3c\",\"verification_script_sha256\":\"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9\",\"verification_support_sha256\":{\"lean_source.py\":\"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764\"}}")}
CONTEXT_BINDINGS[("ce08abdc8fb38df160bf546bd282d8dcaf24864a", "ea9e7f0847c2bcb7d2a96fc129c85890b084a721")] = json.loads("{\"ahead_by\":1,\"behind_by\":0,\"comparison_url\":\"https://github.com/taco-jpg/p196-algorithm/compare/ce08abdc8fb38df160bf546bd282d8dcaf24864a...ea9e7f0847c2bcb7d2a96fc129c85890b084a721\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/FORMALIZATION_BACKLOG.md\",\"docs/RESEARCH_INDEX.md\",\"docs/catalog/duplicates.json\",\"docs/catalog/files.csv\",\"docs/catalog/projects.json\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/W20ScalarT240FourthDomains.md\",\"reports/research/W20ScalarT240FourthDomains/fourth-export.txt\",\"reports/research/W20ScalarT240FourthDomains/verification.json\"],\"merge_base\":\"ce08abdc8fb38df160bf546bd282d8dcaf24864a\",\"registry_sha256\":\"605f5f56f84aeb3105242cda3dd396d8b14be3f585efec5612d31debe4b4f229\",\"source_tree_sha256\":\"93a04f219cf6b272b29186a4668f5fefbc133b58eb87decfd9734112c205c91e\",\"status\":\"ahead\",\"total_commits\":1,\"verification_script_sha256\":\"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9\",\"verification_support_sha256\":{\"lean_source.py\":\"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764\"}}")
CONTEXT_BINDINGS[("41df88515639f3ce8e5b6cc07602ce235885f15f", "4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13")] = json.loads("{\"comparison_url\":\"https://github.com/taco-jpg/p196-algorithm/compare/41df88515639f3ce8e5b6cc07602ce235885f15f...4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13\",\"status\":\"ahead\",\"ahead_by\":1,\"behind_by\":0,\"total_commits\":1,\"merge_base\":\"41df88515639f3ce8e5b6cc07602ce235885f15f\",\"complete_changed_paths\":[\"docs/FILE_INDEX.md\",\"docs/catalog/files.csv\",\"docs/catalog/sources.json\",\"docs/catalog/summary.json\",\"reports/research/Actual196BooleanCertificate/README.md\",\"reports/research/Actual196BooleanCertificate/canonical_publication_summary.json\",\"reports/research/Actual196BooleanCertificate/verification.json\"],\"source_tree_sha256\":\"12b107c23badd444c7c2fa2c0d751f148f950d7ac499d8c540c884918dccc51e\",\"registry_sha256\":\"ad69281f4d03dbdb9740181cf20adadd2be6fdc180207e40f511349222f28409\",\"verification_script_sha256\":\"825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9\",\"verification_support_sha256\":{\"lean_source.py\":\"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764\"}}")

# Exact historical full55 wrapper failure and successful artifact-only repair.
PINNED_POSTPROCESSING_RECOVERIES = {("55bc77544ec2d0e22f327e8c07747779175149b5", 51544169916, "ec62f8e10642286aa63cb118c1d886b3f408488149d6b85bba559d0a5099a89a"): json.loads("{\"all_phases_passed\":true,\"artifact_id\":17750762295,\"artifact_zip_sha256\":\"8dabec560f61c51f0cf8050f30f86544106f0715956b78c01da256dd936c80e9\",\"audited_endpoint_entries\":10974,\"audited_projects\":495,\"collector_commit\":\"b9f5fcd5c048405c6911424a2156903131160504\",\"collector_job_conclusion\":\"success\",\"collector_job_id\":159309879444,\"collector_manifest_git_blob_sha1\":\"3fb031b0abf58fa167c06fbc9a6d4dc87ae33031\",\"collector_manifest_sha256\":\"f43cb6bdb6ef5d48d63f44040002774f9122448280f2217437f8aae3947e2a74\",\"collector_performed_kernel_replay\":false,\"collector_performed_lean_compilation\":false,\"collector_run_conclusion\":\"success\",\"collector_run_id\":51547115599,\"exact_completion_marker\":\"ALL CHECKS PASSED\",\"input_fingerprint_sha256\":\"49686b52b72be434318404c4f4e10f56f1f6db8a5b74cb93efe6efc5b9b0fae1\",\"job_log_sha256\":\"63d1390a5f2cc242b1f8efa71e86b5a9b5cc398db2762451a02f440b89ece1c6\",\"original_binder_failure\":\"allowed-axiom-list-order-only\",\"original_identity_sha256\":\"de9ca55e8aa7aefc231f7455c735ef9472462127773cd10cb72a27128835c544\",\"original_job_id\":159300110002,\"original_run_id\":51544169916,\"protocol\":\"allowed-axiom-list-order-v1\",\"registry_allowed_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"registry_sha256\":\"fe7bea82e31870375acf37476c655e22721b7e20afd2498c8f980710f0ab6302\",\"report_allowed_axioms\":[\"Classical.choice\",\"Quot.sound\",\"propext\"],\"report_sha256\":\"ec62f8e10642286aa63cb118c1d886b3f408488149d6b85bba559d0a5099a89a\",\"selected_build_modules\":6458,\"source_commit\":\"55bc77544ec2d0e22f327e8c07747779175149b5\",\"source_tree_sha256\":\"f92c1ca1d8a9264a6707e7f8c01c5bdc0f7dd5c8469e2677a570e1955d401497\",\"verification_log_sha256\":\"ce824deaa2f23a992bfa1c8748b5dfb03315c376782164a508e08b4d551038ba\"}")}


class EvidenceError(ValueError):
    """An identity, provenance, or coverage requirement was not met."""


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fingerprint(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def module_name(path):
    return path[len("lean/"):-len(".lean")].replace("/", ".")


def is_module_input(path):
    return path.startswith("lean/P196/") and path.endswith(".lean")


def is_registry_fragment(path):
    parts = Path(path).parts
    return (parts[:2] == ("lean", "registry.d") and len(parts) >= 3
            and ".lake" not in parts and ".." not in parts and path.endswith(".json"))


def mathematical_input_paths(root):
    """Match check_lean_evidence.py's manifest universe, pruning every .lake tree."""
    paths = []
    for directory, dirs, names in os.walk(Path(root) / "lean"):
        dirs[:] = [name for name in dirs if name != ".lake"]
        for name in names:
            if name.endswith((".lean", ".json", ".toml")) or name == "lean-toolchain":
                paths.append(Path(directory) / name)
    return sorted(paths)


def source_fingerprint(report):
    return sha256(json.dumps({
        "modules": report["source_modules_sha256"],
        "registry": report["registry_sha256"],
        "toolchain": report["toolchain"],
    }, sort_keys=True).encode())



def scoped_input_map(snap, sources, projects):
    """Recover one cohort's complete input universe from unchanged final bytes."""
    origins = {snap["origins"][name] for name in projects}
    return {path: digest for path, digest in snap["input_git_blob_sha1"].items()
            if ((is_module_input(path) and module_name(path) in sources)
                or (is_registry_fragment(path) and path in origins)
                or (not is_module_input(path) and not is_registry_fragment(path)))}


def context_binding(previous, base, snap=None, known_projects=None):
    """Bind a later changed-mode base to the preceding checked source snapshot."""
    source = previous["source_commit"]
    if base == source:
        return {"kind": "exact-previous-source", "source_commit": source, "base_commit": base}
    metadata = PINNED_METADATA_BASE_CONTEXTS.get((source, base))
    if metadata is not None:
        require(snap is not None and known_projects is not None,
                "Metadata context requires the complete current input universe")
        for field in ("source_tree_sha256", "registry_sha256", "verification_script_sha256",
                      "verification_support_sha256"):
            require(previous[field] == metadata[field], f"Pinned metadata context mismatch: {field}")
        inputs = scoped_input_map(snap, previous["source_modules_sha256"], known_projects)
        require(len(inputs) == metadata["source_input_count"]
                and fingerprint(inputs) == metadata["source_inputs_fingerprint_sha256"],
                "Pinned metadata context has a different earlier input map")
        approved = {edit["path"]: edit for edit in PINNED_REGISTRY_SCOPE_EDITS.values()}
        require(metadata["changed_inputs"] and set(metadata["changed_inputs"]) <= set(approved),
                "Metadata context changes an unapproved input")
        # Bind the raw earlier report separately from its validated current scope.
        source_pin = PINNED_METADATA_REPORTS.get(source)
        reported_inputs = None
        if source_pin is not None:
            require(previous["registry_sha256"] == source_pin["reported_registry_sha256"]
                    and previous["source_tree_sha256"] == source_pin["reported_source_tree_sha256"]
                    and fingerprint(inputs) == source_pin["current_scoped_inputs_fingerprint_sha256"],
                    "Earlier report metadata context does not match its exact pin")
            reported_inputs = dict(inputs)
            for name in source_pin["patches"]:
                require(name in PINNED_REGISTRY_SCOPE_EDITS, "Earlier report uses an unapproved scope edit")
                edit = PINNED_REGISTRY_SCOPE_EDITS[name]
                require(inputs.get(edit["path"]) == edit["current_blob"],
                        "Earlier current-scoped fragment differs from its approved bytes")
                reported_inputs[edit["path"]] = edit["original_blob"]
            require(metadata.get("source_input_scope") == "validated-current-scoped-metadata"
                    and metadata.get("reported_source_input_count") == len(reported_inputs)
                    and metadata.get("reported_source_inputs_fingerprint_sha256")
                        == fingerprint(reported_inputs) == source_pin["reported_inputs_fingerprint_sha256"],
                    "Earlier raw report input map is not independently bound")
        base_inputs = dict(inputs)
        for path, change in metadata["changed_inputs"].items():
            edit = approved[path]
            require(change == {"source_blob": edit["current_blob"], "base_blob": edit["original_blob"]}
                    and inputs.get(path) == change["source_blob"],
                    "Metadata context does not bind the exact approved scope bytes")
            base_inputs[path] = change["base_blob"]
        require(len(base_inputs) == metadata["base_input_count"]
                and fingerprint(base_inputs) == metadata["base_inputs_fingerprint_sha256"],
                "Pinned metadata base input map mismatch")
        if reported_inputs is not None:
            reported_changes = {
                path: {"source_blob": reported_inputs[path], "base_blob": base_inputs[path]}
                for path in reported_inputs if reported_inputs[path] != base_inputs[path]
            }
            require(metadata.get("reported_source_to_base_changes") == reported_changes,
                    "Raw reported-source to base comparison mismatch")
        return copy.deepcopy(metadata)
    binding = CONTEXT_BINDINGS.get((source, base))
    require(binding is not None, "Extension base lacks an exact checked-source context binding")
    require(binding["merge_base"] == source and binding["status"] == "ahead"
            and binding["behind_by"] == 0 and len(binding["complete_changed_paths"]) < 300,
            "Pinned Git context comparison is incomplete or inconsistent")
    require(all(not p.startswith(("lean/", "tools/", ".github/"))
                for p in binding["complete_changed_paths"]),
            "Pinned Git context comparison changes a mathematical or verification input")
    for field in ("source_tree_sha256", "registry_sha256", "verification_script_sha256",
                  "verification_support_sha256"):
        require(previous[field] == binding[field], f"Pinned context fingerprint mismatch: {field}")
    return {"kind": "pinned-git-comparison", "source_commit": source, "base_commit": base, **binding}



def registry_metadata_context(root, report, raw, registry, snap, known_projects):
    """Bind exact historical prose strings without replacing report hashes."""
    current_digest = sha256(json.dumps(registry, sort_keys=True).encode())
    pin = PINNED_METADATA_REPORTS.get(report["source_commit"])
    if pin is None:
        require(report["registry_sha256"] == current_digest,
                "Intermediate merged-registry fingerprint does not match current scoped contracts")
        return None
    require(sha256(raw) == pin["report_sha256"] and report["base"] == pin["report_base"],
            "Pinned metadata report bytes or base changed")
    require(report["registry_sha256"] == pin["reported_registry_sha256"]
            and report["source_tree_sha256"] == pin["reported_source_tree_sha256"],
            "Pinned metadata report fingerprints changed")
    require(current_digest == pin["current_scoped_registry_sha256"],
            "Pinned metadata context has an unapproved current contract change")
    names = pin["patches"]
    require(names and len(names) == len(set(names)) and set(names) <= set(PINNED_REGISTRY_SCOPE_EDITS),
            "Metadata context has an unapproved scope-edit set")
    require(set(names) <= set(known_projects) and not set(names) & set(report["endpoint_audits"]),
            "Corrected scope contracts must already be covered by earlier exact audits")
    original_registry = copy.deepcopy(registry)
    current_inputs = scoped_input_map(snap, report["source_modules_sha256"], registry["projects"])
    original_inputs = dict(current_inputs)
    for name in names:
        edit = PINNED_REGISTRY_SCOPE_EDITS[name]
        path = edit["path"]
        require(snap["origins"][name] == path and current_inputs.get(path) == edit["current_blob"],
                f"Approved scope fragment bytes changed: {name}")
        require(registry["projects"][name]["scope"] == edit["current_scope"],
                f"Approved current scope string changed: {name}")
        body = (Path(root) / path).read_bytes()
        current_string = json.dumps(edit["current_scope"]).encode()
        original_string = json.dumps(edit["original_scope"]).encode()
        require(body.count(current_string) == 1
                and git_blob(body.replace(current_string, original_string)) == edit["original_blob"],
                f"A field outside the approved scope string changed: {name}")
        original_registry["projects"][name]["scope"] = edit["original_scope"]
        original_inputs[path] = edit["original_blob"]
    require(sha256(json.dumps(original_registry, sort_keys=True).encode()) == report["registry_sha256"],
            "Original report registry cannot be reconstructed by the exact approved prose edits")
    require(fingerprint(current_inputs) == pin["current_scoped_inputs_fingerprint_sha256"]
            and fingerprint(original_inputs) == pin["reported_inputs_fingerprint_sha256"],
            "Pinned metadata input context changed outside the exact approved prose edits")
    return {"kind": "exact-previously-audited-scope-prose-only", "projects": list(names),
            "original_report_sha256": sha256(raw),
            "reported_registry_sha256": report["registry_sha256"],
            "current_scoped_registry_sha256": current_digest,
            "reported_source_tree_sha256": report["source_tree_sha256"],
            "reported_inputs_fingerprint_sha256": fingerprint(original_inputs),
            "current_scoped_inputs_fingerprint_sha256": fingerprint(current_inputs),
            "original_lean_git_tree": pin["lean_tree"], "raw_report_modified": False,
            "scope_edits": {name: copy.deepcopy(PINNED_REGISTRY_SCOPE_EDITS[name]) for name in names}}


def snapshot(root):
    """Read the same active mathematical input universe, including Lake variants."""
    root = Path(root)
    lean = root / "lean"
    lakefiles = [p for p in (lean / "lakefile.toml", lean / "lakefile.lean") if p.exists()]
    require(lakefiles, "No Lake project configuration exists")
    for name in ("lean-toolchain", "lake-manifest.json", "registry.json"):
        require((lean / name).is_file(), f"Missing required input: lean/{name}")
    try:
        fragments = fragment_paths(lean / "registry.d")
    except RegistryError as error:
        raise EvidenceError(str(error)) from error
    blobs, source_hashes, data = {}, {}, {}
    for path in mathematical_input_paths(root):
        require(path.is_file() and not path.is_symlink(), f"Not a regular input: {path}")
        relative = path.relative_to(root).as_posix()
        body = path.read_bytes()
        blobs[relative] = git_blob(body)
        if is_module_input(relative):
            name = module_name(relative)
            require(name not in source_hashes, f"Ambiguous module path: {name}")
            source_hashes[name] = sha256(body)
        else:
            data[relative] = body
    require(source_hashes, "No active Lean sources exist")
    try:
        registry = decode_registry(data["lean/registry.json"], "lean/registry.json")
    except RegistryError as error:
        raise EvidenceError(str(error)) from error
    require(isinstance(registry.get("projects"), dict), "Invalid legacy registry")
    require(isinstance(registry.get("allowed_axioms"), list), "Invalid axiom policy")
    origins = {name: "lean/registry.json" for name in registry["projects"]}
    for path in fragments:
        relative = path.relative_to(root).as_posix()
        try:
            name, entry = parse_fragment(data[relative], relative)
        except RegistryError as error:
            raise EvidenceError(str(error)) from error
        require(name not in registry["projects"], f"Duplicate project: {name}")
        registry["projects"][name] = entry
        origins[name] = relative
    return {
        "input_git_blob_sha1": dict(sorted(blobs.items())),
        "source_modules_sha256": dict(sorted(source_hashes.items())),
        "registry": registry,
        "origins": origins,
        "toolchain": data["lean/lean-toolchain"].decode().strip(),
    }




def validate_postprocessing_recovery(report, receipt, manifest, report_raw):
    """Accept only the exact previously reviewed artifact-only binder repair."""
    ci = receipt["ci"]
    require(ci.get("conclusion") == "failure" and ci.get("job_conclusion") == "failure"
            and ci.get("verifier_step_conclusion") == "success"
            and ci.get("binder_step_conclusion") == "failure",
            "Baseline recovery must preserve the failed wrapper and successful verifier")
    recovery = receipt.get("postprocessing_recovery")
    require(isinstance(recovery, dict), "Failed baseline has no pinned postprocessing recovery")
    key = (report["source_commit"], ci["run_id"], sha256(report_raw))
    pin = PINNED_POSTPROCESSING_RECOVERIES.get(key)
    require(pin is not None, "Failed baseline does not match an exact pinned recovery")
    require(recovery == pin, "Baseline recovery differs from the exact retained collector evidence")
    require(pin["protocol"] == "allowed-axiom-list-order-v1"
            and pin["original_binder_failure"] == "allowed-axiom-list-order-only"
            and pin["source_commit"] == report["source_commit"]
            and pin["original_run_id"] == ci["run_id"]
            and pin["original_job_id"] == ci["job_id"],
            "Baseline recovery has a different failure cause or source/report binding")
    require(pin["collector_run_conclusion"] == pin["collector_job_conclusion"] == "success"
            and pin["collector_performed_kernel_replay"] is False
            and pin["collector_performed_lean_compilation"] is False,
            "Baseline collector did not pass exact artifact-only validation")
    require(pin["all_phases_passed"] is True and pin["exact_completion_marker"] == "ALL CHECKS PASSED",
            "Baseline recovery lacks exact full completion evidence")
    require(pin["report_sha256"] == sha256(report_raw)
            and pin["source_tree_sha256"] == report["source_tree_sha256"]
            and pin["registry_sha256"] == report["registry_sha256"],
            "Baseline recovery report identity mismatch")
    require(pin["input_fingerprint_sha256"] == manifest["inputs_fingerprint_sha256"]
            == fingerprint(manifest["input_git_blob_sha1"]),
            "Baseline recovery input fingerprint mismatch")
    require(pin["selected_build_modules"] == len(report["source_modules_sha256"])
            == len(report["requested_build_modules"])
            and pin["audited_projects"] == report["registered_projects"]
            == len(report["endpoint_audits"])
            and pin["audited_endpoint_entries"] == report["registered_endpoint_entries"]
            == report["phases"]["axioms"]["endpoint_entries_checked"],
            "Baseline recovery scope is not complete")
    report_axioms = report["allowed_axioms"]
    registry_axioms = pin["registry_allowed_axioms"]
    require(pin["report_allowed_axioms"] == report_axioms
            and len(report_axioms) == len(set(report_axioms))
            and len(registry_axioms) == len(set(registry_axioms))
            and set(report_axioms) == set(registry_axioms),
            "Baseline recovery changes the allowed-axiom policy")
    validate_phases(report, "recovered baseline")

def full_baseline(path):
    names = {"active_ci_report.json", "lean_ci_verification.json", "lean_input_manifest.json"}
    with tarfile.open(path) as archive:
        members = archive.getmembers()
        require(len(members) == len(names) and {m.name for m in members} == names
                and all(m.isfile() for m in members), "Baseline must contain exactly three regular JSON records")
        raw = {m.name: archive.extractfile(m).read() for m in members}
    report = json.loads(raw["active_ci_report.json"])
    receipt = json.loads(raw["lean_ci_verification.json"])
    manifest = json.loads(raw["lean_input_manifest.json"])
    require(receipt["report"]["sha256"] == sha256(raw["active_ci_report.json"]),
            "Baseline receipt does not bind its exact report")
    require(receipt["report"]["path"] == "active_ci_report.json"
            and receipt["identity"]["input_manifest"] == "lean_input_manifest.json",
            "Baseline sibling report/manifest references are invalid")
    require(receipt["status"] == "passed", "Baseline verification receipt is not successful")
    if receipt["ci"]["conclusion"] != "success":
        validate_postprocessing_recovery(report, receipt, manifest, raw["active_ci_report.json"])
    require(receipt["ci"]["mode"] == "full" and report["mode"] == "full",
            "Baseline must be a full verification run")
    require(receipt["audited_commit"] == manifest["baseline_commit"], "Baseline commit identities disagree")
    require(report["source_commit"] == manifest["verified_ci_commit"]
            == receipt.get("verified_ci_commit", receipt["audited_commit"]),
            "Baseline checked-source identities disagree")
    require(manifest["verified_ci_run"] == receipt["ci"]["run_id"], "Baseline run identities disagree")
    inputs = manifest["input_git_blob_sha1"]
    require(manifest["input_count"] == len(inputs)
            and manifest["inputs_fingerprint_sha256"] == fingerprint(inputs),
            "Baseline input manifest fingerprint is invalid")
    require(manifest["working_copy_matches_verified_inputs"] and not manifest["mismatched_paths"],
            "Baseline manifest contains an unresolved identity mismatch")
    return report, receipt, manifest, raw


def validate_phases(report, label):
    require(report["status"] == "passed" and not report.get("errors"), f"{label}: report did not pass")
    phases = report["phases"]
    require(set(phases) == {"rules", "build", "kernel_replay", "axioms"}, f"{label}: incomplete phase set")
    require(all(p.get("status") == "passed" and not p.get("errors") for p in phases.values()),
            f"{label}: a phase failed or is incomplete")
    require(phases["build"]["returncode"] == 0, f"{label}: build failed")
    selected = report["requested_build_modules"]
    require(len(selected) == len(set(selected)) == phases["build"]["selected_module_count"],
            f"{label}: build scope/count mismatch")
    replay = phases["kernel_replay"]
    keys = replay["accepted_module_keys"]
    require(set(keys) == set(selected) and len(keys) == replay["module_count"]
            and replay["incomplete_count"] == 0
            and replay["accepted_unchanged_count"] + replay["requested_replay_count"] == len(keys)
            and all(re.fullmatch(r"[0-9a-f]{64}", value) for value in keys.values()),
            f"{label}: replay coverage/count mismatch")
    requested = report["requested_audit_projects"]
    audits = report["endpoint_audits"]
    require(len(requested) == len(set(requested)) and set(requested) == set(audits),
            f"{label}: project audit scope mismatch")
    require(sum(len(a["requested"]) for a in audits.values()) == phases["axioms"]["endpoint_entries_checked"],
            f"{label}: endpoint audit count mismatch")
    allowed = set(report["allowed_axioms"])
    for project, audit in audits.items():
        require(set(audit["requested"]) == set(audit["observed_axioms"]),
                f"{label}: missing observed endpoint in {project}")
        require(all(set(axioms) <= allowed for axioms in audit["observed_axioms"].values()),
                f"{label}: forbidden observed axiom in {project}")
    require(source_fingerprint(report) == report["source_tree_sha256"], f"{label}: source fingerprint mismatch")


def full_snapshot_summary(old, receipt, manifest, archive, raw, snap, include_inputs):
    """Check an exact retained full snapshot; never execute a verification phase."""
    inputs, projects = snap["input_git_blob_sha1"], snap["registry"]["projects"]
    require(inputs == manifest["input_git_blob_sha1"],
            "Full-baseline-only evidence does not match every current mathematical input")
    require(old["source_modules_sha256"] == snap["source_modules_sha256"],
            "Full-baseline-only source universe differs from the current tree")
    require(old["registry_sha256"] == sha256(json.dumps(snap["registry"], sort_keys=True).encode()),
            "Full-baseline-only registered contracts differ from the current tree")
    require(set(old["endpoint_audits"]) == set(projects)
            and old["registered_projects"] == len(projects)
            and old["registered_endpoint_entries"] == sum(len(p["endpoints"]) for p in projects.values()),
            "Full-baseline-only registry or endpoint universe is incomplete")
    for name, audit in old["endpoint_audits"].items():
        require(audit["requested"] == projects[name]["endpoints"], f"Exact endpoint contract mismatch: {name}")
    result = {
        "schema": 2, "status": "passed", "mode": "full-evidence",
        "claim": "Every current active mathematical input exactly matches the retained full canonical verification report. This command checks identity and evidence only; it did not run Lean.",
        "baseline": {"audited_commit": manifest["baseline_commit"], "source_commit": old["source_commit"],
                     "ci": receipt["ci"], "archive_sha256": sha256(archive.read_bytes()),
                     "report_sha256": sha256(raw["active_ci_report.json"]), "mode": "full"},
        "extensions": [],
        "coverage": {"active_modules": len(snap["source_modules_sha256"]), "mathematical_inputs": len(inputs),
                     "registered_projects": len(projects), "endpoint_entries": old["registered_endpoint_entries"],
                     "unchanged_baseline_modules": len(old["source_modules_sha256"]), "new_modules": [],
                     "extension_overlap_modules": [], "changed_registry_projects": [],
                     "checked_extension_modules": 0, "extension_audited_projects": 0,
                     "extension_audited_endpoint_entries": 0, "baseline_only_projects": len(projects),
                     "baseline_only_endpoint_entries": old["registered_endpoint_entries"]},
        "identity": {"source_tree_sha256": old["source_tree_sha256"], "registry_sha256": old["registry_sha256"],
                     "input_fingerprint_sha256": fingerprint(inputs),
                     "verification_script_sha256": old["verification_script_sha256"],
                     "verification_support_sha256": old["verification_support_sha256"]},
        "limits": ["This command checked exact identities and retained evidence only; Lean was not run.",
                   "Cached acceptance remains acceptance from the original full report, not a new replay.",
                   "All current inputs and contracts must equal the retained full snapshot; additions or changes require separate new verification.",
                   "Archived Lean packages and old Git tags remain outside active-source coverage.",
                   "Compilation does not supply missing construction hypotheses or settle P196."],
        "errors": [],
    }
    if "postprocessing_recovery" in receipt:
        result["baseline"]["postprocessing_recovery"] = receipt["postprocessing_recovery"]
        result["limits"].append("The original full workflow failed in its separate binder after the canonical verifier succeeded; the exact pinned artifact-validation job repaired only that list-order check.")
    if include_inputs:
        result["input_git_blob_sha1"] = inputs
    return result


def validate_composition(root, baseline=None, extension=None, include_inputs=False):
    root = Path(root).resolve()
    baseline = Path(baseline or DEFAULT_BASELINE)
    if not baseline.is_absolute():
        baseline = root / baseline
    paths = DEFAULT_EXTENSIONS if extension is None else extension
    if isinstance(paths, (str, Path)):
        paths = [paths]
    paths = [Path(p) if Path(p).is_absolute() else root / p for p in paths]
    require(len({p.resolve() for p in paths}) == len(paths),
            "Extension reports must be distinct and explicitly ordered")
    old, old_receipt, manifest, old_raw = full_baseline(baseline)
    validate_phases(old, "baseline")
    reports = []
    for index, path in enumerate(paths, 1):
        raw = path.read_bytes()
        report = json.loads(raw)
        validate_phases(report, f"extension {index}")
        require(report["mode"] == "changed", "Every extension must retain changed mode")
        reports.append((path, raw, report))
    if reports:
        require(reports[0][2]["base"] == manifest["baseline_commit"],
                "First extension must use changed mode against the exact full baseline")
    old_sources = old["source_modules_sha256"]
    require(set(old["requested_build_modules"]) == set(old_sources), "Baseline build was not complete")
    require(len(old["endpoint_audits"]) == old["registered_projects"]
            and old["phases"]["axioms"]["endpoint_entries_checked"] == old["registered_endpoint_entries"],
            "Baseline endpoint audit was not complete")
    snap = snapshot(root)
    inputs, old_inputs = snap["input_git_blob_sha1"], manifest["input_git_blob_sha1"]
    require(set(old_inputs) <= set(inputs), "A baseline mathematical input disappeared")
    require({module_name(p) for p in old_inputs if is_module_input(p)}
            == set(old_sources), "Baseline source and input-manifest universes disagree")
    require(all(snap["source_modules_sha256"].get(name) == digest for name, digest in old_sources.items()),
            "An original baseline Lean source changed or disappeared; additive composition is inapplicable")
    global_inputs = {p for p in inputs if not is_module_input(p) and not is_registry_fragment(p)}
    old_global_inputs = {p for p in old_inputs if not is_module_input(p) and not is_registry_fragment(p)}
    require(global_inputs == old_global_inputs and all(inputs[p] == old_inputs[p] for p in global_inputs),
            "A global/Lake/toolchain/legacy-registry input changed")
    require(all(inputs[p] == old_inputs[p] for p in old_inputs if is_module_input(p)),
            "Baseline source bytes disagree with the original input manifest")
    require(old["toolchain"] == snap["toolchain"], "Compiler or toolchain identity changed")
    require(old["verification_script_sha256"] == sha256((root / "tools/verify.py").read_bytes()),
            "Core verifier identity changed")
    support = old["verification_support_sha256"]
    require("lean_source.py" in support, "Verification helper identities changed")
    for name, digest in support.items():
        require(Path(name).name == name and sha256((root / "tools" / name).read_bytes()) == digest,
                f"Verification helper identity changed: {name}")
    registry, origins = snap["registry"], snap["origins"]
    projects = registry["projects"]
    require(set(old["allowed_axioms"]) == set(registry["allowed_axioms"]), "Allowed-axiom policy changed")
    require(set(old["endpoint_audits"]) <= set(projects), "A baseline registry project disappeared")
    changed_projects = {name for name, origin in origins.items()
                        if name not in old["endpoint_audits"] or inputs[origin] != old_inputs.get(origin)}
    if not reports:
        return full_snapshot_summary(old, old_receipt, manifest, baseline, old_raw, snap, include_inputs)
    previous = old
    combined = dict(old["endpoint_audits"])
    known_projects = set(combined)
    audited_projects, selected_modules = set(), set()
    accepted_modules = set(old["phases"]["kernel_replay"]["accepted_module_keys"])
    cohorts = []
    for index, (path, raw, current) in enumerate(reports, 1):
        label = f"extension {index}"
        binding = context_binding(previous, current["base"], snap, known_projects)
        require(current["toolchain"] == old["toolchain"]
                and current["compiler_version"] == old["compiler_version"],
                f"{label}: compiler or toolchain identity changed")
        require(current["verification_script_sha256"] == old["verification_script_sha256"],
                f"{label}: core verifier identity changed")
        require(current["verification_support_sha256"] == support,
                f"{label}: verification helper identities changed")
        require(set(current["allowed_axioms"]) == set(old["allowed_axioms"]),
                f"{label}: allowed-axiom policy changed")
        sources, prior_sources = current["source_modules_sha256"], previous["source_modules_sha256"]
        require(set(prior_sources) <= set(sources)
                and all(sources[n] == h for n, h in prior_sources.items()),
                f"{label}: an earlier checked source changed or disappeared from the intermediate snapshot")
        require(all(snap["source_modules_sha256"].get(n) == h for n, h in sources.items()),
                f"{label}: intermediate source snapshot disagrees with current source bytes")
        new_cohort = set(sources) - set(prior_sources)
        selected = set(current["requested_build_modules"])
        require(new_cohort <= selected <= set(sources),
                f"{label}: a new current module is outside the extension build/replay scope")
        audits = current["endpoint_audits"]
        require(set(audits) <= set(projects), f"{label}: unknown registry project in endpoint audit")
        next_projects = known_projects | set(audits)
        required_audits = ((next_projects - known_projects)
                           | ((changed_projects & next_projects) - audited_projects))
        require(required_audits <= set(audits),
                f"{label}: a changed/new registry contract is outside the extension endpoint audit")
        scoped_registry = dict(registry, projects={name: projects[name] for name in next_projects})
        require(current["registered_projects"] == len(next_projects)
                and current["registered_endpoint_entries"] == sum(len(projects[n]["endpoints"]) for n in next_projects),
                f"{label}: intermediate registry universe/count mismatch; a new contract may be unaudited")
        metadata_context = registry_metadata_context(root, current, raw, scoped_registry, snap, known_projects)
        for name, audit in audits.items():
            require(audit["requested"] == projects[name]["endpoints"], f"Exact endpoint contract mismatch: {name}")
        combined.update(audits)
        known_projects = next_projects
        audited_projects.update(audits)
        selected_modules.update(selected)
        accepted_modules.update(current["phases"]["kernel_replay"]["accepted_module_keys"])
        cohorts.append({
            "source_commit": current["source_commit"], "base": current["base"], "mode": "changed",
            "report_path": path.relative_to(root).as_posix() if path.is_relative_to(root) else str(path),
            "report_sha256": sha256(raw), "selected_modules": len(selected), "audited_projects": len(audits),
            "endpoint_entries": current["phases"]["axioms"]["endpoint_entries_checked"],
            "accepted_unchanged_replay_keys": current["phases"]["kernel_replay"]["accepted_unchanged_count"],
            "fresh_replays": current["phases"]["kernel_replay"]["requested_replay_count"],
            "new_modules": sorted(new_cohort), "overlap_modules": sorted(selected & set(prior_sources)),
            "new_or_changed_contracts": sorted(required_audits),
            "source_tree_sha256": current["source_tree_sha256"], "registry_sha256": current["registry_sha256"],
            "base_context": binding,
        })
        if metadata_context is not None:
            cohorts[-1]["registry_metadata_context"] = metadata_context
        previous = current
    current = reports[-1][2]
    require(current["source_modules_sha256"] == snap["source_modules_sha256"],
            "Final extension source snapshot does not exactly match every current active module")
    require(known_projects == set(projects) and changed_projects <= audited_projects,
            "Composed audits leave a changed/new registry contract uncovered")
    current_registry_digest = sha256(json.dumps(registry, sort_keys=True).encode())
    require((metadata_context or {}).get("current_scoped_registry_sha256", current["registry_sha256"])
            == current_registry_digest,
            "Final extension registry context does not match every current contract")
    current_source_digest = source_fingerprint(dict(current, registry_sha256=current_registry_digest))
    for name, audit in combined.items():
        require(audit["requested"] == projects[name]["endpoints"], f"Exact endpoint contract mismatch: {name}")
    require(accepted_modules == set(snap["source_modules_sha256"]),
            "Composed accepted replay evidence does not cover the current module universe")
    baseline_only = set(projects) - audited_projects
    summary = {
        "schema": 2, "status": "passed", "mode": "composed",
        "claim": "Current active source coverage is composed from a full baseline and ordered exact additive changed-source gates; no single current full run is asserted.",
        "baseline": {"audited_commit": manifest["baseline_commit"], "source_commit": old["source_commit"],
                     "ci": old_receipt["ci"], "archive_sha256": sha256(baseline.read_bytes()),
                     "report_sha256": sha256(old_raw["active_ci_report.json"]), "mode": "full"},
        "extensions": cohorts,
        "coverage": {"active_modules": len(snap["source_modules_sha256"]), "mathematical_inputs": len(inputs),
                     "registered_projects": len(projects), "endpoint_entries": current["registered_endpoint_entries"],
                     "unchanged_baseline_modules": len(old_sources),
                     "new_modules": sorted(set(snap["source_modules_sha256"]) - set(old_sources)),
                     "extension_overlap_modules": sorted(selected_modules & set(old_sources)),
                     "changed_registry_projects": sorted(changed_projects),
                     "checked_extension_modules": len(selected_modules),
                     "extension_audited_projects": len(audited_projects),
                     "extension_audited_endpoint_entries": sum(len(combined[n]["requested"]) for n in audited_projects),
                     "baseline_only_projects": len(baseline_only),
                     "baseline_only_endpoint_entries": sum(len(combined[n]["requested"]) for n in baseline_only)},
        "identity": {"source_tree_sha256": current_source_digest, "registry_sha256": current_registry_digest,
                     "input_fingerprint_sha256": fingerprint(inputs),
                     "verification_script_sha256": current["verification_script_sha256"],
                     "verification_support_sha256": current["verification_support_sha256"]},
        "limits": ["This command checked identities and evidence only; Lean was not run.",
                   "Cached acceptance is reported per original run, not as a fresh replay or a combined live cache.",
                   "Intermediate contracts must equal current scoped contracts, except exact pinned scope-prose strings whose corrected contracts were already audited; original report fingerprints remain recorded separately.",
                   "Different context commits require an explicitly pinned, complete Git comparison with unchanged verification inputs.",
                   "Archived Lean packages and old Git tags remain outside active-source coverage.",
                   "Compilation does not supply missing construction hypotheses or settle P196."],
        "errors": [],
    }
    if metadata_context is not None:
        summary["identity"]["reported_source_tree_sha256"] = current["source_tree_sha256"]
        summary["identity"]["reported_registry_sha256"] = current["registry_sha256"]
        summary["limits"].append("Two exact previously audited registry scope-prose corrections differ from the retained later reports. Original report bytes and fingerprints are preserved; no new Lean execution is claimed for this metadata binding.")
    if "postprocessing_recovery" in old_receipt:
        summary["baseline"]["postprocessing_recovery"] = old_receipt["postprocessing_recovery"]
        summary["limits"].append("The original full workflow failed in its separate binder after the canonical verifier succeeded; an exact pinned artifact-validation job repaired only that list-order check.")
    if len(cohorts) == 1:
        summary["extension"] = cohorts[0]
    if include_inputs:
        summary["input_git_blob_sha1"] = inputs
    return summary




# Exact original successful post-fb4 scopes; the existing metadata safeguards remain unchanged.
PINNED_METADATA_REPORTS.update({'721f187bbdb3cd23337a328bdb2890904f0b407d': {'current_scoped_inputs_fingerprint_sha256': '1cda96666ec5f43bd251656ef74174f3629dcbdffc60d7033bcbfe7491226549',
                                              'current_scoped_registry_sha256': '95ed5de5444c7182e9d408ede12cf8db6f6beffeb46c4bce3804defeee17d3ee',
                                              'lean_tree': '4d5322fae053d79bfe8561659f1bb3e340e26854',
                                              'patches': ['PeriodicCapGluing', 'W20ScalarPairing'],
                                              'report_base': '0409bfc07c294fedce1efb1ea9cdbd6d319e76ce',
                                              'report_sha256': 'f8e9dccf3d3515e5a57b5f497839ad071e9a9b9583d287d035bd649a2f36fad7',
                                              'reported_inputs_fingerprint_sha256': 'ec001d31dd8dd11776bec7c0f3ac695d6a69888e050c2a7bc8ca01b5a34d3273',
                                              'reported_registry_sha256': 'e3133c9c09e3849e8c4c5ab25d7af52b6bc2cf7558ef33b773b1d4d920f2b7e6',
                                              'reported_source_tree_sha256': '1e9d7038314dd7c4ae38df2bea5eb01776bfed82c1314106cd2260285e51616b'},
 'c3d4d4cc171ff29c0b857eb2eb303be0f1646aac': {'current_scoped_inputs_fingerprint_sha256': '6ef172bba31563f90fcbefd3b56b83c15945079184762abb263daa0257251a6e',
                                              'current_scoped_registry_sha256': 'cbb2fb2e1e3436d297f604b243e0754429639267405e5047cbec78ba47577434',
                                              'lean_tree': 'f9ce266858ccb2579d279ea87affa56ee90d793e',
                                              'patches': ['PeriodicCapGluing', 'W20ScalarPairing'],
                                              'report_base': 'fb4abfdf4e63f6650a273a033c53ba3655593bf0',
                                              'report_sha256': 'ddb3b11eb804e754eb1fa6d81c8c88398d118990846be4286eb3457552ce66f9',
                                              'reported_inputs_fingerprint_sha256': '35ca6281cd11b6305b8160ab511540b54ab6c9a2bb65257a246b478a9f3233e5',
                                              'reported_registry_sha256': '2173628c52d63b8cea5ba82e728bf1c4aaecece823447d8b81a964c527ff531e',
                                              'reported_source_tree_sha256': '5bc394a6b9070cbf91f4de654d63abcfade55f602aaa4d814ebf87f2f42d195f'}})
CONTEXT_BINDINGS.update({('92b132fd24e822fe66b126212211f4af77851e6e', 'fb4abfdf4e63f6650a273a033c53ba3655593bf0'): {'ahead_by': 1,
                                                                                            'behind_by': 0,
                                                                                            'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/92b132fd24e822fe66b126212211f4af77851e6e...fb4abfdf4e63f6650a273a033c53ba3655593bf0',
                                                                                            'complete_changed_paths': ['docs/FILE_INDEX.md',
                                                                                                                       'docs/FORMALIZATION_BACKLOG.md',
                                                                                                                       'docs/RESEARCH_INDEX.md',
                                                                                                                       'docs/catalog/files.csv',
                                                                                                                       'docs/catalog/projects.json',
                                                                                                                       'docs/catalog/sources.json',
                                                                                                                       'docs/catalog/summary.json',
                                                                                                                       'reports/research/W20ScalarT240Acceptance/verification.json'],
                                                                                            'merge_base': '92b132fd24e822fe66b126212211f4af77851e6e',
                                                                                            'registry_sha256': '9e9b840ee243ce958b0104a33d83060287cc7435e11c8afcd842b8e809cedb0d',
                                                                                            'source_tree_sha256': 'a474614eea5443b2533f84b63ec9a4cafb22c8e28cde739624061d6008e80f69',
                                                                                            'status': 'ahead',
                                                                                            'total_commits': 1,
                                                                                            'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                                                                                            'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}},
 ('c3d4d4cc171ff29c0b857eb2eb303be0f1646aac', '0409bfc07c294fedce1efb1ea9cdbd6d319e76ce'): {'ahead_by': 1,
                                                                                            'behind_by': 0,
                                                                                            'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/c3d4d4cc171ff29c0b857eb2eb303be0f1646aac...0409bfc07c294fedce1efb1ea9cdbd6d319e76ce',
                                                                                            'complete_changed_paths': ['docs/FILE_INDEX.md',
                                                                                                                       'docs/catalog/files.csv',
                                                                                                                       'docs/catalog/sources.json',
                                                                                                                       'docs/catalog/summary.json',
                                                                                                                       'reports/research/Actual196NativeSamples/README.md',
                                                                                                                       'reports/research/Actual196NativeSamples/canonical_publication_summary.json',
                                                                                                                       'reports/research/Actual196NativeSamples/verification.json'],
                                                                                            'merge_base': 'c3d4d4cc171ff29c0b857eb2eb303be0f1646aac',
                                                                                            'registry_sha256': '2173628c52d63b8cea5ba82e728bf1c4aaecece823447d8b81a964c527ff531e',
                                                                                            'source_tree_sha256': '5bc394a6b9070cbf91f4de654d63abcfade55f602aaa4d814ebf87f2f42d195f',
                                                                                            'status': 'ahead',
                                                                                            'total_commits': 1,
                                                                                            'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
                                                                                            'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}})


# Original145-module scope covers every addition after the exact56820 source boundary.
PINNED_METADATA_REPORTS.update({'485abd0364fe5188b996da7f0bf326c3b5fc8a7c': {'current_scoped_inputs_fingerprint_sha256': '828979170705dc179c370f6724ccee032fd01f0c7e03f8edf4e0a610eee949c0',
                                              'current_scoped_registry_sha256': 'a0b1d80d544ca1c2302da3e987401577b3d82aea192282089814d4998d64f264',
                                              'lean_tree': '744ffce3e82a076dfbb3f799c5661adc397b8ae1',
                                              'patches': ['PeriodicCapGluing', 'W20ScalarPairing'],
                                              'report_base': '56820e91df06aeb21b2b03c57011c094828f2862',
                                              'report_sha256': '0a3304decd35170fb42732080e9314397fb3001fcdd0333b8466403b2554c16e',
                                              'reported_inputs_fingerprint_sha256': '3774dca2333ffbce42859e137aee08dd0e88fe5326063c56e3caf58335daa4e1',
                                              'reported_registry_sha256': 'ac4e334f4728e885833678c1a4aa4372ce6c16ab0d8a90a119a8a6d4a4359da4',
                                              'reported_source_tree_sha256': 'e6ba4285299144a9da378fa688a36e16be5c4003c86cb51823edf1476bb1bf95'}})


PINNED_METADATA_REPORTS.update({'2973ccb1ded30dd938093a17dc1cd817b947bfd2': {'current_scoped_inputs_fingerprint_sha256': '9b3e27f569e8e5de40a9e78d28f36efe8c1990a7baca5a34bd69c9007a0b51f2',
                                              'current_scoped_registry_sha256': '488fd4285c53c66d1b21d8be3982b429fa984756afa1fa9bc6556cde99ac27f6',
                                              'lean_tree': '81fb3febca5dc15831dd9bd2f25cdb0b12f9f05d',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': 'dc10e2473f67a1036dd4ae8b387e51621dd0a0ff',
                                              'report_sha256': '7921c4349452760e14c6118c1d3d23d7b0336fe1efbeda45323315f97469a680',
                                              'reported_inputs_fingerprint_sha256': '3e51cb607a7d38bbd7c973a136790b1032049767787fc1367d51fe6fbed83ed1',
                                              'reported_registry_sha256': '16d8fc349c38ad286d6627d429f8aadba8662eb680525c2c0fdaaa2ba52a1867',
                                              'reported_source_tree_sha256': '538147ed09ab1b89c703fd8dab178d2dfbaa90f484532549f605e6ec7e3ff0ec'},
 '592e14248fa7922acc7edef55a640d8dc250867f': {'current_scoped_inputs_fingerprint_sha256': '448de6000c34c4a42a67882080aace464316234aa57241d3eb7048b0d5e5bdcd',
                                              'current_scoped_registry_sha256': '8872b35cbbb2a1735c16c80bf42ddb2fc47ffbe435e6b29d826d99296e635f2f',
                                              'lean_tree': '00009afa9a3b74631c466df716827c4036ef3372',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '40851a9c3ef23e775739a109646ff48a26d58b90',
                                              'report_sha256': 'b18ac0b6eb67a00800e03ce4977f699d51a12aea49b56a768412089941f80f67',
                                              'reported_inputs_fingerprint_sha256': '7dc367756dd9584420425cee073a3687e01bf471ff68b755b0bd6de91d7a8ad7',
                                              'reported_registry_sha256': '41bc9b250792bda335f53040639a21cf0fc478ce7692e142302b9ae175b0098f',
                                              'reported_source_tree_sha256': 'cb01f07fdea2d1a958939f210c484064f3cf600c26978ef4eb2f2657aefd8325'}})
PINNED_METADATA_BASE_CONTEXTS[('485abd0364fe5188b996da7f0bf326c3b5fc8a7c', 'dc10e2473f67a1036dd4ae8b387e51621dd0a0ff')] = {'base_commit': 'dc10e2473f67a1036dd4ae8b387e51621dd0a0ff',
 'base_input_count': 7028,
 'base_inputs_fingerprint_sha256': '34e31a007b25e859ef2e5d8336b482b8173c24a98d8b21b84cef96e547491327',
 'base_lean_tree': '22844dd42328c99c7d6a4b69bb34593a44edaec4',
 'changed_inputs': {'lean/registry.d/PeriodicCapGluing.json': {'base_blob': '3c07111f4ead9d427730d39230cbc4201634cff7',
                                                               'source_blob': 'c2dbde992f90257d5d8eb4112e3ae3313dbee084'}},
 'kind': 'pinned-complete-input-map-prose-only',
 'note': 'The earlier raw485 report and its already validated corrected scope are separately '
         'fingerprinted. Actual485-to-dc10 changes only the approved ScalarPairing scope; the '
         'current-scoped-to-base map changes only PeriodicCapGluing prose.',
 'registry_sha256': 'ac4e334f4728e885833678c1a4aa4372ce6c16ab0d8a90a119a8a6d4a4359da4',
 'reported_source_input_count': 7028,
 'reported_source_inputs_fingerprint_sha256': '3774dca2333ffbce42859e137aee08dd0e88fe5326063c56e3caf58335daa4e1',
 'reported_source_to_base_changes': {'lean/registry.d/W20ScalarPairing.json': {'base_blob': '5d60774a36d26722d20946eacbf24e900e12d250',
                                                                               'source_blob': '582fa7ad665a91524a6fa45de98ba8b3f786c860'}},
 'source_commit': '485abd0364fe5188b996da7f0bf326c3b5fc8a7c',
 'source_input_count': 7028,
 'source_input_scope': 'validated-current-scoped-metadata',
 'source_inputs_fingerprint_sha256': '828979170705dc179c370f6724ccee032fd01f0c7e03f8edf4e0a610eee949c0',
 'source_lean_tree': '744ffce3e82a076dfbb3f799c5661adc397b8ae1',
 'source_tree_sha256': 'e6ba4285299144a9da378fa688a36e16be5c4003c86cb51823edf1476bb1bf95',
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('2973ccb1ded30dd938093a17dc1cd817b947bfd2', '40851a9c3ef23e775739a109646ff48a26d58b90')] = {'ahead_by': 1,
 'behind_by': 0,
 'commits': [{'parents': ['2973ccb1ded30dd938093a17dc1cd817b947bfd2'],
              'sha': '40851a9c3ef23e775739a109646ff48a26d58b90'}],
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/2973ccb1ded30dd938093a17dc1cd817b947bfd2...40851a9c3ef23e775739a109646ff48a26d58b90',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/RESEARCH_INDEX.md',
                            'docs/catalog/duplicates.json',
                            'docs/catalog/endpoints.csv',
                            'docs/catalog/files.csv',
                            'docs/catalog/projects.json',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/W20ScalarT240OuterThird49/integration-verification.json'],
 'merge_base': '2973ccb1ded30dd938093a17dc1cd817b947bfd2',
 'registry_sha256': '16d8fc349c38ad286d6627d429f8aadba8662eb680525c2c0fdaaa2ba52a1867',
 'source_tree_sha256': '538147ed09ab1b89c703fd8dab178d2dfbaa90f484532549f605e6ec7e3ff0ec',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact c326 retained gates; no verifier or acceptance-rule change.
PINNED_METADATA_REPORTS.update({'631bb87d82940cb2db5496fb870db0f3d8a76182': {'current_scoped_inputs_fingerprint_sha256': '0c86c687056da8eadf0d133d00e71729851b232aca080b03553659fe5963b3d5',
                                              'current_scoped_registry_sha256': '4ceeff745f1744b0cb5fac844270ed9caee894292b3cb65cae57fcfaf3822a90',
                                              'lean_tree': '703c0133a35fe0b8d0169f889825763374e9f5da',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '120654292790a5aa424a0a1052594cfe6ac83430',
                                              'report_sha256': '1917fcaa57c0f0658d14596bd8e4eebf12294116d8e1ded131199532728cf139',
                                              'reported_inputs_fingerprint_sha256': 'ad1f2386b8f19f23453bc3e6f0896d7867dd4f14c8cf095d59fc6fdbcc12073d',
                                              'reported_registry_sha256': '7398abd87879516a99ea4265b40fecf641cf77af6601e28d18e6cc99e0ecf7cc',
                                              'reported_source_tree_sha256': '183b246f0eccfffa3a7ab2a29ee7d6c3b2cc2efd4fb22cde265b77b6bca55b92'},
 'a23f5ff58fbda569e4dc5c62351070636348fee9': {'current_scoped_inputs_fingerprint_sha256': '8f6766ce9b34d13f175c13bc3931470dbd71b88d046cc177b39d0db5ac6f0c08',
                                              'current_scoped_registry_sha256': 'c47d621f7a19fe6efad012862b1a6d98914e4c5f44f44e189e12ece6eee60ed8',
                                              'lean_tree': '2a20fc2bd2b1bcd0fb29191bd8875603e75b4f6d',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': 'ebecf62e083034c8faae625e69c190530974ed38',
                                              'report_sha256': 'aaa25be064f040ec5c86c43590b2fec99849e8cc0566bbab519e36670eb2caac',
                                              'reported_inputs_fingerprint_sha256': 'b4b88b39b5e9e9dd1e775e009049938b06589cbb78d9a210b90976e96b45cc14',
                                              'reported_registry_sha256': 'a3f8c7b0ff1b446316c5bea06d586f690cc7d311d9da41fca712c31090fd0635',
                                              'reported_source_tree_sha256': 'dceb592036c1e150e85be4e2618169b3f06a9f28c172642bf7f8260bd7775c50'}})
CONTEXT_BINDINGS[('592e14248fa7922acc7edef55a640d8dc250867f', 'ebecf62e083034c8faae625e69c190530974ed38')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/592e14248fa7922acc7edef55a640d8dc250867f...ebecf62e083034c8faae625e69c190530974ed38',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196PositiveSampleProvenance/canonical_publication_summary.json',
                            'reports/research/Actual196PositiveSampleProvenance/verification.json'],
 'merge_base': '592e14248fa7922acc7edef55a640d8dc250867f',
 'registry_sha256': '41bc9b250792bda335f53040639a21cf0fc478ce7692e142302b9ae175b0098f',
 'source_tree_sha256': 'cb01f07fdea2d1a958939f210c484064f3cf600c26978ef4eb2f2657aefd8325',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('a23f5ff58fbda569e4dc5c62351070636348fee9', '120654292790a5aa424a0a1052594cfe6ac83430')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/a23f5ff58fbda569e4dc5c62351070636348fee9...120654292790a5aa424a0a1052594cfe6ac83430',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196TwentyOneQueryAssignments/README.md',
                            'reports/research/Actual196TwentyOneQueryAssignments/canonical_publication_summary.json',
                            'reports/research/Actual196TwentyOneQueryAssignments/verification.json'],
 'merge_base': 'a23f5ff58fbda569e4dc5c62351070636348fee9',
 'registry_sha256': 'a3f8c7b0ff1b446316c5bea06d586f690cc7d311d9da41fca712c31090fd0635',
 'source_tree_sha256': 'dceb592036c1e150e85be4e2618169b3f06a9f28c172642bf7f8260bd7775c50',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('631bb87d82940cb2db5496fb870db0f3d8a76182', 'c326b93216cd8674fe71f18b1da9e65af77b9a14')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/631bb87d82940cb2db5496fb870db0f3d8a76182...c326b93216cd8674fe71f18b1da9e65af77b9a14',
 'complete_changed_paths': ['docs/ARCHIVE_CONTENTS.md',
                            'docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/RESEARCH_INDEX.md',
                            'docs/catalog/archives.csv.gz',
                            'docs/catalog/duplicates.json',
                            'docs/catalog/endpoints.csv',
                            'docs/catalog/files.csv',
                            'docs/catalog/projects.json',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196PositiveSampleProvenance/schema-binding.json',
                            'reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json',
                            'reports/research/W20ScalarT240FifthDomains/object-restoration.json',
                            'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
                            'research/checkpoints/4363-t240-fifth/publication.json'],
 'merge_base': '631bb87d82940cb2db5496fb870db0f3d8a76182',
 'registry_sha256': '7398abd87879516a99ea4265b40fecf641cf77af6601e28d18e6cc99e0ecf7cc',
 'source_tree_sha256': '183b246f0eccfffa3a7ab2a29ee7d6c3b2cc2efd4fb22cde265b77b6bca55b92',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 1ee retained gates; no verifier or acceptance-rule change.
PINNED_METADATA_REPORTS.update({'49e7e0d2da148c234d6db2b7d519724c59205193': {'current_scoped_inputs_fingerprint_sha256': '425c01e2c17e2ee0582f9bc6c37051066f980f7ec3558b55fe779017978c7003',
                                              'current_scoped_registry_sha256': '1eac6b40f8d1731959f6e768eea282f76efe1b024366cc6d8e409fa51885bdd2',
                                              'lean_tree': '44560951a2ca48ab07800da0912810df13d10d02',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': 'a7665f7bb60e7aad973a9381e9bfc01f53bebb62',
                                              'report_sha256': '37a4220c761cd842700e60d151648f1346f3258493988f80be1afc118a7bc70a',
                                              'reported_inputs_fingerprint_sha256': '8874eff6746df9a6b26a22c317fd2704a5aae2e7e2236148302322186326a8e7',
                                              'reported_registry_sha256': 'fc54dfa36b8710ff26dd9a93215028503ca55f20ec0db1b1502952a942687143',
                                              'reported_source_tree_sha256': 'c119151174e07e900deada5eaf7e3b5c9cc35619857c2351b4fb293ef8f11898'},
 'a87e5fff058f93fb39d34d93fd4f369d0d976b4b': {'current_scoped_inputs_fingerprint_sha256': '42439f15b32d2b227d4254b46b4b113f8aa435fc0f8be6883ebab4fe4161f827',
                                              'current_scoped_registry_sha256': '6e589eacef6b528d387a4ddd5215cc8d5e05e9eaa98197c9e6e38fc1596a6c96',
                                              'lean_tree': 'd3c5c7ae1c719670740174eae41b934ae1ad21c7',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': 'c326b93216cd8674fe71f18b1da9e65af77b9a14',
                                              'report_sha256': 'bfc71a2785d0790bb6da3c79afb580e300712d7980f98ba725ffa34214074fa0',
                                              'reported_inputs_fingerprint_sha256': '90800cb85ca3b95bf8f5a4ccc40a231468d24e815e6a0d46ab865562f871d5b7',
                                              'reported_registry_sha256': '74cc7641067e710f90b3ac2d65da094ba3bdea0d3c7cfb6487dd715a518b6108',
                                              'reported_source_tree_sha256': 'ec67c3b7ef6687b6010720627ec58782f803f0365d516e997267f7be046e16b8'},
 'ccd28a633061c7025e2440ad6ce7cc52ffdc84c0': {'current_scoped_inputs_fingerprint_sha256': '025752c33d873a59e671af2a6373d7c6185083e866f7bc0876d0db1ef8bbfb53',
                                              'current_scoped_registry_sha256': 'e5442d00fc5c4b8cd20c72fcf8188dca589007462c6d65a53acc61a5d6526ae9',
                                              'lean_tree': '10469c654261c173e705adc3c12c91cf709f3483',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '94b921834d08a668fdba67f352c8781d37457b70',
                                              'report_sha256': '090d536d7a84cf9cb85f67c09b737e54f16f69599baec6dedcac79e0fdc2d537',
                                              'reported_inputs_fingerprint_sha256': '4b908fe2f4183bd5d03ea79e20fba7e9ad979470a17a49763e0eca2cadcb5ebc',
                                              'reported_registry_sha256': '59eea943589d3076eabc78f0fe9ffb09a95c2e0abb159465b81e05b0d4ecc014',
                                              'reported_source_tree_sha256': 'a3f08e25222f8b900adebffe7b7048191639cd6f2e4e92f72b4de79e61b7d89b'}})
CONTEXT_BINDINGS[('631bb87d82940cb2db5496fb870db0f3d8a76182', 'c326b93216cd8674fe71f18b1da9e65af77b9a14')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/631bb87d82940cb2db5496fb870db0f3d8a76182...c326b93216cd8674fe71f18b1da9e65af77b9a14',
 'complete_changed_paths': ['docs/ARCHIVE_CONTENTS.md',
                            'docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/RESEARCH_INDEX.md',
                            'docs/catalog/archives.csv.gz',
                            'docs/catalog/duplicates.json',
                            'docs/catalog/endpoints.csv',
                            'docs/catalog/files.csv',
                            'docs/catalog/projects.json',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196PositiveSampleProvenance/schema-binding.json',
                            'reports/research/Actual196TwentyOneQueryAssignments/schema-binding.json',
                            'reports/research/W20ScalarT240FifthDomains/object-restoration.json',
                            'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
                            'research/checkpoints/4363-t240-fifth/publication.json'],
 'merge_base': '631bb87d82940cb2db5496fb870db0f3d8a76182',
 'registry_sha256': '7398abd87879516a99ea4265b40fecf641cf77af6601e28d18e6cc99e0ecf7cc',
 'source_tree_sha256': '183b246f0eccfffa3a7ab2a29ee7d6c3b2cc2efd4fb22cde265b77b6bca55b92',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('a87e5fff058f93fb39d34d93fd4f369d0d976b4b', '94b921834d08a668fdba67f352c8781d37457b70')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/a87e5fff058f93fb39d34d93fd4f369d0d976b4b...94b921834d08a668fdba67f352c8781d37457b70',
 'complete_changed_paths': ['docs/ARCHIVE_CONTENTS.md',
                            'docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/RESEARCH_INDEX.md',
                            'docs/catalog/archives.csv.gz',
                            'docs/catalog/duplicates.json',
                            'docs/catalog/endpoints.csv',
                            'docs/catalog/files.csv',
                            'docs/catalog/projects.json',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json'],
 'merge_base': 'a87e5fff058f93fb39d34d93fd4f369d0d976b4b',
 'registry_sha256': '74cc7641067e710f90b3ac2d65da094ba3bdea0d3c7cfb6487dd715a518b6108',
 'source_tree_sha256': 'ec67c3b7ef6687b6010720627ec58782f803f0365d516e997267f7be046e16b8',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('ccd28a633061c7025e2440ad6ce7cc52ffdc84c0', 'a7665f7bb60e7aad973a9381e9bfc01f53bebb62')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/ccd28a633061c7025e2440ad6ce7cc52ffdc84c0...a7665f7bb60e7aad973a9381e9bfc01f53bebb62',
 'complete_changed_paths': ['docs/ARCHIVE_CONTENTS.md',
                            'docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/RESEARCH_INDEX.md',
                            'docs/catalog/archives.csv.gz',
                            'docs/catalog/duplicates.json',
                            'docs/catalog/endpoints.csv',
                            'docs/catalog/files.csv',
                            'docs/catalog/projects.json',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/W20ScalarT240OuterJoint53To61/accepted-objects.hashes.json',
                            'reports/research/W20ScalarT240OuterJoint53To61/accepted-objects.tar.gz',
                            'reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json',
                            'reports/research/W20ScalarT240OuterJoint53To61/verification.json'],
 'merge_base': 'ccd28a633061c7025e2440ad6ce7cc52ffdc84c0',
 'registry_sha256': '59eea943589d3076eabc78f0fe9ffb09a95c2e0abb159465b81e05b0d4ecc014',
 'source_tree_sha256': 'a3f08e25222f8b900adebffe7b7048191639cd6f2e4e92f72b4de79e61b7d89b',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('49e7e0d2da148c234d6db2b7d519724c59205193', '1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/49e7e0d2da148c234d6db2b7d519724c59205193...1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196NativeSuffixCore/README.md',
                            'reports/research/Actual196NativeSuffixCore/canonical_publication_summary.json',
                            'reports/research/Actual196NativeSuffixCore/object_recovery_execution.json',
                            'reports/research/Actual196NativeSuffixCore/verification.json'],
 'merge_base': '49e7e0d2da148c234d6db2b7d519724c59205193',
 'registry_sha256': 'fc54dfa36b8710ff26dd9a93215028503ca55f20ec0db1b1502952a942687143',
 'source_tree_sha256': 'c119151174e07e900deada5eaf7e3b5c9cc35619857c2351b4fb293ef8f11898',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 865 retained gates; no verifier or acceptance-rule change.
PINNED_METADATA_REPORTS.update({'0af751078dccc6a3f982c18cbfc60e50bb5aaac9': {'current_scoped_inputs_fingerprint_sha256': '59d4e4f4859bc07904932e749abe50ea299b9a74c4c249b1a9c61a2d8630fe5d',
                                              'current_scoped_registry_sha256': '42136a339bcc67b7120465a36d86d8dfd8b2771d54164407ca63476aa996a5e7',
                                              'lean_tree': 'f522b3a78839af873c76526f8ae5b86b82e99a95',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '6cc00339b64099331f0b67f751a08ff6ade0cad3',
                                              'report_sha256': 'a95ee74614a68744b46dc43a1376fd4dce5ea1ca771c7bb5f76c16d931900585',
                                              'reported_inputs_fingerprint_sha256': '2a6fc322bbfd2c2462558e4929b45b6555da00f689bcb9f3728c025cddbbfd3f',
                                              'reported_registry_sha256': '75e857aa29007fe7e10abec09ea668fc66fa039b5a21872418530cf0ba317274',
                                              'reported_source_tree_sha256': '8d8ba33193e1b9f7ec7175327afec2dd8c493e5655608f4968d69d411accee57'},
 '524d9a5e8aad6e0833e4af99c6529ac6e4119397': {'current_scoped_inputs_fingerprint_sha256': 'b6c5752eaafc37fc7d25f5e4edc13905c1047862a8e206a561fc7c5b96376c05',
                                              'current_scoped_registry_sha256': '43b434d6b6df8d60faba71f68d9171df82db75c8c78d9dcf3ef0a6272b48c0b8',
                                              'lean_tree': '0ae51ea0e5e4db2732698b8b20b2f735cfbd1103',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86',
                                              'report_sha256': '3ac0b8de5038f3e05bc0657a194b53b2aacb78eacfecd7b4fc2aa1848d5a7dce',
                                              'reported_inputs_fingerprint_sha256': '2ef30a10e1a1436fd933cc30fc37f5dde16fe034c506712f9c2094d28b7bff5c',
                                              'reported_registry_sha256': 'd3d4299944033e2016af52d16c5acbba66a6ef020d31011bfc715e8528544262',
                                              'reported_source_tree_sha256': 'dc5cefd7c11f6445b06bfdd9d429dca6a1c62741e094caee88553b13f3d8ed0a'},
 'd356bbcf959b6fa77126988e3ce13a51ec899ff8': {'current_scoped_inputs_fingerprint_sha256': 'bb1097a36851d018f6a4a2d971ee746bd79b317ce4e5a7eabd89b3ff0319afb9',
                                              'current_scoped_registry_sha256': '35ab8ed36f0f2bdf4339734c35f67a43b2a0ebc50ca994eb4bd604130e98b715',
                                              'lean_tree': '9429e3c28bccd731ce2c32bbb55f9ebc8fb594ac',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '6eb4bbd112b33720132e4c063fcc0eaa5addfddd',
                                              'report_sha256': '7e85a2e80b81ae0838978c6af0d0567aef88dda5c5414477d7a460faf46c4608',
                                              'reported_inputs_fingerprint_sha256': '3885a5de132b2a051109d35d246e9c501b106d62f9062eccdff30d93f3cfcafb',
                                              'reported_registry_sha256': '40a9563675fda51eb4201732ccdbf1444ff740913bd276a7da1dc298c85bf72d',
                                              'reported_source_tree_sha256': 'c0fe20827bfd282b4033778d9307c5e7e2ff91697be0f7c45cff5167ed09dcdc'}})
CONTEXT_BINDINGS[('49e7e0d2da148c234d6db2b7d519724c59205193', '1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://github.com/taco-jpg/p196-algorithm/compare/49e7e0d2da148c234d6db2b7d519724c59205193...1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196NativeSuffixCore/README.md',
                            'reports/research/Actual196NativeSuffixCore/canonical_publication_summary.json',
                            'reports/research/Actual196NativeSuffixCore/object_recovery_execution.json',
                            'reports/research/Actual196NativeSuffixCore/verification.json'],
 'merge_base': '49e7e0d2da148c234d6db2b7d519724c59205193',
 'registry_sha256': 'fc54dfa36b8710ff26dd9a93215028503ca55f20ec0db1b1502952a942687143',
 'source_tree_sha256': 'c119151174e07e900deada5eaf7e3b5c9cc35619857c2351b4fb293ef8f11898',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('524d9a5e8aad6e0833e4af99c6529ac6e4119397', '6cc00339b64099331f0b67f751a08ff6ade0cad3')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/524d9a5e8aad6e0833e4af99c6529ac6e4119397...6cc00339b64099331f0b67f751a08ff6ade0cad3',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196AnchorNormalForm/README.md',
                            'reports/research/Actual196AnchorNormalForm/canonical_publication_summary.json',
                            'reports/research/Actual196AnchorNormalForm/verification.json'],
 'merge_base': '524d9a5e8aad6e0833e4af99c6529ac6e4119397',
 'registry_sha256': 'd3d4299944033e2016af52d16c5acbba66a6ef020d31011bfc715e8528544262',
 'source_tree_sha256': 'dc5cefd7c11f6445b06bfdd9d429dca6a1c62741e094caee88553b13f3d8ed0a',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('0af751078dccc6a3f982c18cbfc60e50bb5aaac9', '6eb4bbd112b33720132e4c063fcc0eaa5addfddd')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/0af751078dccc6a3f982c18cbfc60e50bb5aaac9...6eb4bbd112b33720132e4c063fcc0eaa5addfddd',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/Actual196AnchorNormalFormN/README.md',
                            'reports/research/Actual196AnchorNormalFormN/canonical_publication_summary.json',
                            'reports/research/Actual196AnchorNormalFormN/verification.json'],
 'merge_base': '0af751078dccc6a3f982c18cbfc60e50bb5aaac9',
 'registry_sha256': '75e857aa29007fe7e10abec09ea668fc66fa039b5a21872418530cf0ba317274',
 'source_tree_sha256': '8d8ba33193e1b9f7ec7175327afec2dd8c493e5655608f4968d69d411accee57',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('d356bbcf959b6fa77126988e3ce13a51ec899ff8', '8653bd568362d4fd2a7a24b14aee5a7453086685')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/d356bbcf959b6fa77126988e3ce13a51ec899ff8...8653bd568362d4fd2a7a24b14aee5a7453086685',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/NativeEncodingClosureCompleteness/README.md',
                            'reports/research/NativeEncodingClosureCompleteness/canonical_publication_summary.json',
                            'reports/research/NativeEncodingClosureCompleteness/verification.json'],
 'merge_base': 'd356bbcf959b6fa77126988e3ce13a51ec899ff8',
 'registry_sha256': '40a9563675fda51eb4201732ccdbf1444ff740913bd276a7da1dc298c85bf72d',
 'source_tree_sha256': 'c0fe20827bfd282b4033778d9307c5e7e2ff91697be0f7c45cff5167ed09dcdc',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 1f25 retained gate; no verifier or acceptance-rule change.
PINNED_METADATA_REPORTS.update({'538962eb6e23b6047853d3ecf7e68890fbbbc71a': {'current_scoped_inputs_fingerprint_sha256': '784947f59e942f59650af80bea03bfb834a8472818951a1a6081c5ce3745dfc7',
                                              'current_scoped_registry_sha256': '5b11f78007d527d593a4bd422b180f597177205ce038b08d6c1744edfd70466b',
                                              'lean_tree': 'f839c95b5b2d5b9986b3aa2cda995bd08cae6eae',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '8653bd568362d4fd2a7a24b14aee5a7453086685',
                                              'report_sha256': 'e4d746ae84e068b65e2a94f3b1fde92d27b3e21de4db120083ee5af8afa1bdd0',
                                              'reported_inputs_fingerprint_sha256': '294969925e25aa1e8cfcd929d6547633793106ef3b6dd21e42d0420c7f82dad8',
                                              'reported_registry_sha256': '2e6c504dd0c7e2ff15280e06f9f01307360aed77f80c5768ffb98307d56dba22',
                                              'reported_source_tree_sha256': 'fd5d758b891f92b8a20ddca9b3159627d7ab5c0afdf03d3e5662c292aeac3cc5'}})
CONTEXT_BINDINGS[('d356bbcf959b6fa77126988e3ce13a51ec899ff8', '8653bd568362d4fd2a7a24b14aee5a7453086685')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/d356bbcf959b6fa77126988e3ce13a51ec899ff8...8653bd568362d4fd2a7a24b14aee5a7453086685',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/NativeEncodingClosureCompleteness/README.md',
                            'reports/research/NativeEncodingClosureCompleteness/canonical_publication_summary.json',
                            'reports/research/NativeEncodingClosureCompleteness/verification.json'],
 'merge_base': 'd356bbcf959b6fa77126988e3ce13a51ec899ff8',
 'registry_sha256': '40a9563675fda51eb4201732ccdbf1444ff740913bd276a7da1dc298c85bf72d',
 'source_tree_sha256': 'c0fe20827bfd282b4033778d9307c5e7e2ff91697be0f7c45cff5167ed09dcdc',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('538962eb6e23b6047853d3ecf7e68890fbbbc71a', '1f25df2be667bbc9b971016fb356514ea62d5dd8')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/538962eb6e23b6047853d3ecf7e68890fbbbc71a...1f25df2be667bbc9b971016fb356514ea62d5dd8',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/NativeEncodingSafetyCompleteness/README.md',
                            'reports/research/NativeEncodingSafetyCompleteness/canonical_publication_summary.json',
                            'reports/research/NativeEncodingSafetyCompleteness/verification.json'],
 'merge_base': '538962eb6e23b6047853d3ecf7e68890fbbbc71a',
 'registry_sha256': '2e6c504dd0c7e2ff15280e06f9f01307360aed77f80c5768ffb98307d56dba22',
 'source_tree_sha256': 'fd5d758b891f92b8a20ddca9b3159627d7ab5c0afdf03d3e5662c292aeac3cc5',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 8de retained gate; no verifier or acceptance-rule change.
HISTORICAL_EXTENSION_DEFAULTS = {'1f25df2be667bbc9b971016fb356514ea62d5dd8': ('docs/audit/history/extension_56820e9_report.json',
 'reports/research/PeriodicCapReturn/verification.json',
 'reports/research/W20ScalarT240OuterThird49/integration-verification.json',
 'reports/research/Actual196PositiveSampleProvenance/verification.json',
 'reports/research/Actual196TwentyOneQueryAssignments/verification.json',
 'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
 'reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json',
 'reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json',
 'reports/research/Actual196NativeSuffixCore/verification.json',
 'reports/research/Actual196AnchorNormalForm/verification.json',
 'reports/research/Actual196AnchorNormalFormN/verification.json',
 'reports/research/NativeEncodingClosureCompleteness/verification.json',
 'reports/research/NativeEncodingSafetyCompleteness/verification.json')}
PINNED_METADATA_REPORTS.update({'696a4dd23f2105cf35316b542ea4966293a0efa6': {'current_scoped_inputs_fingerprint_sha256': '0925448dce5f08d27faa55816de72bc9de77c6c032b93ea8595bf7ac84e1d73f',
                                              'current_scoped_registry_sha256': '854eb4d70643496fc5530d5b93e0dd05fa1e799a727dfe18f41e88446801bde7',
                                              'lean_tree': '432b9358fd992d57befa54119fd2c995fde0d238',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86',
                                              'report_sha256': '3b00e5a5a4131ffa4e32f2ea1fc6dc1c558b5041699ec2099754d2ca0989102b',
                                              'reported_inputs_fingerprint_sha256': '09ab5621b7be0f019c299f9fadf7eb552abee18eeb6c07c64a8a0502dd1e4293',
                                              'reported_registry_sha256': '25b381aec6d5df901e30ec7823302cba618c080345a61b8ac421a76bfc12008f',
                                              'reported_source_tree_sha256': 'a65176308f5e224ac040f76e886ed08ada005a12a5d6dd26c3726b59ae366287'},
 '94fdb0bb7d964404f78698f1a36d32187fbef5c6': {'current_scoped_inputs_fingerprint_sha256': 'effa55edb33909902279edc404f95da3a1904a29e65583740d061653e99eb898',
                                              'current_scoped_registry_sha256': '8c8b69ee8577781c08c7dc8f96a11436edeed6d89b47bd58342ead6947c6ab10',
                                              'lean_tree': 'cc2785e500fb34a0564a7dd56b8febb2cf898ae1',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '696a4dd23f2105cf35316b542ea4966293a0efa6',
                                              'report_sha256': '5e9aaf18e6d1148c7f32c719988944a44d21e82f7e3ac9e1afdfc482097e1408',
                                              'reported_inputs_fingerprint_sha256': '7716e4405947fab1d16fb175eb5e273f0ba68deadbda3af8c3f533f4909b5d97',
                                              'reported_registry_sha256': '6c39ad46a36dbea5da7a2fe50785438c78e4d6943435deeb9f25c8b83a89f96d',
                                              'reported_source_tree_sha256': '1833d406ee0b8fd22ddde5fc11c56555cece298a89c853a237e8d142dff0c4bd'}})
CONTEXT_BINDINGS[('94fdb0bb7d964404f78698f1a36d32187fbef5c6', '8de09b79c55f3ea0921f434b46855cb6280c5e1d')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/94fdb0bb7d964404f78698f1a36d32187fbef5c6...8de09b79c55f3ea0921f434b46855cb6280c5e1d',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/NativeVendorClosureCompleteness/README.md',
                            'reports/research/NativeVendorClosureCompleteness/canonical_publication_summary.json',
                            'reports/research/NativeVendorClosureCompleteness/verification.json'],
 'merge_base': '94fdb0bb7d964404f78698f1a36d32187fbef5c6',
 'registry_sha256': '6c39ad46a36dbea5da7a2fe50785438c78e4d6943435deeb9f25c8b83a89f96d',
 'source_tree_sha256': '1833d406ee0b8fd22ddde5fc11c56555cece298a89c853a237e8d142dff0c4bd',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 7b16 retained gate; no verifier or acceptance-rule change.
PINNED_METADATA_REPORTS.update({'ce36d081720e92d389cb1f49121bef011ff8c33f': {'current_scoped_inputs_fingerprint_sha256': 'f7705999e2df66d11c5c78eeefe85c01165065dabe713f2f4a63d843d9f2f0e2',
                                              'current_scoped_registry_sha256': '08182624dc2f4821eb6a253b9542f45a01913a32c7f51556cc90612011f0f368',
                                              'lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '8de09b79c55f3ea0921f434b46855cb6280c5e1d',
                                              'report_sha256': 'aad841492d05af6cf808da083747b47817dc320197325bb3b17a531d620a3e11',
                                              'reported_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
                                              'reported_registry_sha256': 'bc75b756fdd8b2f61732e3fea72d28ee956e5856e5d88e0c5d12d28bac97f496',
                                              'reported_source_tree_sha256': 'bcbd9ca4f8f172582ca541860f2837ec6f3d073d33a8aba0edc30be8d7a4cf19'}})
CONTEXT_BINDINGS[('94fdb0bb7d964404f78698f1a36d32187fbef5c6', '8de09b79c55f3ea0921f434b46855cb6280c5e1d')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/94fdb0bb7d964404f78698f1a36d32187fbef5c6...8de09b79c55f3ea0921f434b46855cb6280c5e1d',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/NativeVendorClosureCompleteness/README.md',
                            'reports/research/NativeVendorClosureCompleteness/canonical_publication_summary.json',
                            'reports/research/NativeVendorClosureCompleteness/verification.json'],
 'merge_base': '94fdb0bb7d964404f78698f1a36d32187fbef5c6',
 'registry_sha256': '6c39ad46a36dbea5da7a2fe50785438c78e4d6943435deeb9f25c8b83a89f96d',
 'source_tree_sha256': '1833d406ee0b8fd22ddde5fc11c56555cece298a89c853a237e8d142dff0c4bd',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}
CONTEXT_BINDINGS[('ce36d081720e92d389cb1f49121bef011ff8c33f', '7b16b676a887cc04a4eef76baf61eee4e063b07e')] = {'ahead_by': 1,
 'behind_by': 0,
 'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...7b16b676a887cc04a4eef76baf61eee4e063b07e',
 'complete_changed_paths': ['docs/FILE_INDEX.md',
                            'docs/FORMALIZATION_BACKLOG.md',
                            'docs/catalog/files.csv',
                            'docs/catalog/sources.json',
                            'docs/catalog/summary.json',
                            'reports/research/NativeCNFClauseCompleteness/README.md',
                            'reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json',
                            'reports/research/NativeCNFClauseCompleteness/verification.json'],
 'merge_base': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
 'registry_sha256': 'bc75b756fdd8b2f61732e3fea72d28ee956e5856e5d88e0c5d12d28bac97f496',
 'source_tree_sha256': 'bcbd9ca4f8f172582ca541860f2837ec6f3d073d33a8aba0edc30be8d7a4cf19',
 'status': 'ahead',
 'total_commits': 1,
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 8f retained gate; no verifier or acceptance-rule change.
PINNED_METADATA_REPORTS.update({'8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7': {'current_scoped_inputs_fingerprint_sha256': '19bdea91b2af53f7f796f371868290a54069cd6ac523fe4ffd6ce02695b545be',
                                              'current_scoped_registry_sha256': '153bf5f9f0384545fcb90a0ca0cc9745a108e02e474d704a9bc6838917e33026',
                                              'lean_tree': 'e2e539788652d58d31589d74fc3dd8c8fd17ef0e',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '0917dc08877b51075682104beba7dcd12ceeb643',
                                              'report_sha256': '928732837e3ca9753e876aed8df9b3c3d9d3c8855d000b0bf2aaa97f43a2937e',
                                              'reported_inputs_fingerprint_sha256': '5b8e6de77f797de30e1cc6487ee6f0f87bea9c1e1680abf871c1f9abdf8dfc3f',
                                              'reported_registry_sha256': '90094786c2e3ef68ff0a1af0ff65e10a4d5b0bd0f762600792a693499c88dd1b',
                                              'reported_source_tree_sha256': '1b1302cd662622d85036235873e827affd278707752cbfe5900fafe90d28ef2e'}})
PINNED_METADATA_BASE_CONTEXTS[('ce36d081720e92d389cb1f49121bef011ff8c33f', '0917dc08877b51075682104beba7dcd12ceeb643')] = {'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
 'base_input_count': 7126,
 'base_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'base_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'changed_inputs': {'lean/registry.d/PeriodicCapGluing.json': {'base_blob': '3c07111f4ead9d427730d39230cbc4201634cff7',
                                                               'source_blob': 'c2dbde992f90257d5d8eb4112e3ae3313dbee084'}},
 'git_comparison': {'ahead_by': 11,
                    'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
                    'behind_by': 0,
                    'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...0917dc08877b51075682104beba7dcd12ceeb643',
                    'complete_changed_paths': ['.github/actions/verify-archive/action.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form-n.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form.yml',
                                               '.github/workflows/research-41ada-actual196-boolean-certificate.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-states.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-twenty-one.yml',
                                               '.github/workflows/research-41ada-actual196-native-samples.yml',
                                               '.github/workflows/research-41ada-actual196-native-suffix-core.yml',
                                               '.github/workflows/research-41ada-actual196-observations.yml',
                                               '.github/workflows/research-41ada-actual196-positive-samples.yml',
                                               '.github/workflows/research-41ada-actual196-query-assignments.yml',
                                               '.github/workflows/research-41ada-actual196-universal-constraint.yml',
                                               '.github/workflows/research-41ada-canonical-certificate-completeness.yml',
                                               '.github/workflows/research-41ada-native-cnf-clause-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-closure-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-safety-completeness.yml',
                                               '.github/workflows/research-41ada-native-vendor-closure-completeness.yml',
                                               '.github/workflows/research-4363-outer-joint53-61.yml',
                                               '.github/workflows/research-4363-outer-second53-57.yml',
                                               '.github/workflows/research-4363-outer-third49.yml',
                                               '.github/workflows/research-4363-outer-third51.yml',
                                               '.github/workflows/research-4363-t240-acceptance.yml',
                                               '.github/workflows/research-4363-t240-charge-quotient.yml',
                                               '.github/workflows/research-4363-t240-fifth-domains.yml',
                                               '.github/workflows/research-4363-t240-fifth-physical.yml',
                                               '.github/workflows/research-4363-t240-fifth-rank.yml',
                                               '.github/workflows/research-4363-t240-fourth-column.yml',
                                               '.github/workflows/research-4363-t240-inner-publication.yml',
                                               '.github/workflows/research-4363-t240-paired-domains.yml',
                                               '.github/workflows/research-4363-t240-scalar-suffix.yml',
                                               '.github/workflows/research-4363-t72-publication.yml',
                                               '.github/workflows/research-4363-w20-gauge-publication.yml',
                                               '.github/workflows/research-4363-w20-mass-publication.yml',
                                               '.github/workflows/research-4363-w20-phase-mass.yml',
                                               '.github/workflows/verify-archives.yml',
                                               '.github/workflows/verify.yml',
                                               'AGENTS.md',
                                               'README.md',
                                               'docs/ARCHIVE_VERIFICATION.md',
                                               'docs/CURRENT_STATE.md',
                                               'docs/FILE_INDEX.md',
                                               'docs/FORMALIZATION_BACKLOG.md',
                                               'docs/GITHUB_REFERENCE_AUDIT.json',
                                               'docs/MAINTENANCE.md',
                                               'docs/PRESERVATION.md',
                                               'docs/RESEARCH_GUIDE.md',
                                               'docs/VERIFICATION.md',
                                               'docs/audit/active_full_92af_verification.json',
                                               'docs/audit/checkpoint_audit.json',
                                               'docs/audit/checkpoint_inventory.tsv',
                                               'docs/audit/concurrent_publication_binding.json',
                                               'docs/audit/concurrent_publication_sources.json',
                                               'docs/audit/current_head_extension_binding.json',
                                               'docs/audit/current_head_extension_sources.json',
                                               'docs/audit/end_head_intake_binding.json',
                                               'docs/audit/end_head_intake_sources.json',
                                               'docs/audit/external_links.tsv',
                                               'docs/audit/final_concurrent_intake_binding.json',
                                               'docs/audit/final_concurrent_intake_sources.json',
                                               'docs/audit/final_intake_binding.json',
                                               'docs/audit/final_intake_sources.json',
                                               'docs/audit/frozen_source_map.tsv',
                                               'docs/audit/head_reconciliation_binding.json',
                                               'docs/audit/head_reconciliation_sources.json',
                                               'docs/audit/latest_publication_binding.json',
                                               'docs/audit/latest_publication_sources.json',
                                               'docs/audit/maintenance_intake_binding.json',
                                               'docs/audit/maintenance_intake_sources.json',
                                               'docs/audit/post_review_intake.json',
                                               'docs/audit/post_review_proof_binding.json',
                                               'docs/audit/preservation_changes.json',
                                               'docs/audit/publication_current_binding.json',
                                               'docs/audit/publication_current_sources.json',
                                               'docs/audit/publication_tail_binding.json',
                                               'docs/audit/publication_tail_sources.json',
                                               'docs/audit/reference_audit.json',
                                               'docs/catalog/coverage_annotations.json',
                                               'docs/catalog/files.csv',
                                               'docs/catalog/projects.json',
                                               'docs/catalog/sources.json',
                                               'docs/catalog/summary.json',
                                               'docs/verification_evidence.json',
                                               'reports/W20ScalarT240OuterJoint53To61.md',
                                               'reports/W20ScalarT240OuterThird49.md',
                                               'reports/research/Actual196PositiveSampleProvenance/README.md',
                                               'reports/research/Actual196TwentyOneQueryAssignments/README.md',
                                               'reports/research/F86CapStructuralRepair2/verification.json',
                                               'reports/research/NativeCNFClauseCompleteness/README.md',
                                               'reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json',
                                               'reports/research/NativeCNFClauseCompleteness/verification.json',
                                               'reports/research/PeriodicCapReturn/verification.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0001.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0002.json',
                                               'research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md',
                                               'research/checkpoints/f86-cap-structural-repair2-20261224/control.py',
                                               'research/checkpoints/f86-periodic-return-20261224/README.md',
                                               'research/checkpoints/f86-root-pair-two-20261224/README.md',
                                               'results/PeriodicCapReturn.md',
                                               'results/UniformLeftRootPairTwo.md',
                                               'tools/archive_k7c003_diagnostic.py',
                                               'tools/archive_serial_profile.py',
                                               'tools/audit_checkpoints.py',
                                               'tools/test_archive_serial_action.py',
                                               'tools/test_archive_serial_profile.py',
                                               'tools/test_audit_checkpoints.py'],
                    'merge_base': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'status': 'ahead',
                    'total_commits': 11},
 'kind': 'pinned-complete-input-map-prose-only',
 'note': 'The raw previous report and original changed-mode base have identical complete '
         'mathematical input maps and canonical verifier/helper bytes. Organization tools differ '
         'and remain listed; no documentation-only shortcut is claimed. The separately validated '
         'current scope differs only by the exact approved PeriodicCapGluing prose string.',
 'registry_sha256': 'bc75b756fdd8b2f61732e3fea72d28ee956e5856e5d88e0c5d12d28bac97f496',
 'reported_source_input_count': 7126,
 'reported_source_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'reported_source_to_base_changes': {},
 'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
 'source_input_count': 7126,
 'source_input_scope': 'validated-current-scoped-metadata',
 'source_inputs_fingerprint_sha256': 'f7705999e2df66d11c5c78eeefe85c01165065dabe713f2f4a63d843d9f2f0e2',
 'source_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'source_tree_sha256': 'bcbd9ca4f8f172582ca541860f2837ec6f3d073d33a8aba0edc30be8d7a4cf19',
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact 8f retained gate; no verifier or acceptance-rule change.
RETAINED_8F_DEFAULT_EXTENSIONS = ('docs/audit/history/extension_56820e9_report.json',
 'reports/research/PeriodicCapReturn/verification.json',
 'reports/research/W20ScalarT240OuterThird49/integration-verification.json',
 'reports/research/Actual196PositiveSampleProvenance/verification.json',
 'reports/research/Actual196TwentyOneQueryAssignments/verification.json',
 'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
 'reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json',
 'reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json',
 'reports/research/Actual196NativeSuffixCore/verification.json',
 'docs/audit/history/structural_cap_696a4dd_report.json',
 'reports/research/NativeVendorClosureCompleteness/verification.json',
 'reports/research/NativeCNFClauseCompleteness/verification.json',
 'reports/research/PeriodicCapRightExterior/verification.json')
PINNED_METADATA_REPORTS.update({'9ff57c54751da220f1d2b1bac9e7774ccca7d0e6': {'current_scoped_inputs_fingerprint_sha256': '62b4493d885d7bd8b58b49afc8fa1fe7c03635fef9bfa3bbb6dabfc9882fd38b',
                                              'current_scoped_registry_sha256': 'c1145aacdb6188503e60f71ee8545aecf51eb89e7e24537b6b7c78485167132d',
                                              'lean_tree': 'f524dea4ff8391c8b6bf9ba90a51741c7071263c',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '0917dc08877b51075682104beba7dcd12ceeb643',
                                              'report_sha256': '674c8e03ae0a3ede6a00875e81141b6c23baeb92614e62768f4f9e9092f00549',
                                              'reported_inputs_fingerprint_sha256': 'bd22aa913964fb25b6760d1d7b392b06048aaf17b4afa886445d03873eabc9b4',
                                              'reported_registry_sha256': '8ecab43e32cd944768cddbd4d21b063e6cce1290c60078a241db5efdf716cfb5',
                                              'reported_source_tree_sha256': 'e6fb89decfe74a0eb2f6cee2000db08ca8d77cdd7fad087e49078d05280e81f5'}})
PINNED_METADATA_BASE_CONTEXTS[('ce36d081720e92d389cb1f49121bef011ff8c33f', '0917dc08877b51075682104beba7dcd12ceeb643')] = {'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
 'base_input_count': 7126,
 'base_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'base_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'changed_inputs': {'lean/registry.d/PeriodicCapGluing.json': {'base_blob': '3c07111f4ead9d427730d39230cbc4201634cff7',
                                                               'source_blob': 'c2dbde992f90257d5d8eb4112e3ae3313dbee084'}},
 'git_comparison': {'ahead_by': 11,
                    'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
                    'behind_by': 0,
                    'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...0917dc08877b51075682104beba7dcd12ceeb643',
                    'complete_changed_paths': ['.github/actions/verify-archive/action.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form-n.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form.yml',
                                               '.github/workflows/research-41ada-actual196-boolean-certificate.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-states.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-twenty-one.yml',
                                               '.github/workflows/research-41ada-actual196-native-samples.yml',
                                               '.github/workflows/research-41ada-actual196-native-suffix-core.yml',
                                               '.github/workflows/research-41ada-actual196-observations.yml',
                                               '.github/workflows/research-41ada-actual196-positive-samples.yml',
                                               '.github/workflows/research-41ada-actual196-query-assignments.yml',
                                               '.github/workflows/research-41ada-actual196-universal-constraint.yml',
                                               '.github/workflows/research-41ada-canonical-certificate-completeness.yml',
                                               '.github/workflows/research-41ada-native-cnf-clause-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-closure-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-safety-completeness.yml',
                                               '.github/workflows/research-41ada-native-vendor-closure-completeness.yml',
                                               '.github/workflows/research-4363-outer-joint53-61.yml',
                                               '.github/workflows/research-4363-outer-second53-57.yml',
                                               '.github/workflows/research-4363-outer-third49.yml',
                                               '.github/workflows/research-4363-outer-third51.yml',
                                               '.github/workflows/research-4363-t240-acceptance.yml',
                                               '.github/workflows/research-4363-t240-charge-quotient.yml',
                                               '.github/workflows/research-4363-t240-fifth-domains.yml',
                                               '.github/workflows/research-4363-t240-fifth-physical.yml',
                                               '.github/workflows/research-4363-t240-fifth-rank.yml',
                                               '.github/workflows/research-4363-t240-fourth-column.yml',
                                               '.github/workflows/research-4363-t240-inner-publication.yml',
                                               '.github/workflows/research-4363-t240-paired-domains.yml',
                                               '.github/workflows/research-4363-t240-scalar-suffix.yml',
                                               '.github/workflows/research-4363-t72-publication.yml',
                                               '.github/workflows/research-4363-w20-gauge-publication.yml',
                                               '.github/workflows/research-4363-w20-mass-publication.yml',
                                               '.github/workflows/research-4363-w20-phase-mass.yml',
                                               '.github/workflows/verify-archives.yml',
                                               '.github/workflows/verify.yml',
                                               'AGENTS.md',
                                               'README.md',
                                               'docs/ARCHIVE_VERIFICATION.md',
                                               'docs/CURRENT_STATE.md',
                                               'docs/FILE_INDEX.md',
                                               'docs/FORMALIZATION_BACKLOG.md',
                                               'docs/GITHUB_REFERENCE_AUDIT.json',
                                               'docs/MAINTENANCE.md',
                                               'docs/PRESERVATION.md',
                                               'docs/RESEARCH_GUIDE.md',
                                               'docs/VERIFICATION.md',
                                               'docs/audit/active_full_92af_verification.json',
                                               'docs/audit/checkpoint_audit.json',
                                               'docs/audit/checkpoint_inventory.tsv',
                                               'docs/audit/concurrent_publication_binding.json',
                                               'docs/audit/concurrent_publication_sources.json',
                                               'docs/audit/current_head_extension_binding.json',
                                               'docs/audit/current_head_extension_sources.json',
                                               'docs/audit/end_head_intake_binding.json',
                                               'docs/audit/end_head_intake_sources.json',
                                               'docs/audit/external_links.tsv',
                                               'docs/audit/final_concurrent_intake_binding.json',
                                               'docs/audit/final_concurrent_intake_sources.json',
                                               'docs/audit/final_intake_binding.json',
                                               'docs/audit/final_intake_sources.json',
                                               'docs/audit/frozen_source_map.tsv',
                                               'docs/audit/head_reconciliation_binding.json',
                                               'docs/audit/head_reconciliation_sources.json',
                                               'docs/audit/latest_publication_binding.json',
                                               'docs/audit/latest_publication_sources.json',
                                               'docs/audit/maintenance_intake_binding.json',
                                               'docs/audit/maintenance_intake_sources.json',
                                               'docs/audit/post_review_intake.json',
                                               'docs/audit/post_review_proof_binding.json',
                                               'docs/audit/preservation_changes.json',
                                               'docs/audit/publication_current_binding.json',
                                               'docs/audit/publication_current_sources.json',
                                               'docs/audit/publication_tail_binding.json',
                                               'docs/audit/publication_tail_sources.json',
                                               'docs/audit/reference_audit.json',
                                               'docs/catalog/coverage_annotations.json',
                                               'docs/catalog/files.csv',
                                               'docs/catalog/projects.json',
                                               'docs/catalog/sources.json',
                                               'docs/catalog/summary.json',
                                               'docs/verification_evidence.json',
                                               'reports/W20ScalarT240OuterJoint53To61.md',
                                               'reports/W20ScalarT240OuterThird49.md',
                                               'reports/research/Actual196PositiveSampleProvenance/README.md',
                                               'reports/research/Actual196TwentyOneQueryAssignments/README.md',
                                               'reports/research/F86CapStructuralRepair2/verification.json',
                                               'reports/research/NativeCNFClauseCompleteness/README.md',
                                               'reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json',
                                               'reports/research/NativeCNFClauseCompleteness/verification.json',
                                               'reports/research/PeriodicCapReturn/verification.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0001.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0002.json',
                                               'research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md',
                                               'research/checkpoints/f86-cap-structural-repair2-20261224/control.py',
                                               'research/checkpoints/f86-periodic-return-20261224/README.md',
                                               'research/checkpoints/f86-root-pair-two-20261224/README.md',
                                               'results/PeriodicCapReturn.md',
                                               'results/UniformLeftRootPairTwo.md',
                                               'tools/archive_k7c003_diagnostic.py',
                                               'tools/archive_serial_profile.py',
                                               'tools/audit_checkpoints.py',
                                               'tools/test_archive_serial_action.py',
                                               'tools/test_archive_serial_profile.py',
                                               'tools/test_audit_checkpoints.py'],
                    'merge_base': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'status': 'ahead',
                    'total_commits': 11},
 'kind': 'pinned-complete-input-map-prose-only',
 'note': 'The raw previous report and original changed-mode base have identical complete '
         'mathematical input maps and canonical verifier/helper bytes. Organization tools differ '
         'and remain listed; no documentation-only shortcut is claimed. The separately validated '
         'current scope differs only by the exact approved PeriodicCapGluing prose string.',
 'registry_sha256': 'bc75b756fdd8b2f61732e3fea72d28ee956e5856e5d88e0c5d12d28bac97f496',
 'reported_source_input_count': 7126,
 'reported_source_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'reported_source_to_base_changes': {},
 'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
 'source_input_count': 7126,
 'source_input_scope': 'validated-current-scoped-metadata',
 'source_inputs_fingerprint_sha256': 'f7705999e2df66d11c5c78eeefe85c01165065dabe713f2f4a63d843d9f2f0e2',
 'source_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'source_tree_sha256': 'bcbd9ca4f8f172582ca541860f2837ec6f3d073d33a8aba0edc30be8d7a4cf19',
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact f53 retained gates; no verifier or acceptance-rule change.
RETAINED_9FF_DEFAULT_EXTENSIONS = ('docs/audit/history/extension_56820e9_report.json',
 'reports/research/PeriodicCapReturn/verification.json',
 'reports/research/W20ScalarT240OuterThird49/integration-verification.json',
 'reports/research/Actual196PositiveSampleProvenance/verification.json',
 'reports/research/Actual196TwentyOneQueryAssignments/verification.json',
 'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
 'reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json',
 'reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json',
 'reports/research/Actual196NativeSuffixCore/verification.json',
 'docs/audit/history/structural_cap_696a4dd_report.json',
 'reports/research/NativeVendorClosureCompleteness/verification.json',
 'reports/research/NativeCNFClauseCompleteness/verification.json',
 'reports/research/PeriodicCapRightRootEight/verification.json')
PINNED_METADATA_REPORTS.update({'2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df': {'current_scoped_inputs_fingerprint_sha256': '3e478bdc0063e4be569ec7e02fde50ea4338bf2074bf53335c512fcdc2f0842f',
                                              'current_scoped_registry_sha256': '9e03b68506b9850a2eac60ede8baccaff4236e12c52a2df59d3c23abc4c592a7',
                                              'lean_tree': '18953d8c8ae5a972dc13c68f96f08524a72f78a8',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '0917dc08877b51075682104beba7dcd12ceeb643',
                                              'report_sha256': 'c3f15fdfcf56f9ce097116e68b424bc4ebff0800fdb842a59e119e774395026f',
                                              'reported_inputs_fingerprint_sha256': '2e5ac85104fd430803d61a0276c54e29f517b0befaa007c63a309e704fc393eb',
                                              'reported_registry_sha256': '6738796c4b2ca10b6e6ab90e0868a731a578000bb6fe11de3373d349455d4ffc',
                                              'reported_source_tree_sha256': 'aad85eedf38c90cac0b9cc5c764e80eeeae81f1865663e5c2c73bde99d20de51'},
 '5edea033ad98afa524aae8eb06ec28d995153e7c': {'current_scoped_inputs_fingerprint_sha256': 'e150e2026cef485069ba723bbcaca9e3ed049c8fbd4af62b353a834af6c46a3f',
                                              'current_scoped_registry_sha256': '417cfd830e46c8dc2b2cf865df0472d8101ca8be1f4c26080a90b0daf0b6ab0d',
                                              'lean_tree': '5cd3893a6535a6a083e0f3d71e677fa714df4f9f',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '2ee6b4d1b7ec8ffbffb0cf2fc3ac3ae9f6bae1df',
                                              'report_sha256': '6b22459d44ca710e226218823c89e209e04431bebb00b16cfeb98e954ee1b082',
                                              'reported_inputs_fingerprint_sha256': '85a16a432925851c08842ed1a511f17c80618df93f282f61e162b24cf9f3f016',
                                              'reported_registry_sha256': '588e3560904489dd4d1afaa22bc398b19c90f435efde1e90f9bb4b1dddb16caa',
                                              'reported_source_tree_sha256': '86395067dd9515eda549c0e121eced28dcdf897db58e0d7e6ea66465621f746a'}})
PINNED_METADATA_BASE_CONTEXTS[('ce36d081720e92d389cb1f49121bef011ff8c33f', '0917dc08877b51075682104beba7dcd12ceeb643')] = {'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
 'base_input_count': 7126,
 'base_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'base_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'changed_inputs': {'lean/registry.d/PeriodicCapGluing.json': {'base_blob': '3c07111f4ead9d427730d39230cbc4201634cff7',
                                                               'source_blob': 'c2dbde992f90257d5d8eb4112e3ae3313dbee084'}},
 'git_comparison': {'ahead_by': 11,
                    'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
                    'behind_by': 0,
                    'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...0917dc08877b51075682104beba7dcd12ceeb643',
                    'complete_changed_paths': ['.github/actions/verify-archive/action.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form-n.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form.yml',
                                               '.github/workflows/research-41ada-actual196-boolean-certificate.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-states.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-twenty-one.yml',
                                               '.github/workflows/research-41ada-actual196-native-samples.yml',
                                               '.github/workflows/research-41ada-actual196-native-suffix-core.yml',
                                               '.github/workflows/research-41ada-actual196-observations.yml',
                                               '.github/workflows/research-41ada-actual196-positive-samples.yml',
                                               '.github/workflows/research-41ada-actual196-query-assignments.yml',
                                               '.github/workflows/research-41ada-actual196-universal-constraint.yml',
                                               '.github/workflows/research-41ada-canonical-certificate-completeness.yml',
                                               '.github/workflows/research-41ada-native-cnf-clause-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-closure-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-safety-completeness.yml',
                                               '.github/workflows/research-41ada-native-vendor-closure-completeness.yml',
                                               '.github/workflows/research-4363-outer-joint53-61.yml',
                                               '.github/workflows/research-4363-outer-second53-57.yml',
                                               '.github/workflows/research-4363-outer-third49.yml',
                                               '.github/workflows/research-4363-outer-third51.yml',
                                               '.github/workflows/research-4363-t240-acceptance.yml',
                                               '.github/workflows/research-4363-t240-charge-quotient.yml',
                                               '.github/workflows/research-4363-t240-fifth-domains.yml',
                                               '.github/workflows/research-4363-t240-fifth-physical.yml',
                                               '.github/workflows/research-4363-t240-fifth-rank.yml',
                                               '.github/workflows/research-4363-t240-fourth-column.yml',
                                               '.github/workflows/research-4363-t240-inner-publication.yml',
                                               '.github/workflows/research-4363-t240-paired-domains.yml',
                                               '.github/workflows/research-4363-t240-scalar-suffix.yml',
                                               '.github/workflows/research-4363-t72-publication.yml',
                                               '.github/workflows/research-4363-w20-gauge-publication.yml',
                                               '.github/workflows/research-4363-w20-mass-publication.yml',
                                               '.github/workflows/research-4363-w20-phase-mass.yml',
                                               '.github/workflows/verify-archives.yml',
                                               '.github/workflows/verify.yml',
                                               'AGENTS.md',
                                               'README.md',
                                               'docs/ARCHIVE_VERIFICATION.md',
                                               'docs/CURRENT_STATE.md',
                                               'docs/FILE_INDEX.md',
                                               'docs/FORMALIZATION_BACKLOG.md',
                                               'docs/GITHUB_REFERENCE_AUDIT.json',
                                               'docs/MAINTENANCE.md',
                                               'docs/PRESERVATION.md',
                                               'docs/RESEARCH_GUIDE.md',
                                               'docs/VERIFICATION.md',
                                               'docs/audit/active_full_92af_verification.json',
                                               'docs/audit/checkpoint_audit.json',
                                               'docs/audit/checkpoint_inventory.tsv',
                                               'docs/audit/concurrent_publication_binding.json',
                                               'docs/audit/concurrent_publication_sources.json',
                                               'docs/audit/current_head_extension_binding.json',
                                               'docs/audit/current_head_extension_sources.json',
                                               'docs/audit/end_head_intake_binding.json',
                                               'docs/audit/end_head_intake_sources.json',
                                               'docs/audit/external_links.tsv',
                                               'docs/audit/final_concurrent_intake_binding.json',
                                               'docs/audit/final_concurrent_intake_sources.json',
                                               'docs/audit/final_intake_binding.json',
                                               'docs/audit/final_intake_sources.json',
                                               'docs/audit/frozen_source_map.tsv',
                                               'docs/audit/head_reconciliation_binding.json',
                                               'docs/audit/head_reconciliation_sources.json',
                                               'docs/audit/latest_publication_binding.json',
                                               'docs/audit/latest_publication_sources.json',
                                               'docs/audit/maintenance_intake_binding.json',
                                               'docs/audit/maintenance_intake_sources.json',
                                               'docs/audit/post_review_intake.json',
                                               'docs/audit/post_review_proof_binding.json',
                                               'docs/audit/preservation_changes.json',
                                               'docs/audit/publication_current_binding.json',
                                               'docs/audit/publication_current_sources.json',
                                               'docs/audit/publication_tail_binding.json',
                                               'docs/audit/publication_tail_sources.json',
                                               'docs/audit/reference_audit.json',
                                               'docs/catalog/coverage_annotations.json',
                                               'docs/catalog/files.csv',
                                               'docs/catalog/projects.json',
                                               'docs/catalog/sources.json',
                                               'docs/catalog/summary.json',
                                               'docs/verification_evidence.json',
                                               'reports/W20ScalarT240OuterJoint53To61.md',
                                               'reports/W20ScalarT240OuterThird49.md',
                                               'reports/research/Actual196PositiveSampleProvenance/README.md',
                                               'reports/research/Actual196TwentyOneQueryAssignments/README.md',
                                               'reports/research/F86CapStructuralRepair2/verification.json',
                                               'reports/research/NativeCNFClauseCompleteness/README.md',
                                               'reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json',
                                               'reports/research/NativeCNFClauseCompleteness/verification.json',
                                               'reports/research/PeriodicCapReturn/verification.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0001.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0002.json',
                                               'research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md',
                                               'research/checkpoints/f86-cap-structural-repair2-20261224/control.py',
                                               'research/checkpoints/f86-periodic-return-20261224/README.md',
                                               'research/checkpoints/f86-root-pair-two-20261224/README.md',
                                               'results/PeriodicCapReturn.md',
                                               'results/UniformLeftRootPairTwo.md',
                                               'tools/archive_k7c003_diagnostic.py',
                                               'tools/archive_serial_profile.py',
                                               'tools/audit_checkpoints.py',
                                               'tools/test_archive_serial_action.py',
                                               'tools/test_archive_serial_profile.py',
                                               'tools/test_audit_checkpoints.py'],
                    'merge_base': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'status': 'ahead',
                    'total_commits': 11},
 'kind': 'pinned-complete-input-map-prose-only',
 'note': 'The raw previous report and original changed-mode base have identical complete '
         'mathematical input maps and canonical verifier/helper bytes. Organization tools differ '
         'and remain listed; no documentation-only shortcut is claimed. The separately validated '
         'current scope differs only by the exact approved PeriodicCapGluing prose string.',
 'registry_sha256': 'bc75b756fdd8b2f61732e3fea72d28ee956e5856e5d88e0c5d12d28bac97f496',
 'reported_source_input_count': 7126,
 'reported_source_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'reported_source_to_base_changes': {},
 'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
 'source_input_count': 7126,
 'source_input_scope': 'validated-current-scoped-metadata',
 'source_inputs_fingerprint_sha256': 'f7705999e2df66d11c5c78eeefe85c01165065dabe713f2f4a63d843d9f2f0e2',
 'source_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'source_tree_sha256': 'bcbd9ca4f8f172582ca541860f2837ec6f3d073d33a8aba0edc30be8d7a4cf19',
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

# Exact e879 retained gate; no verifier or acceptance-rule change.
RETAINED_F53_DEFAULT_EXTENSIONS = ('docs/audit/history/extension_56820e9_report.json',
 'reports/research/PeriodicCapReturn/verification.json',
 'reports/research/W20ScalarT240OuterThird49/integration-verification.json',
 'reports/research/Actual196PositiveSampleProvenance/verification.json',
 'reports/research/Actual196TwentyOneQueryAssignments/verification.json',
 'reports/research/W20ScalarT240FifthDomains/publication-verification.json',
 'reports/research/W20ScalarT240OuterSecondDomains/integration-verification.json',
 'reports/research/W20ScalarT240OuterJoint53To61/integration-verification.json',
 'reports/research/Actual196NativeSuffixCore/verification.json',
 'docs/audit/history/structural_cap_696a4dd_report.json',
 'reports/research/NativeVendorClosureCompleteness/verification.json',
 'reports/research/NativeCNFClauseCompleteness/verification.json',
 'reports/research/PeriodicCapRightRootSixteen/verification.json',
 'reports/research/Actual196DFAStatePadding/verification.json')
PINNED_METADATA_REPORTS.update({'e879d8e8ca113534f8f0ad56649d1719d42c3b74': {'current_scoped_inputs_fingerprint_sha256': 'b33ecd0a748fdc5e279e934ec5b2a56c2971f0a89d7e4553ef7b70aa5118acf3',
                                              'current_scoped_registry_sha256': '213cfce359f2a4559ebe00112933d72f49b4d4dc1ce4b2e056aec7c8fd5de2c9',
                                              'lean_tree': '52f77877ae690f020a370f2d237831e6c5c2d1cb',
                                              'patches': ['PeriodicCapGluing'],
                                              'report_base': '0917dc08877b51075682104beba7dcd12ceeb643',
                                              'report_sha256': 'e832a440e5f60689edb8e68bba712089e6321a76749f47416e39cf7f838ca873',
                                              'reported_inputs_fingerprint_sha256': '4df21b205b34d52f127a7796a5ab90f0ddf662c06d02a615c26cd0ecee69e642',
                                              'reported_registry_sha256': 'c878a172b5fefa7510e0db5883c172c7eb40f233f799b26e931bb23125cdcbcb',
                                              'reported_source_tree_sha256': '2e517058f4df8135654c83e25e30fe466026bc499739290eae8f7f2abdd3f10f'}})
PINNED_METADATA_BASE_CONTEXTS[('ce36d081720e92d389cb1f49121bef011ff8c33f', '0917dc08877b51075682104beba7dcd12ceeb643')] = {'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
 'base_input_count': 7126,
 'base_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'base_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'changed_inputs': {'lean/registry.d/PeriodicCapGluing.json': {'base_blob': '3c07111f4ead9d427730d39230cbc4201634cff7',
                                                               'source_blob': 'c2dbde992f90257d5d8eb4112e3ae3313dbee084'}},
 'git_comparison': {'ahead_by': 11,
                    'base_commit': '0917dc08877b51075682104beba7dcd12ceeb643',
                    'behind_by': 0,
                    'comparison_url': 'https://api.github.com/repos/taco-jpg/p196-algorithm/compare/ce36d081720e92d389cb1f49121bef011ff8c33f...0917dc08877b51075682104beba7dcd12ceeb643',
                    'complete_changed_paths': ['.github/actions/verify-archive/action.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form-n.yml',
                                               '.github/workflows/research-41ada-actual196-anchor-normal-form.yml',
                                               '.github/workflows/research-41ada-actual196-boolean-certificate.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-states.yml',
                                               '.github/workflows/research-41ada-actual196-minimum-twenty-one.yml',
                                               '.github/workflows/research-41ada-actual196-native-samples.yml',
                                               '.github/workflows/research-41ada-actual196-native-suffix-core.yml',
                                               '.github/workflows/research-41ada-actual196-observations.yml',
                                               '.github/workflows/research-41ada-actual196-positive-samples.yml',
                                               '.github/workflows/research-41ada-actual196-query-assignments.yml',
                                               '.github/workflows/research-41ada-actual196-universal-constraint.yml',
                                               '.github/workflows/research-41ada-canonical-certificate-completeness.yml',
                                               '.github/workflows/research-41ada-native-cnf-clause-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-closure-completeness.yml',
                                               '.github/workflows/research-41ada-native-encoding-safety-completeness.yml',
                                               '.github/workflows/research-41ada-native-vendor-closure-completeness.yml',
                                               '.github/workflows/research-4363-outer-joint53-61.yml',
                                               '.github/workflows/research-4363-outer-second53-57.yml',
                                               '.github/workflows/research-4363-outer-third49.yml',
                                               '.github/workflows/research-4363-outer-third51.yml',
                                               '.github/workflows/research-4363-t240-acceptance.yml',
                                               '.github/workflows/research-4363-t240-charge-quotient.yml',
                                               '.github/workflows/research-4363-t240-fifth-domains.yml',
                                               '.github/workflows/research-4363-t240-fifth-physical.yml',
                                               '.github/workflows/research-4363-t240-fifth-rank.yml',
                                               '.github/workflows/research-4363-t240-fourth-column.yml',
                                               '.github/workflows/research-4363-t240-inner-publication.yml',
                                               '.github/workflows/research-4363-t240-paired-domains.yml',
                                               '.github/workflows/research-4363-t240-scalar-suffix.yml',
                                               '.github/workflows/research-4363-t72-publication.yml',
                                               '.github/workflows/research-4363-w20-gauge-publication.yml',
                                               '.github/workflows/research-4363-w20-mass-publication.yml',
                                               '.github/workflows/research-4363-w20-phase-mass.yml',
                                               '.github/workflows/verify-archives.yml',
                                               '.github/workflows/verify.yml',
                                               'AGENTS.md',
                                               'README.md',
                                               'docs/ARCHIVE_VERIFICATION.md',
                                               'docs/CURRENT_STATE.md',
                                               'docs/FILE_INDEX.md',
                                               'docs/FORMALIZATION_BACKLOG.md',
                                               'docs/GITHUB_REFERENCE_AUDIT.json',
                                               'docs/MAINTENANCE.md',
                                               'docs/PRESERVATION.md',
                                               'docs/RESEARCH_GUIDE.md',
                                               'docs/VERIFICATION.md',
                                               'docs/audit/active_full_92af_verification.json',
                                               'docs/audit/checkpoint_audit.json',
                                               'docs/audit/checkpoint_inventory.tsv',
                                               'docs/audit/concurrent_publication_binding.json',
                                               'docs/audit/concurrent_publication_sources.json',
                                               'docs/audit/current_head_extension_binding.json',
                                               'docs/audit/current_head_extension_sources.json',
                                               'docs/audit/end_head_intake_binding.json',
                                               'docs/audit/end_head_intake_sources.json',
                                               'docs/audit/external_links.tsv',
                                               'docs/audit/final_concurrent_intake_binding.json',
                                               'docs/audit/final_concurrent_intake_sources.json',
                                               'docs/audit/final_intake_binding.json',
                                               'docs/audit/final_intake_sources.json',
                                               'docs/audit/frozen_source_map.tsv',
                                               'docs/audit/head_reconciliation_binding.json',
                                               'docs/audit/head_reconciliation_sources.json',
                                               'docs/audit/latest_publication_binding.json',
                                               'docs/audit/latest_publication_sources.json',
                                               'docs/audit/maintenance_intake_binding.json',
                                               'docs/audit/maintenance_intake_sources.json',
                                               'docs/audit/post_review_intake.json',
                                               'docs/audit/post_review_proof_binding.json',
                                               'docs/audit/preservation_changes.json',
                                               'docs/audit/publication_current_binding.json',
                                               'docs/audit/publication_current_sources.json',
                                               'docs/audit/publication_tail_binding.json',
                                               'docs/audit/publication_tail_sources.json',
                                               'docs/audit/reference_audit.json',
                                               'docs/catalog/coverage_annotations.json',
                                               'docs/catalog/files.csv',
                                               'docs/catalog/projects.json',
                                               'docs/catalog/sources.json',
                                               'docs/catalog/summary.json',
                                               'docs/verification_evidence.json',
                                               'reports/W20ScalarT240OuterJoint53To61.md',
                                               'reports/W20ScalarT240OuterThird49.md',
                                               'reports/research/Actual196PositiveSampleProvenance/README.md',
                                               'reports/research/Actual196TwentyOneQueryAssignments/README.md',
                                               'reports/research/F86CapStructuralRepair2/verification.json',
                                               'reports/research/NativeCNFClauseCompleteness/README.md',
                                               'reports/research/NativeCNFClauseCompleteness/canonical_publication_summary.json',
                                               'reports/research/NativeCNFClauseCompleteness/verification.json',
                                               'reports/research/PeriodicCapReturn/verification.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0001.json',
                                               'reports/research/PeriodicCapReturn/verification_round_0002.json',
                                               'research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/CHECKPOINT.md',
                                               'research/checkpoints/4363-outer-third49/three-cell/EXPLANATION.md',
                                               'research/checkpoints/f86-cap-structural-repair2-20261224/control.py',
                                               'research/checkpoints/f86-periodic-return-20261224/README.md',
                                               'research/checkpoints/f86-root-pair-two-20261224/README.md',
                                               'results/PeriodicCapReturn.md',
                                               'results/UniformLeftRootPairTwo.md',
                                               'tools/archive_k7c003_diagnostic.py',
                                               'tools/archive_serial_profile.py',
                                               'tools/audit_checkpoints.py',
                                               'tools/test_archive_serial_action.py',
                                               'tools/test_archive_serial_profile.py',
                                               'tools/test_audit_checkpoints.py'],
                    'merge_base': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
                    'status': 'ahead',
                    'total_commits': 11},
 'kind': 'pinned-complete-input-map-prose-only',
 'note': 'The raw previous report and original changed-mode base have identical complete '
         'mathematical input maps and canonical verifier/helper bytes. Organization tools differ '
         'and remain listed; no documentation-only shortcut is claimed. The separately validated '
         'current scope differs only by the exact approved PeriodicCapGluing prose string.',
 'registry_sha256': 'bc75b756fdd8b2f61732e3fea72d28ee956e5856e5d88e0c5d12d28bac97f496',
 'reported_source_input_count': 7126,
 'reported_source_inputs_fingerprint_sha256': '2cb4cf887b210575395ddc4595e5bf8a5656ab6bd03b17208353a77d6df37afd',
 'reported_source_to_base_changes': {},
 'source_commit': 'ce36d081720e92d389cb1f49121bef011ff8c33f',
 'source_input_count': 7126,
 'source_input_scope': 'validated-current-scoped-metadata',
 'source_inputs_fingerprint_sha256': 'f7705999e2df66d11c5c78eeefe85c01165065dabe713f2f4a63d843d9f2f0e2',
 'source_lean_tree': '9e24e2c48347a3899a0db86e30d1438886feb91c',
 'source_tree_sha256': 'bcbd9ca4f8f172582ca541860f2837ec6f3d073d33a8aba0edc30be8d7a4cf19',
 'verification_script_sha256': '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9',
 'verification_support_sha256': {'lean_source.py': '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'}}

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--baseline", type=Path)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--extension", type=Path, action="append",
                       help="Exact checked report; repeat in chronological order, or omit to use the pinned default evidence")
    scope.add_argument("--full-baseline-only", action="store_true",
                       help="Require every current input to match one retained full report exactly; no extension is selected")
    parser.add_argument("--include-inputs", action="store_true", help="Include the exact current input map for manifest construction")
    args = parser.parse_args(argv)
    try:
        result = validate_composition(args.root, args.baseline, [] if args.full_baseline_only else args.extension, args.include_inputs)
    except (EvidenceError, OSError, KeyError, TypeError, ValueError, tarfile.TarError) as error:
        mode = "full-evidence" if args.full_baseline_only or (args.extension is None and not DEFAULT_EXTENSIONS) else "composed"
        print(json.dumps({"schema": 2, "status": "failed", "mode": mode, "errors": [str(error)]}, indent=2))
        return 1
    print(json.dumps(result, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
