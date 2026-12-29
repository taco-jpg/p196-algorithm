#!/usr/bin/env python3
"""Package admitted native evidence in a fresh isolated checkout.

This program never runs Lean, acquires provider originals, updates Git refs or
the index, or publishes a candidate. It executes pinned read-only canonical
consumers, retains their actual outputs, and leaves all publication to Root.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import signal
import stat
import subprocess
import sys
import tarfile
import time
import uuid

AUTHOR = "/root/union_lean_inputs"
SCHEMA = "p196.native-evidence-packaging.request.v1"
ACTION = "PACKAGE_ADMITTED_FRESH_CANONICAL_FULL"
# Bind these literals only from the separately authenticated final repaired source binding.
BASE_COMMIT = "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"
BASE_TREE = "cf93856c95ce7cdbc468fee77003b0610adbdadd"
FULL_MODULES = 7492
FULL_INPUTS = 8181
FULL_PROJECTS = 685
FULL_ENDPOINTS = 13362
TOOLCHAIN = "leanprover/lean4:v4.19.0"
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
STANDARD_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FULL_COVERAGE = {
    "active_modules": 7492,
    "mathematical_inputs": 8181,
    "registered_projects": 685,
    "endpoint_entries": 13362
}
FULL_SOURCE_COUNTS = {
    "tracked_files": 36503,
    "native_inputs": 8185,
    "mathematical_inputs": 8181,
    "registry_fragments": 685,
    "active_modules": 7492,
    "registered_projects": 685,
    "registered_endpoints": 13362
}
FULL_PRODUCER_MANIFEST = {"bytes": 17750, "sha256": "6c72bfc327a5c8b3105f93938a87efc231d24c25511ba748a486c9897f06ba7e", "git_blob": "2b35a79c9d46ef8d5514580dfc5fcb2d3f540f73"}
FULL_PRODUCER_CONTRACT = {"bytes": 17462, "sha256": "4cad6c16d6c133df72aedc78c6126d806e9e4f2f5ee161d1e8bcded89e9c57c0", "git_blob": "557cabf7730e2bc0fc729378cefc907801c1fb93"}
COMPILER_POLICY = {
    "schema_version": 1,
    "policy_id": "lean419-compiler-explicit-j1-v1",
    "compiler_argv_prefix": ["-j1"],
    "checker_argv_prefix": [],
    "competing_thread_options": "rejected-before-native",
    "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087",
    "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"
}
FULL_CONTROL_FILES = {"final_full_gate.py": {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"}, "prepare_runtime.py": {"bytes": 22094, "sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087"}, "compiler_policy_transition.py": {"bytes": 22363, "sha256": "846ba695e62bc19cce9df618ab0904158baab8f4a589cbd62aac59b0767f9a08"}, "test_compiler_policy_transition.py": {"bytes": 83026, "sha256": "46a3cb64739921bd10bd52449dad594c1bc26dab17a001c78a19c4d2bd0b03e4"}, "workflow.yml.in": {"bytes": 35491, "sha256": "1e18eab03806c15fe2c5ab92c86e4915e44818d2d7fe43a70a8a8d23d9691375"}, "report_validation.py": {"bytes": 31541, "sha256": "d6aab9cb12b1e9bc93b9b1744b7eac5ada3c5b4cf0c91b30d3d4dda26b83c780"}, "run_phase.py": {"bytes": 15646, "sha256": "f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429"}, "vendor/check_composed_evidence.py": {"bytes": 178720, "sha256": "ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2"}, "vendor/registry_fragments.py": {"bytes": 3107, "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"}, "literal_audit_validation.py": {"bytes": 20821, "sha256": "e4df806a36be608319c2a5478768d52f0c92c899a6f227db4c1f16f17809173e"}, "compilation_progress.py": {"bytes": 40508, "sha256": "4218e1dc0632d25f7567971fa9a95a14ef7eb90d8978ddb819a0bd19162c8968"}, "cache_metadata_preflight.py": {"bytes": 10313, "sha256": "e25bc3e705205e3cb2a95ca9acd7e08fa0346511ad5d03f451713d5ca1feb966"}}
FULL_ORIGINAL_ROLES = set(['job-started.json', 'compiler-policy-tests-phase.json', 'compiler-policy-tests-phase.log', 'compiler-policy-tests.json', 'cache-preflight.json', 'cache-preflight.log', 'cache-source-check.json', 'literal-audits-before.json', 'runtime-setup.json', 'runtime-setup.log', 'runtime/runtime-preparation.json', 'source-before-phase.json', 'source-before-phase.log', 'source-before.json', 'canonical-verification.json', 'canonical-verification.log', 'native-build-capture.json', 'native-build.stdout', 'native-build.stderr', 'fresh-incoming-full-type-audit.json', 'fresh-incoming-full-type-audit.log', 'fresh-twelve-full-type-audit.json', 'fresh-twelve-full-type-audit.log', 'fresh-fourteen-full-type-audit.json', 'fresh-fourteen-full-type-audit.log', 'one-low-full-type-audit.json', 'one-low-full-type-audit.log', 'full22-full-type-audit.json', 'full22-full-type-audit.log', 'final-report-binding.json', 'final-report-binding.log', 'final-full-gate.json', 'cache-save-phase.json', 'cache-save-phase.log', 'cache-save-guard.json', 'job-outcomes.json', 'literal-audit-originals/prior-source-after.json', 'literal-audit-originals/one-low-contract.json', 'literal-audit-originals/incoming-phase.json', 'literal-audit-originals/incoming.log', 'literal-audit-originals/twelve-phase.json', 'literal-audit-originals/twelve.log', 'literal-audit-originals/fourteen-phase.json', 'literal-audit-originals/fourteen.log', 'literal-audit-originals/independent-acceptance.json', 'literal-audit-originals/root-acceptance.json', 'provider-run', 'provider-job', 'original-zip', 'member-manifest', 'cache-metadata-request.json', 'cache-metadata-response.body', 'cache-metadata-preflight.json', 'cache-metadata-phase.json', 'cache-metadata-phase.log', 'progress-restored-cache-marker.json', 'progress-restored-census.json', 'progress-restored-p196-runtime-binding.json', 'donor/member-inventory.json', 'donor/cache-save-guard.json', 'donor/cache-source-check.json', 'donor/source-before.json', 'donor/runtime-preparation.json', 'donor/final-verification.json', 'donor/canonical-verification.json', 'donor/cache-save-phase.json', 'donor/job-outcomes.json', 'donor/final-binding.json'])
FULL_OPTIONAL_ORIGINAL_ROLE = "progress-restored-kernel-replay-ok.json"
FULL22_AUDIT = json.loads(r'''{"phase":"full22-full-type-audit","path":"reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean","mode":"100644","identity":{"bytes":2160,"git_blob":"c126d9bf80fb9d2a39ebe2ae3f42a9369eb77237","sha256":"0e98743d506727bd78e94d2ab759f9d6b5baa082e99d80f07e2e0ea08b9fdb82"},"source":{"path":"lean/P196/Orbit196/NongrowthWindows/OlderHigh/FourNongrowingNineTenElevenProfiles.lean","mode":"100644","identity":{"bytes":11297,"git_blob":"0193a4080195e35acd738fcdb4402197b0ed3db1","sha256":"286d2256444b670aed598be805b7a0f66465b892babb6ea9059d6a487514116f"}},"registry":{"path":"lean/registry.d/orbit196/nongrowth-windows/older-high/Orbit196NongrowthWindowsOlderHighFourNongrowingNineTenElevenProfiles.json","mode":"100644","identity":{"bytes":4279,"git_blob":"26dcb7b73365a41b0279c2d7b9135bc9e9db406a","sha256":"2255560a8078f76cd9ee04db9a69c3399fb592d37132f087b76a297b18647cc9"}},"dependencies":[{"path":"lean/P196/Foundations/LychrelDigitSums.lean","mode":"100644","identity":{"bytes":218869,"git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53","sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889"}}],"module":"P196.Orbit196.NongrowthWindows.OlderHigh.FourNongrowingNineTenElevenProfiles","endpoints":["P196.Direct196Nongrowth.SevenFourNextOlderProfiles.four_nongrowing_nine_ten_eleven_profiles"],"argument_counts":[22],"full_endpoint_count":1,"anonymous_examples_required":1,"axiom_queries_required":1,"allowed_axioms":["propext","Classical.choice","Quot.sound"],"warning_or_error_acceptance":false,"command":["lake","env","lean","-DwarningAsError=true","-DElab.async=false","$ROOT/reproduction/orbit196/nongrowth-windows/older-high/four-nongrowing-nine-ten-eleven-profiles/FullTypeAudit.lean"],"cwd":"$ROOT/lean","timeout_seconds":270,"shared_step_minutes":5,"conditional_scope":"The eleven implication retains its outgoing K-reflected-zero condition. No actual196 realization, global closure or inherited native/replay credit."}''')
FULL_PROGRESS_DONOR = {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb-52441574576-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "bae9e5842ea58076f1ebaaca102e8846daa67429", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "8e407dd2ce4514fe9df0475b37e1bccf9754dba3", "sha256": "c3adbb07bb6d0c43aebdd096753535b8c7618d7804933d7dc458674141d1bbab"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "f40fb712dee3ff8b85e350759257b7eb03cdff24", "sha256": "f6e9c852bd886a7e5a369346da962e2cc872d7dbe00c69dc4c2d5cc1f9174af3"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 12475, "git_blob": "69786d83986633044608948446825597988804b1", "sha256": "ace52551ebfab20b48d58641ec4f52b511e4b33e72bd888038178e693f4ebba5"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1890, "git_blob": "260552e388f2aa9b15d252b9ab7fa0c8465b68a5", "sha256": "cbc1adaf9870e820e2bcca19bbdab4970b73e27398debe6299bf7bd86599d12a"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13501130, "git_blob": "741fefc214d940e85ecf3bd9eea53390009b47c9", "sha256": "5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "6d08ca673c7c26e1820f9def638bcd099b9fbf8d", "sha256": "14c7851a6e7eeaeea4dcafb481e4bd98e27caf696555d1d186716c4231aca41a"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2636, "git_blob": "dd20cdefdb5af345adfd996a1bdd71ebd405f25a", "sha256": "3786bb65034ba48383e3f7fcfccce270784336257fa36887a1626da2a8fdae01"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 61896, "git_blob": "bd0602925dc33a2e3d0b3a486ae897f050c7bfb4", "sha256": "7ac1fd39805b59f9737ad09a5a7dcf07d4979d312aca707af1527a712e7b58d4"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 15573, "git_blob": "27176980b51c4d9e375fb1953fe2222608ace849", "sha256": "60873423b942eaa81d61ccdb732259a3cdc7c60533b92022ded29a7a6deaa99e"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "a6a4140c841c28509adc009ae8102fb934228d8f", "sha256": "ff2de66b710703f6bcb1c11e4b1c8600ed29f89e8d73a4f256c45a69f77565f7"}, "original_member": "source-before.json"}}, "job_id": "162225651832", "marker": {"bytes": 8014721, "sha256": "a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"}, "native_acceptance": False, "original_data_commit": "c25609d39aa4bbeb5cdfdb26e99921c751760eb0", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52441574576", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}
FULL_PROGRESS_PRIOR_EXECUTION = {"accepted_unchanged_count_required": 0, "cache_fallback_allowed": False, "cache_restore_allowed": True, "compilation_progress_only": True, "donor": {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-0717c72b7776a8141402c7f8aa617769134398568bb7168d0a3d9a9870e65a92-52378968694-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "ebdd86588eabbf104fcd10306562d1d2b7cc68ab", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "48aa3bee18e0f57bb4150753a83da6b2d319721f", "sha256": "38a34d45305cb9ed7b616b95b269da8e718238e3afb40f7b2ea66ee276027c5d"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "052d5dcf13ea1290de95bbd8f8a3b967101a0c47", "sha256": "09281ec6237a6e409ccee4e723cd6e390d88e2d24a81fa6542b26da62a163e06"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 2392, "git_blob": "34798d9dd749d265d6be1aa44f99e6915f08f789", "sha256": "4aa65282e5572f2e697d459a87fe7bff077658b9c2ab71d0e9b01b827f9b7693"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1889, "git_blob": "e2cf7e8da35289beff43552116e96bbf1f1e9eb1", "sha256": "f5215c155d50cede06d18e698f89dd396beef1d4f50efd299ff8536967085c59"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13497228, "git_blob": "d38e0a56d01fd92a1f72f654eff9c2daf2361bcd", "sha256": "0717c72b7776a8141402c7f8aa617769134398568bb7168d0a3d9a9870e65a92"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "8fdefe0e7e7a796762cc5f7b268cdd7366ec577c", "sha256": "11b1857978ea91ad181e11b45aa084e926eca68dc150104504789a70d94036ae"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2224, "git_blob": "a115b1a4184aeeb273701a41dd6907ea131d0aa9", "sha256": "8a7f8deda833d88d6ba1761b934824ead0ac893d2d2dfa310732732455e52df9"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 53446, "git_blob": "b0ceae8628142998ddb3beb6a953cfb0041bfca7", "sha256": "5d5bb64e0295282ba7240bd552b3760253670bc5e66bbd739dc92f678bb69bb7"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 14987, "git_blob": "178c4fb803f674626434292e6692e8d68e76cb93", "sha256": "4708af661822ffeea2347a3ba09f0dd4b7d7d6056d646ef37f2cb4c115877a5b"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "f163cc3cd7128882fa67c9cd804048fd4b075c81", "sha256": "783317d0f72c9ea2b4b9e7ebe99525f189ad146043b0998973ad5cdd8f77562a"}, "original_member": "source-before.json"}}, "job_id": "162014234564", "marker": {"bytes": 4014086, "sha256": "709d1a2f68cf3e52e72be86638d3a2250727f140c49ee880df931b2a12f068bc"}, "native_acceptance": False, "original_data_commit": "133a57c1bb1466f95dc61274253054d689a2a635", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52378968694", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}, "fresh_official_replays_required": 7492, "inherited_replay_acceptance": False, "mode": "same-policy-build-progress", "native_acceptance": False, "prior_probe_success_required": False, "schema": "p196.compiler-policy.same-policy-full-continuation.v1", "source_state_sha256": "983a344ed5845fc124c3cc2eba2bcc4fd8733035f8519b75b2cce7562646bbb0"}
FULL_PROGRESS_DONOR_MEMBER_COUNT = 58
FULL_LITERAL_ORIGINALS = {
    "literal-audit-originals/prior-source-after.json": {
        "bytes": 4334612,
        "sha256": "097c57ea0ce00b782475ff83814ab48bbc0b9fafc231cef45bae1e47b440fc89",
        "git_blob": "c5223184a63432e0b0bafdf7665f66cfc30e6ea6"
    },
    "literal-audit-originals/one-low-contract.json": {
        "bytes": 13265,
        "sha256": "07357985050b688475fca2815fdc469ac28bc3ddceb0d986c6674d161a863088",
        "git_blob": "531d4d6b207e2fe1d1e22c5e230eda876cf42249"
    },
    "literal-audit-originals/incoming-phase.json": {
        "bytes": 1942,
        "sha256": "62a541d1ee523e31f93ba0f8cf6e209809bc40eda3b987a8041baea255b73598",
        "git_blob": "ae97c09702378fc4a680e35050c418ae1485f145"
    },
    "literal-audit-originals/incoming.log": {
        "bytes": 173,
        "sha256": "3ddcc44f7e8751777d7d8a08950264333d60dc6d37e01e28cf77412ae9b3a212",
        "git_blob": "0eff03ce94a0ec5a0fa39af3292def78bdab9486"
    },
    "literal-audit-originals/twelve-phase.json": {
        "bytes": 2064,
        "sha256": "a72e0badd0e5988fd8b2a670f4ee58d67bf3d77bbdbf9da2522b490f6460394c",
        "git_blob": "7d8f17a96c44fa31cec3637105896d95441b7b2c"
    },
    "literal-audit-originals/twelve.log": {
        "bytes": 191,
        "sha256": "ca1ae86e6691cf12b716ee3917bcddb343f36862b886f29dd0a0f2e758c3a836",
        "git_blob": "0efae78fd6285ebc016016b6df2b708504c52c44"
    },
    "literal-audit-originals/fourteen-phase.json": {
        "bytes": 2069,
        "sha256": "7f93bb35e603c9f8e2545570523dda312a2a5619d8f1768341062897cb7344af",
        "git_blob": "eea2f5adbf6b943c45f591b21db6930beeba33dd"
    },
    "literal-audit-originals/fourteen.log": {
        "bytes": 202,
        "sha256": "2dceb1dea881d447e8c7a3cf23ec60e429d7c025e2bdeac8a83e1ad847b0264c",
        "git_blob": "d5bff2eb729188acd5092f83b2250a958c04927f"
    },
    "literal-audit-originals/independent-acceptance.json": {
        "bytes": 24951,
        "sha256": "7d62e0d8fd6e4a9f30127e2a6112e4ad9586da0ef469789405e9635dd7189d37",
        "git_blob": "2ff70e2c42c8af9c2120aaa532deb612b229850c"
    },
    "literal-audit-originals/root-acceptance.json": {
        "bytes": 66748,
        "sha256": "027c8ab4bc78f02bb47883880ca680e1c0f6e9af4d7d5945d719cd5ff7634527",
        "git_blob": "35e24bf63e5fbe05dd99a0378cf8b0fe44757d10"
    }
}
FULL_IDENTITY_SUPPORT = {
    "tools/verify.py": "c042ba8b675226a7cdd56c9ede7d6f6fabd2914597e2681e1854f0179054251c",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
    "tools/registry_fragments.py": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"
}
CONSUMERS = {
    "tools/check_composed_evidence.py": {"bytes": 178720, "sha256": "ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2", "git_blob": "a7a8153479ce84fbe05ee20d6d0dd693ddb132fb"},
    "tools/check_lean_evidence.py": {"bytes": 2060, "sha256": "2589efb2139855ea8a2b6347b33a2285090d15ea3feaf5b72e337ca8c953eb71", "git_blob": "a74348d5a9be9a7099499c8db907f33efbfdc0af"},
    "tools/registry_fragments.py": {"bytes": 3107, "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790", "git_blob": "cd0b524a26a276719bf060535b98af0982169029"},
}
CURRENT = {
    "docs/audit/lean_ci_verification.json": {"bytes": 294365, "sha256": "bc198b907f806f91b075a136b82bfb8dc534163d9e5548fb5eb87b5e1602ffd3", "git_blob": "f2fc19a818fd43b34e3aa65e7eadb4c50e9d0e21"},
    "docs/audit/lean_input_manifest.json": {"bytes": 732031, "sha256": "b358a824fd224e271a1ecaf987bdb3384bb93a8857b83eabd3526b025fb5b762", "git_blob": "60ae30647c8a060a6199e87a160c237b735ee0a2"},
    "docs/audit/current_composition_validation.json": {"bytes": 855229, "sha256": "1c40fa3cd269edbddaa3bd61181e690ed9f9215263af38ab2b931bab985503ca", "git_blob": "2094bf457b0d60e13f61c3cd061981c5ee762fcb"},
}
HISTORY = "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/"
BASELINE_TAR = "docs/audit/history/full_current_canonical.tar"
EXTENSION_PATH = "docs/audit/history/native_delta_one_low_three.json"
ALLOWED_BASE = set(CURRENT) | {HISTORY + Path(p).name for p in CURRENT} | {BASELINE_TAR}
ALLOWED = set(ALLOWED_BASE)
WORK_SECONDS = 1500
RETAIN_SECONDS = 120
TOTAL_SECONDS = 1800
GATE_SECONDS = 300
GIT_SECONDS = 45
MAX_JSON = 32 * 1024 * 1024
MAX_INPUT = 256 * 1024 * 1024
MAX_LOG = 32 * 1024 * 1024
MAX_FILES = 50000
MAX_SOURCE_BYTES = 16 * 1024 * 1024 * 1024
MAX_FILE_BYTES = 1024 * 1024 * 1024
START = time.monotonic()
STOP_SIGNAL = None
IN_GATE_FINALIZATION = False
RETAINING = False
REPO = OUT = None
BINDING = None
COMMANDS = []
OPERATIONS = []
INPUTS = {}
BEFORE = None
GIT_BEFORE = None
PYTHON_IDENTITY = None
PYTHON = None
EXTENSION = None



# Exact reviewed producer interface and actual source target; native results remain required.
THREE_PRODUCER_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_OUTPUT_CONTRACT = json.loads(r'''{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"}''')
THREE_PLAN_TEMPLATE = json.loads(r'''{"bytes":23636,"sha256":"aa1ed8f3bab9b5708376ed11ed1a83a597cde233b10296a0185dd7119f61b98d","git_blob":"0c1f26872d38fbb477d453ad6de232854d08f051"}''')
THREE_PLAN_FINGERPRINT = json.loads(r'''"af831f86784b44d69e445bd73c68b651a1cfb7ee7ab13977dcaf365920e69ebe"''')
THREE_SELECTION = json.loads(r'''{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"}''')
THREE_GUARD = json.loads(r'''{"bytes":50920,"sha256":"d6cacb7b1bd2431e19606f4197ddac4f371d0a4e40b65a8c88e7a200ccf58ecd","git_blob":"89c6e59b8bb8ff8f3297c43b78d6d3e61e81c7c3"}''')
THREE_SOURCE_CORRESPONDENCE = json.loads(r'''{"bytes":252944,"sha256":"5e7d68e6c6d4085b94e5671d8a1ceb51afc841a8dc16814dab427009d4c1a809","git_blob":"0a6c630ef04af5f534cbaf7984af587781a27659"}''')
THREE_STATIC_CONTROLS = json.loads(r'''{"prepare_runtime.py":{"bytes":22094,"sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","git_blob":"2e73a5e2d6cdee3783c27d627eae41cb9ade67d7"},"run_phase.py":{"bytes":15646,"sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429","git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"},"workflow.template.yml":{"bytes":12888,"sha256":"b7e5761b592e5fc3e31ec8d7e52400b86dc00df26605c8d856b6b4994fc29cad","git_blob":"d098ff649356d17953749921f28d2009b9f2af14"},"source-correspondence.json":{"bytes":252944,"sha256":"5e7d68e6c6d4085b94e5671d8a1ceb51afc841a8dc16814dab427009d4c1a809","git_blob":"0a6c630ef04af5f534cbaf7984af587781a27659"},"selection.json":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"compiler_policy_transition.py":{"bytes":2729,"sha256":"fcad4a3a9fed76c04a5ce331a8ca30661d3991376697ccd115cb659a27a941c4","git_blob":"46379980815935e76acb80694fac8c8c3d93aa0c"},"compiler_policy_primitives.py":{"bytes":20854,"sha256":"276cc27cc9b9a6ac1658827b9f0235194fe49ef69eff1f5a1e23198e4bfb236b","git_blob":"17c246162abe503c7ddb49f159ff515c532f46b1"},"test_delta_policy.py":{"bytes":9675,"sha256":"03fbf1cb61baaf353dde56e0e6013458c57c316627a527a90e6e21785cf01dd8","git_blob":"e26d5c03d326e5476984b2d51584cb54cef75528"}}''')
THREE_OWNER = json.loads(r'''{"agent":301,"task_id":"p196-final-physical-migration-union-assembly-20261225","fence":16}''')
THREE_RUNTIME_CONTRACT = json.loads(r'''{"checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","cpu_seconds_per_file":1200,"lean_commit":"6caaee842e9495688c1567e78c0e68dbb96942aa","stack_kib":65536,"toolchain":"leanprover/lean4:v4.19.0","virtual_memory_kib":8388608,"wall_seconds_per_file":1200,"compiler_policy":{"schema_version":1,"policy_id":"lean419-compiler-explicit-j1-v1","compiler_argv_prefix":["-j1"],"checker_argv_prefix":[],"competing_thread_options":"rejected-before-native","runtime_preparer_sha256":"9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087","wrapper_template_sha256":"318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}}''')
THREE_POLICY_EXECUTION = json.loads(r'''{"schema":"p196.compiler-policy.fresh-delta-execution.v1","mode":"fresh-project-cache","baseline_source":{"commit":"b1e3256cd05f573762fefa5334cecea0c20a0251","tree":"b1699d43d2900b2fa13f8a2cc5aea71da4fae7a6"},"selection":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"cache_restore_allowed":false,"cache_fallback_allowed":false,"inherited_replay_acceptance":false,"selected_modules":["P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture"],"fresh_official_replays_required":3,"accepted_unchanged_count_required":0,"base_modules_accepted_by_this_run":0,"prior_probe_success_required":false,"native_acceptance":false}''')
THREE_COMPONENT_REVIEWS = json.loads(r'''[{"source_component":{"bytes":1063244,"sha256":"444a4b7258414092c07e5d3f9a75717b96579796795e14909afd7403c3b79782","git_blob":"f487ca42ca0977f4d23933937caf9150a05d3e77"},"review":{"bytes":30436,"sha256":"07a8ae98f665d2343666d8425a60b55d084a8b5b9507a283613703e328415496","git_blob":"a6875b2bc059df1ce6ea266ea3940511dd0afba1"}}]''')
THREE_ARTIFACT_ROLES = json.loads(r'''["job-started.json","delta-admission.json","cache-source-check.json","delta-source-before.json","delta-source-after.json","delta-verification.json","runtime/runtime-preparation.json","step-outcomes.json","control-admission.json","control-admission.log","synthetic-delta-policy-tests.json","synthetic-delta-policy-tests.log","source-cache-preflight.json","source-cache-preflight.log","elan-install.json","elan-install.log","runtime-setup.json","runtime-setup.log","source-before.json","source-before.log","canonical-verification.json","canonical-verification.log","nine-corridor-full-type-audit.json","nine-corridor-full-type-audit.log","eight-departure-full-type-audit.json","eight-departure-full-type-audit.log","odd-departure-full-type-audit.json","odd-departure-full-type-audit.log","source-after.json","source-after.log"]''')
THREE_CONTROLLER_ROLES = json.loads(r'''["binding.json","plan.json","selection.json","source-correspondence.json","source-review.json","input-review.json","authority.json","lease-proof.json","component-review-00.json","candidate-review.json","candidate-adoption.json"]''')
THREE_SOURCE_COUNTS = json.loads(r'''{"modules":7253,"mathematical_inputs":7913,"projects":656,"endpoints":13267}''')
THREE_DELTA_COUNTS = json.loads(r'''{"modules":3,"mathematical_inputs":6,"projects":3,"endpoints":9}''')
THREE_MODULES = json.loads(r'''["P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture"]''')
THREE_PROJECTS = json.loads(r'''["OneLowTwoBackEightDeparture","OneLowTwoBackNineCorridor","OneLowTwoBackOddDeparture"]''')
THREE_FULL_TYPE_AUDITS = json.loads(r'''[{"path":"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean","mode":"100644","identity":{"bytes":6621,"sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f","git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6"},"module":"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","project":"OneLowTwoBackNineCorridor","endpoints":["P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.nine_step","P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.two_nine_return","P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.first_non_nine_same_selected"],"argument_counts":[{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.nine_step","arguments":20},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.two_nine_return","arguments":20},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.first_non_nine_same_selected","arguments":20}],"full_argument_count":60,"literal_examples":3,"command":["lake","env","lean","$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"nine-corridor-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_queries_preserved":true},{"path":"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean","mode":"100644","identity":{"bytes":9715,"sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188","git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2"},"module":"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","project":"OneLowTwoBackEightDeparture","endpoints":["P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.actual_low_zero_one_one_back_zero_zero_one","P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.physical_eight_departure","P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.selected_eight_departure"],"argument_counts":[{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.actual_low_zero_one_one_back_zero_zero_one","arguments":15},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.physical_eight_departure","arguments":27},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackEightDeparture.selected_eight_departure","arguments":32}],"full_argument_count":74,"literal_examples":3,"command":["lake","env","lean","$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"eight-departure-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_queries_preserved":true},{"path":"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean","mode":"100644","identity":{"bytes":7250,"sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f","git_blob":"a402986da61df46b060c02594c57b13cfcaf803f"},"module":"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture","project":"OneLowTwoBackOddDeparture","endpoints":["P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_no_six","P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_four_following","P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.selected_matched_one_four_following"],"argument_counts":[{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_no_six","arguments":24},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.physical_matched_one_four_following","arguments":26},{"endpoint":"P196.Direct196Nongrowth.OneLowTwoBackOddDeparture.selected_matched_one_four_following","arguments":29}],"full_argument_count":79,"literal_examples":3,"command":["lake","env","lean","$ROOT/reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean"],"cwd":"$ROOT/lean","phase":"odd-departure-full-type-audit","timeout_seconds":270,"step_minutes":5,"anonymous_full_type_check_required":true,"standard_axiom_audit_required":true,"original_queries_preserved":true}]''')
THREE_CHANGES = json.loads(r'''[{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean","mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean","mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean","mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json","mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json","mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json","mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"}]''')
THREE_TARGET_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_CANDIDATE = json.loads(r'''{"commit":"8df2161cb63749e8891d6b88507b427410fda83d","tree":"e36401a77da24d1c9c29af4f13d60964a42970d7"}''')
THREE_PLAN_ACTUAL = json.loads(r'''{"bytes":23712,"sha256":"235427f9238c687b987644b7b8000f2e2b6b3b7346ff4746a9e5c0b64d27cba9","git_blob":"cf795bb84e0fbf795db3007ca9349be57836ac19"}''')
THREE_CANDIDATE_SOURCE_REVIEW = json.loads(r'''{"bytes":4763,"sha256":"ad2d03f453059701469ba591704e79b5b7fa77721de830870a98b9d9ee64da32","git_blob":"cea413d9b8a369d5bbc8edb8c5327857eca77d68"}''')
THREE_CANDIDATE_ADOPTION = json.loads(r'''{"bytes":587371,"sha256":"ed601b4c65d72f9a31ba297a6e523c6999918a36106824a08ca30ae9b1b8f636","git_blob":"02029cc7aebd41add2a76de609b9326645d07cbd"}''')

RETAINED_R3 = json.loads(r'''{"mode":"RETAINED_EXACT_R3_LITERAL_AUDITS_WITH_ZERO_NEW_REPLAY_CREDIT","historical":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"source_commit":"8df2161cb63749e8891d6b88507b427410fda83d","source_tree":"e36401a77da24d1c9c29af4f13d60964a42970d7","ci":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"mode":"changed","conclusion":"success","job_conclusion":"success","controller_commit":"0a877361138184acb2a49a4f3993708765e411e8","controller_tree":"e6c9b409cdd4f37d7583459d56657ac32d33585a"}},"files":{"lean/P196/Foundations/LychrelDigitSums.lean":{"mode":"100644","bytes":218869,"sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889","git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackBoundary.lean":{"mode":"100644","bytes":11946,"sha256":"296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb","git_blob":"139d6701dc53c4101444fd641a96917c2d38aa4b"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean":{"mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean":{"mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean":{"mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json":{"mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json":{"mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json":{"mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"},"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean":{"mode":"100644","bytes":6621,"sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f","git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6"},"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean":{"mode":"100644","bytes":9715,"sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188","git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2"},"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean":{"mode":"100644","bytes":7250,"sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f","git_blob":"a402986da61df46b060c02594c57b13cfcaf803f"},"lean/lake-manifest.json":{"mode":"100644","bytes":110,"sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331","git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e"},"lean/lakefile.toml":{"mode":"100644","bytes":105,"sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647","git_blob":"c042d94099d3a864983ba27e588b25363f244414"},"lean/lean-toolchain":{"mode":"100644","bytes":25,"sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea","git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74"}},"dependency_imports":{"P196.Foundations.LychrelDigitSums":["Std"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary":["P196.Foundations.LychrelDigitSums"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"]},"records":{"root-acceptance.json":{"bytes":13006,"sha256":"8355efa2917fd395f1a1062cf8ef1cef0881e9bd3eb5a4e096cda517e44fca49","git_blob":"45631ca295a4ba3a6d74aad1bac34c1267989eea"},"admitted.json":{"bytes":14849,"sha256":"645e20184e0fb72019ccd4abef4f35c4ef60aa5773bcb37325fbe0d3da64d9fa","git_blob":"6f79b9611e05768ea8125eb0d9661d7465c68039"},"independent-acceptance.json":{"bytes":24126,"sha256":"042ed55bcd139836ed513f2c3fe17c2a403feef85d032bee04f87f008412f89e","git_blob":"aa5b0ed3ee0091f2952d7a0af4adc53292ca1536"},"source-binding.json":{"bytes":6156,"sha256":"e711640b72843ab3d3fa26425a05598012b509ceb4d9440b329cddc6bd673d2d","git_blob":"611c4d93b47ebdad9399c6dfa8d33cb4f17e50cb"},"selection.json":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"plan.json":{"bytes":23712,"sha256":"235427f9238c687b987644b7b8000f2e2b6b3b7346ff4746a9e5c0b64d27cba9","git_blob":"cf795bb84e0fbf795db3007ca9349be57836ac19"},"output-contract.json":{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"},"target-manifest.json":{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"},"source-equivalence-review.json":{"bytes":10845,"sha256":"82f069d0ae0d79e2446732f241aba5e0eb8a0439bbb115cef8fd3fa11ec13d98","git_blob":"3d8308a432ff5ee83c570236eaaa79d0fe8cd773"},"source-equivalence-evidence.json":{"bytes":715431,"sha256":"08f5df8dc5133d461f171a350390b6c3c53068bcc25aa8b613a52a4c0628965a","git_blob":"9a08d3a48a2bcb70dcb4ae92056fecf92da72e4a"},"runtime.json":{"bytes":15103,"sha256":"e970265c11cd3304b5131705129aa6f14d30104b00e1508a2c94ab737e9464c2","git_blob":"b9b570ecdc52c488b64d1c6b80c6c41f55bd1305"},"nine-corridor-full-type-audit.json":{"bytes":1958,"sha256":"84ca12869da1b28c7d9082cf01ed9a85c9ec0982befe56bc01982611641a35a1","git_blob":"74156369e6b1025a1400247f287bdc48ade36337"},"nine-corridor-full-type-audit.log":{"bytes":392,"sha256":"e6661a3a63cf9efb17c6167af50bb26c85d9f1af4c9be209d6c68cb8f5fc7856","git_blob":"f5b520e899aa458405274c444b08c68893c15536"},"eight-departure-full-type-audit.json":{"bytes":1964,"sha256":"b484e116d0324febc6e4976b25105233ad08fd974fac5ed787b6e651b41e4225","git_blob":"3657346f2937483d9046c14fd99fefded8fcf19c"},"eight-departure-full-type-audit.log":{"bytes":438,"sha256":"2895ae23de278e7d04489ef113635515cca79aa0b2ef8e83844da12ff558d709","git_blob":"32efb9697090fa1a4574b7ea49cd513067ae55af"},"odd-departure-full-type-audit.json":{"bytes":1955,"sha256":"b8f021d9f41b1ba8a3a49f59847d10b13d4687866079d749df8a6ab04dd9e041","git_blob":"9fefd28d573b446b7656e25346109e52f26c7af2"},"odd-departure-full-type-audit.log":{"bytes":439,"sha256":"6d53b1c049489c592da1bb3d417daffb2c196932a0b5db7c37e0db769de44284","git_blob":"625f887fa6e53a3d986a9081547c15eb9c61c1d5"}},"context":{"GITHUB_EVENT_NAME":"push","GITHUB_JOB":"native_delta","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"52027032630","GITHUB_SHA":"0a877361138184acb2a49a4f3993708765e411e8","GITHUB_WORKFLOW":"Verify three exact OneLow additions with the fixed j1 policy","P196_CANDIDATE_COMMIT":"8df2161cb63749e8891d6b88507b427410fda83d","P196_CANDIDATE_TREE":"e36401a77da24d1c9c29af4f13d60964a42970d7"},"source_root":"/home/runner/work/p196-algorithm/p196-algorithm/repository","argument_counts":[60,74,79],"new_native_executions":0,"inherited_replay_credit":0}''')


def need(ok, message):
    if not ok:
        raise ValueError(message)


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "Duplicate JSON key: " + key)
        value[key] = item
    return value


def parse(raw):
    need(isinstance(raw, bytes) and len(raw) <= MAX_JSON, "Bounded JSON bytes required")
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          ValueError("Nonfinite JSON constant")))


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2,
                       allow_nan=False) + "\n").encode("utf-8")


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                          separators=(",", ":"), allow_nan=False).encode()).hexdigest()


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode()
                                     + b"\0" + raw).hexdigest()}


def triple(value):
    need(isinstance(value, dict), "Identity object required")
    result = {key: value[key] for key in ("bytes", "sha256", "git_blob")}
    need(type(result["bytes"]) is int and result["bytes"] >= 0,
         "Exact nonnegative byte count required")
    need(isinstance(result["sha256"], str)
         and re.fullmatch(r"[0-9a-f]{64}", result["sha256"]), "SHA256 required")
    need(isinstance(result["git_blob"], str)
         and re.fullmatch(r"[0-9a-f]{40}", result["git_blob"]), "Git blob required")
    return result


def stop(signum, frame):
    global STOP_SIGNAL
    if STOP_SIGNAL is None:
        STOP_SIGNAL = signum


def clock(reserve=0):
    limit = TOTAL_SECONDS if RETAINING or IN_GATE_FINALIZATION else WORK_SECONDS
    need(time.monotonic() - START + reserve < limit, "Bounded packaging deadline")
    need(STOP_SIGNAL is None or RETAINING or IN_GATE_FINALIZATION,
         "Packaging stopped by signal")


def relative(value):
    need(isinstance(value, str) and value and "\0" not in value
         and "\\" not in value and not any(ord(c) < 32 for c in value),
         "Safe relative path required")
    path = Path(value)
    need(not path.is_absolute() and ".." not in path.parts and "." not in path.parts
         and path.as_posix() == value, "Noncanonical relative path")
    return value


def real_path(value, directory=False):
    path = Path(value)
    need(path.is_absolute() and path == path.absolute()
         and ".." not in path.parts, "Canonical absolute path required")
    current = Path(path.anchor)
    for name in path.parts[1:]:
        current = current / name
        item = current.lstat()
        need(not stat.S_ISLNK(item.st_mode), "Symlink path rejected")
    info = path.lstat()
    need(stat.S_ISDIR(info.st_mode) if directory else stat.S_ISREG(info.st_mode),
         "Wrong physical file type")
    return path


def stat_key(value):
    return (value.st_dev, value.st_ino, value.st_size, value.st_mode,
            value.st_uid, value.st_gid, value.st_mtime_ns, value.st_ctime_ns)


def read_file(path, cap=MAX_INPUT, collect=True):
    path = real_path(path)
    before = path.lstat()
    need(before.st_size <= cap, "File exceeds finite byte bound")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        opened = os.fstat(fd)
        need(stat_key(before) == stat_key(opened), "File changed before read")
        sh = hashlib.sha256()
        gh = hashlib.sha1(b"blob " + str(opened.st_size).encode() + b"\0")
        parts = [] if collect else None
        size = 0
        while True:
            clock()
            data = os.read(fd, 1024 * 1024)
            if not data:
                break
            size += len(data)
            need(size <= cap, "File grew beyond finite bound")
            sh.update(data)
            gh.update(data)
            if collect:
                parts.append(data)
        need(size == opened.st_size and stat_key(os.fstat(fd)) == stat_key(opened)
             and stat_key(path.lstat()) == stat_key(opened), "File changed during read")
        pin = {"bytes": size, "sha256": sh.hexdigest(), "git_blob": gh.hexdigest()}
        return (b"".join(parts) if collect else None), pin, opened
    finally:
        os.close(fd)


def stream_identity(path):
    return read_file(path, MAX_FILE_BYTES, collect=False)[1]


def bound(descriptor, cap=MAX_INPUT):
    need(isinstance(descriptor, dict) and descriptor.get("path") is not None,
         "A complete bound file descriptor is required")
    raw, pin, info = read_file(descriptor["path"], cap)
    need(pin == triple(descriptor), "Bound file identity differs")
    if descriptor.get("filesystem_mode") is not None:
        need(stat.S_IMODE(info.st_mode) == descriptor["filesystem_mode"], "Bound mode differs")
    return raw


def parents_owned(path, base):
    base = real_path(base, directory=True)
    path = Path(path)
    need(path.is_relative_to(base) and path != base, "Output escaped owned root")
    current = base
    for part in path.relative_to(base).parts[:-1]:
        current /= part
        try:
            current.mkdir(mode=0o700)
        except FileExistsError:
            pass
        current = real_path(current, directory=True)
        need(current.stat().st_uid == os.getuid(), "Foreign output parent")
    return path


def fsync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write_new(path, raw, base, mode=0o600):
    need(isinstance(raw, bytes), "Literal bytes required")
    path = parents_owned(path, base)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    try:
        view = memoryview(raw)
        while view:
            count = os.write(fd, view)
            need(count > 0, "Short write")
            view = view[count:]
        os.fchmod(fd, mode)
        os.fsync(fd)
    finally:
        os.close(fd)
    fsync_directory(path.parent)
    need(stream_identity(path) == identity(raw), "Complete output readback differs")
    return {"path": str(path), **identity(raw), "filesystem_mode": mode}


def document(name, value):
    return write_new(OUT / relative(name), encoded(value), OUT)


def journal(value):
    path = OUT / "journal.jsonl"
    flags = os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW
    fd = os.open(path, flags, 0o600)
    try:
        need(stat.S_ISREG(os.fstat(fd).st_mode), "Journal is not regular")
        data = json.dumps(value, ensure_ascii=False, allow_nan=False).encode() + b"\n"
        view = memoryview(data)
        while view:
            n = os.write(fd, view)
            need(n > 0, "Short journal write")
            view = view[n:]
        os.fsync(fd)
    finally:
        os.close(fd)


def safe_environment():
    return {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1",
            "GIT_TERMINAL_PROMPT": "0", "GIT_OPTIONAL_LOCKS": "0",
            "GIT_NO_LAZY_FETCH": "1", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_COUNT": "0",
            "GIT_ALLOW_PROTOCOL": "", "GIT_NO_REPLACE_OBJECTS": "1"}
def child_output_limit():
    resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_LOG, MAX_LOG))


def run_gate(name, argv, timeout):
    global IN_GATE_FINALIZATION
    clock(timeout + RETAIN_SECONDS + 75)
    stdout = OUT / ("commands/" + name + ".stdout")
    stderr = OUT / ("commands/" + name + ".stderr")
    stdout.parent.mkdir(mode=0o700, exist_ok=True)
    real_path(stdout.parent, directory=True)
    record = {"name": name, "argv": argv, "cwd": str(REPO),
              "timeout_seconds": timeout, "returncode": None,
              "timed_out": False, "native_execution": False,
              "termination_reason": None, "term_sent": False,
              "kill_sent": False, "kill_reap_attempted": False}
    process = None
    started = time.monotonic()
    termination_started = None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            process = subprocess.Popen(argv, cwd=REPO, env=safe_environment(),
                                       stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                       start_new_session=True, shell=False,
                                       preexec_fn=child_output_limit)
            record["pid"] = process.pid
            record["owned_process_group"] = process.pid
            while process.poll() is None:
                now = time.monotonic()
                oversized = (os.fstat(out.fileno()).st_size > MAX_LOG
                             or os.fstat(err.fileno()).st_size > MAX_LOG)
                if termination_started is None and (
                        STOP_SIGNAL is not None or now - started >= timeout or oversized):
                    record["termination_reason"] = (
                        "REQUESTED_SIGNAL" if STOP_SIGNAL is not None else
                        "OUTPUT_LIMIT" if oversized else "DEADLINE")
                    record["timed_out"] = STOP_SIGNAL is None and not oversized
                    record["stop_signal"] = STOP_SIGNAL
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                        record["term_sent"] = True
                    except ProcessLookupError:
                        pass
                    termination_started = now
                if termination_started is not None and now - termination_started >= 60:
                    record["kill_reap_attempted"] = True
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                        record["kill_sent"] = True
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=10)
                    break
                try:
                    process.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
            record["returncode"] = process.returncode
            out.flush()
            err.flush()
            os.fsync(out.fileno())
            os.fsync(err.fileno())
    finally:
        IN_GATE_FINALIZATION = True
        try:
            if process is not None and process.poll() is None:
                if not record["kill_reap_attempted"]:
                    record["kill_reap_attempted"] = True
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                        record["kill_sent"] = True
                    except ProcessLookupError:
                        pass
                    try:
                        process.wait(timeout=10)
                    except BaseException as cleanup_error:
                        record["cleanup_error"] = {
                            "type": type(cleanup_error).__name__,
                            "message": str(cleanup_error)}
            if process is not None:
                record["returncode"] = process.returncode
            record["elapsed_seconds"] = time.monotonic() - started
            record["process_started"] = process is not None
            record["direct_child_reaped"] = process is not None and process.poll() is not None
            record["stop_signal_observed"] = STOP_SIGNAL
            record["owned_gate_cleanup_complete"] = record["direct_child_reaped"]
            for key, path in (("stdout", stdout), ("stderr", stderr)):
                if path.exists():
                    record[key] = {"path": str(path), "identity": stream_identity(path)}
            record["output_limit_exceeded"] = any(
                record.get(key, {}).get("identity", {}).get("bytes", 0) > MAX_LOG
                for key in ("stdout", "stderr"))
            COMMANDS.append(record)
            document("commands/" + name + ".json", record)
        finally:
            IN_GATE_FINALIZATION = False
    need(record["returncode"] == 0 and not record["timed_out"]
         and STOP_SIGNAL is None and record["owned_gate_cleanup_complete"]
         and not record["output_limit_exceeded"],
         "Existing nonnative gate failed or stopped: " + name)
    return record



def command_stdout(name):
    record = next(item for item in COMMANDS if item["name"] == name)
    return bound(record["stdout"] | record["stdout"]["identity"], MAX_LOG)


def git_metadata():
    directory = real_path(REPO / ".git", directory=True)
    need(not (directory / "index.lock").exists(), "Existing Git index lock")
    result = {}
    for name in ("HEAD", "index", "config", "packed-refs", "shallow"):
        path = directory / name
        if path.exists():
            result[name] = stream_identity(path)
        else:
            result[name] = None
    refs = directory / "refs"
    if refs.exists():
        real_path(refs, directory=True)
        for parent, dirs, names in os.walk(refs, followlinks=False):
            clock()
            for name in dirs:
                real_path(Path(parent) / name, directory=True)
            for name in names:
                path = real_path(Path(parent) / name)
                key = path.relative_to(directory).as_posix()
                result[key] = stream_identity(path)
    return result


def inspect_tree():
    run_gate("git-head", ["/usr/bin/git", "-C", str(REPO),
                         "rev-parse", "--verify", "HEAD"], GIT_SECONDS)
    need(command_stdout("git-head").strip().decode() == BINDING["candidate_commit"],
         "Checkout HEAD differs from the reviewed candidate")
    run_gate("git-commit", ["/usr/bin/git", "-C", str(REPO), "cat-file",
                           "commit", BINDING["candidate_commit"]], GIT_SECONDS)
    raw = command_stdout("git-commit")
    need(hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
         == BINDING["candidate_commit"], "Raw commit identity differs")
    need(raw.split(b"\n", 1)[0] == b"tree " + BINDING["candidate_tree"].encode(),
         "Commit's root tree differs")
    run_gate("git-tree", ["/usr/bin/git", "-C", str(REPO), "ls-tree",
                         "-r", "-z", "-l", "--full-tree",
                         BINDING["candidate_commit"]], GIT_SECONDS)
    result = {}
    for record in command_stdout("git-tree").split(b"\0"):
        if not record:
            continue
        meta, raw_path = record.split(b"\t", 1)
        mode, kind, oid, size = meta.split()
        path = relative(raw_path.decode("utf-8"))
        need(path not in result and mode in (b"100644", b"100755")
             and kind == b"blob" and re.fullmatch(b"[0-9a-f]{40}", oid),
             "Invalid, duplicate or unsupported tracked entry")
        need(path != ".git" and not path.startswith(".git/"),
             "Git control path in source tree")
        result[path] = {"mode": mode.decode(), "git_blob": oid.decode(),
                        "bytes": int(size)}
    need(0 < len(result) <= MAX_FILES, "Tracked source count outside finite bound")
    run_gate("git-index", ["/usr/bin/git", "-C", str(REPO), "ls-files",
                          "--stage", "-z"], GIT_SECONDS)
    indexed = {}
    for entry in command_stdout("git-index").split(b"\0"):
        if not entry:
            continue
        meta, raw_path = entry.split(b"\t", 1)
        mode, oid, stage = meta.split()
        path = relative(raw_path.decode("utf-8"))
        need(stage == b"0" and path not in indexed, "Unmerged or duplicate index entry")
        indexed[path] = {"mode": mode.decode(), "git_blob": oid.decode()}
    need(set(indexed) == set(result)
         and all(indexed[p] == {"mode": q["mode"], "git_blob": q["git_blob"]}
                 for p, q in result.items()), "Index differs from the exact candidate tree")
    return result


def source_census():
    files, directories = {}, set()
    total = 0
    for parent, dirs, names in os.walk(REPO, followlinks=False):
        clock()
        parent = real_path(parent, directory=True)
        if parent == REPO:
            dirs[:] = [name for name in dirs if name != ".git"]
        for name in dirs:
            child = real_path(parent / name, directory=True)
            directories.add(child.relative_to(REPO).as_posix())
        for name in names:
            path = parent / name
            rel = relative(path.relative_to(REPO).as_posix())
            need(".lake" not in Path(rel).parts and "__pycache__" not in Path(rel).parts
                 and not rel.endswith((".pyc", ".pyo")),
                 "Cached build or Python bytecode is not admitted")
            _, pin, info = read_file(path, MAX_FILE_BYTES, collect=False)
            mode = stat.S_IMODE(info.st_mode)
            need(mode in (0o644, 0o755), "Unexpected source file permissions")
            files[rel] = {**pin, "mode": "100755" if mode == 0o755 else "100644"}
            total += pin["bytes"]
            need(len(files) <= MAX_FILES and total <= MAX_SOURCE_BYTES,
                 "Complete source census exceeds finite bounds")
    return {"files": files, "directories": sorted(directories), "bytes": total}


def parent_set(paths):
    result = set()
    for name in paths:
        current = Path(name).parent
        while current != Path("."):
            result.add(current.as_posix())
            current = current.parent
    return sorted(result)


def tree_identities(files):
    root = {}
    for name, item in files.items():
        parts = Path(relative(name)).parts
        node = root
        for part in parts[:-1]:
            existing = node.setdefault(part, {})
            need(isinstance(existing, dict), "Tree file/directory collision")
            node = existing
        need(parts[-1] not in node, "Duplicate tree entry")
        node[parts[-1]] = (item["mode"], item["git_blob"])
    trees = {}
    def tree(node, prefix):
        entries = []
        for name, item in node.items():
            if isinstance(item, dict):
                mode, oid = "40000", tree(item, prefix + name + "/")
                order = (name + "/").encode()
            else:
                mode, oid = item
                order = name.encode()
            entries.append((order, mode.encode() + b" " + name.encode()
                            + b"\0" + bytes.fromhex(oid)))
        raw = b"".join(body for _, body in sorted(entries))
        oid = hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        trees[prefix.rstrip("/")] = oid
        return oid
    return tree(root, ""), trees


def validate_census(census, expected):
    files = census["files"]
    need(set(files) == set(expected), "Source file universe differs")
    for path, pin in expected.items():
        need(all(files[path][key] == value for key, value in pin.items()),
             "Source tuple differs: " + path)
    need(census["directories"] == parent_set(files),
         "Source directory universe differs from actual file parents")


def math_map(census):
    return {path: item["git_blob"] for path, item in sorted(census["files"].items())
            if path.startswith("lean/") and ".lake" not in Path(path).parts
            and (path.endswith((".lean", ".json", ".toml"))
                 or Path(path).name == "lean-toolchain")}


def module_name(path):
    return path[len("lean/"):-len(".lean")].replace("/", ".")


def validate_original_input_map(value, expected_count=FULL_INPUTS):
    need(isinstance(value, dict) and len(value) == expected_count, "Exact original mathematical input map required")
    for path, oid in value.items():
        relative(path)
        need(path.startswith("lean/") and ".lake" not in Path(path).parts
             and (path.endswith((".lean", ".json", ".toml"))
                  or Path(path).name == "lean-toolchain"), "Unexpected original input path")
        need(isinstance(oid, str) and re.fullmatch(r"[0-9a-f]{40}", oid),
             "Original mathematical input Git identity required")
    return dict(sorted(value.items()))


def retain_input(role, descriptor, cap=MAX_INPUT):
    relative(role)
    need("/" not in role, "One fixed input role required")
    raw = bound(descriptor, cap)
    retained = write_new(OUT / ("original-inputs/" + role), raw, OUT)
    INPUTS[role] = {"original": descriptor, "retained": retained}
    return raw


def expected_output_paths():
    return set(ALLOWED)


def apply_file(path, raw):
    relative(path)
    need(path in ALLOWED, "Unapproved evidence output")
    need(path not in {item["path"] for item in OPERATIONS}, "Repeated output operation")
    target = REPO / path
    before = BEFORE["files"].get(path)
    old = None
    if before is not None:
        old, actual, mode = read_file(target)
        need(actual == triple(before) and stat.S_IMODE(mode.st_mode) == 0o644,
             "Current record changed before replacement")
    else:
        need(not target.exists() and not target.is_symlink(), "Historical target already exists")
    number = len(OPERATIONS)
    payload = write_new(OUT / ("payloads/" + format(number, "02d") + ".bin"), raw, OUT)
    original = None
    if old is not None:
        original = write_new(OUT / ("preimages/" + format(number, "02d") + ".bin"), old, OUT)
    operation = {
        "path": path, "action": "replace" if old is not None else "add",
        "mode": "100644", "before": before, "after": identity(raw),
        "complete_original": original, "complete_payload": payload,
        "native_execution": False, "map_operation": None,
        "accounting_status": "EXACT_FILE_CORRESPONDENCE_REQUIRES_CURRENT_OWNER_BINDING",
        "published": False,
    }
    if old is not None:
        old_text, new_text = old.decode("utf-8"), raw.decode("utf-8")
        operation["content_edits"] = [{"offset": 0, "old": old_text, "new": new_text}]
        operation["inverse_content_edits"] = [{"offset": 0, "old": new_text, "new": old_text}]
        need(old_text.encode() == old and new_text.encode() == raw, "UTF-8 inverse differs")
    else:
        operation["content_edits"] = []
        operation["inverse"] = {"action": "remove_only_exact_added_path", "expected": identity(raw)}
    OPERATIONS.append(operation)
    journal({"phase": "before-output", "operation": number, "path": path,
             "before": before, "after": identity(raw), "retained_preimage": original})
    prepared = OUT / ("prepared/" + uuid.uuid4().hex)
    write_new(prepared, raw, OUT, 0o644)
    need(prepared.stat().st_dev == REPO.stat().st_dev, "Candidate/output require one filesystem")
    parents_owned(target, REPO)
    if old is None:
        os.link(prepared, target, follow_symlinks=False)
        os.unlink(prepared)
    else:
        need(stream_identity(target) == identity(old), "Replacement preimage raced")
        os.replace(prepared, target)
    fsync_directory(target.parent)
    need(stream_identity(target) == identity(raw), "Published isolated payload differs")
    operation["published"] = True
    journal({"phase": "after-output", "operation": number, "path": path,
             "after": identity(raw)})
    return operation


def validate_authority():
    authority = BINDING["authority"]
    need(authority["executor"] == 301 and type(authority["fence"]) is int
         and authority["fence"] > 0, "Genuine current Root owner/fence required")
    expires = datetime.datetime.fromisoformat(authority["expires_at"].replace("Z", "+00:00"))
    need(expires.tzinfo is not None
         and datetime.datetime.now(datetime.timezone.utc) < expires,
         "Current authority is absent or expired")


def pair(value):
    need(isinstance(value, dict), "Byte/SHA identity object required")
    result = {key: value[key] for key in ("bytes", "sha256")}
    need(type(result["bytes"]) is int and result["bytes"] >= 0
         and isinstance(result["sha256"], str)
         and re.fullmatch(r"[0-9a-f]{64}", result["sha256"]),
         "Complete byte/SHA identity required")
    return result


def original_phase(value, log_raw, name, budget, context, candidate,
                   expected_argv=None, expected_cwd=None):
    need(isinstance(value, dict) and value.get("schema_version") == 1
         and value.get("phase") == name and value.get("status") == "passed"
         and value.get("argv_exact") is True
         and type(value.get("returncode")) is int and value["returncode"] == 0
         and type(value.get("runner_exit_code")) is int and value["runner_exit_code"] == 0
         and value.get("timeout_seconds") == budget
         and value.get("interruption_signal") is None
         and not value.get("evidence_finalization_errors")
         and not value.get("terminated_remaining_descendants")
         and value.get("native_acceptance") == "not-assessed",
         "Original completed phase differs: " + name)
    need(value.get("run") == context
         and value.get("source", {}).get("status") == "git-head-identity"
         and value["source"].get("commit") == candidate["commit"]
         and value["source"].get("tree") == candidate["tree"],
         "Original phase source/provider context differs: " + name)
    if expected_argv is not None:
        need(value.get("argv") == expected_argv, "Original phase argv differs: " + name)
    if expected_cwd is not None:
        need(value.get("cwd") == expected_cwd, "Original phase cwd differs: " + name)
    log = value["log"]
    actual = identity(log_raw)
    need(log.get("path") == name + ".log" and log.get("finalization") == "completed"
         and log.get("file_fsync_succeeded") is True
         and log.get("bytes") == log.get("stream_bytes") == actual["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == actual["sha256"],
         "Original full phase/log correspondence differs: " + name)
    started = datetime.datetime.fromisoformat(value["started_at"])
    finished = datetime.datetime.fromisoformat(value["finished_at"])
    need(started.tzinfo is not None and finished.tzinfo is not None
         and started <= finished and 0 <= value["elapsed_seconds"] <= budget + 75,
         "Original phase timing is incomplete: " + name)
    return value


def original_provider(originals, ci, source_commit, source_tree):
    run = parse(originals["provider-run"])
    job = parse(originals["provider-job"])
    need(type(ci.get("run_id")) is int and ci["run_id"] > 0
         and type(ci.get("attempt")) is int and ci["attempt"] > 0
         and type(ci.get("job_id")) is int and ci["job_id"] > 0
         and ci.get("mode") in ("full", "changed")
         and ci.get("conclusion") == ci.get("job_conclusion") == "success",
         "Successful original provider identities remain unbound")
    for key in ("controller_commit", "controller_tree"):
        need(isinstance(ci.get(key), str) and re.fullmatch(r"[0-9a-f]{40}", ci[key]),
             "Actual controller identity remains unbound")
    need(run.get("id") == ci["run_id"] and run.get("run_attempt") == ci["attempt"]
         and run.get("head_sha") == ci["controller_commit"]
         and run.get("status") == "completed" and run.get("conclusion") == "success"
         and job.get("id") == ci["job_id"] and job.get("run_id") == ci["run_id"]
         and job.get("run_attempt") == ci["attempt"]
         and job.get("head_sha") == ci["controller_commit"]
         and job.get("status") == "completed" and job.get("conclusion") == "success",
         "Actual original provider run/job did not pass exactly")
    return {"run": run, "job": job, "candidate": {
        "commit": source_commit, "tree": source_tree}}


def original_runtime(runtime, policy):
    need(runtime.get("schema_version") == 1 and runtime.get("status") == "tools-prepared"
         and runtime.get("toolchain") == TOOLCHAIN
         and runtime.get("lean_commit") == LEAN_COMMIT
         and runtime.get("checker_commit") == CHECKER_COMMIT
         and runtime.get("native_verification") == "not-run"
         and runtime.get("main_updated") is False
         and runtime.get("compiler_policy") == policy,
         "Actual official runtime/compiler policy differs")
    lean = runtime["lean"]
    need(lean.get("githash") == LEAN_COMMIT and "version 4.19.0," in lean["version"]
         and lean.get("compiler_policy") == policy
         and runtime["checker_source"].get("commit") == CHECKER_COMMIT
         and runtime["checker_source"].get("clean_before_and_after_build") is True,
         "Actual compiler/checker identity differs")
    for name, item in (("lean-native", lean["native"]),
                       ("lean-wrapper", lean["wrapper"]),
                       ("checker-native", runtime["checker_native"]),
                       ("checker-wrapper", runtime["checker_wrapper"])):
        pair(item)
        need(isinstance(item.get("path"), str) and Path(item["path"]).is_absolute()
             and item.get("mode") in ("0o755", "0o700"),
             "Original executable observation is incomplete: " + name)
    for key, expected in {"wall_seconds": 1200, "cpu_seconds": 1200,
                          "virtual_memory_kib": 8388608, "stack_kib": 65536}.items():
        need(runtime.get(key) == expected and lean.get(key) == expected,
             "Original runtime limit differs: " + key)
    need(runtime.get("exports") == {
        "LEAN4CHECKER": runtime["checker_wrapper"]["path"], "LEAN_NUM_THREADS": "1",
        "ELAN_TOOLCHAIN": TOOLCHAIN, "KERNEL_REPLAY_JOBS": "1",
        "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"},
        "Actual runtime exports differ")
    return {"toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT,
            "checker_commit": CHECKER_COMMIT, "lean_version": lean["version"],
            "lean_native": pair(lean["native"]),
            "checker_native": pair(runtime["checker_native"]),
            "compiler_policy": policy}


def literal_axioms(raw, endpoints):
    text = raw.decode("utf-8", errors="strict")
    need(not re.search(r"\b(?:warning|error):", text, re.I),
         "Literal audit emitted a warning or error")
    rows = list(re.finditer(
        r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        text, re.M))
    need(len(rows) == len(endpoints)
         and {row.group(1) for row in rows} == set(endpoints),
         "Literal audit omitted, duplicated or added an endpoint")
    result = {}
    for row in rows:
        axioms = [value.strip() for value in (row.group(2) or "").split(",") if value.strip()]
        need(set(axioms) <= STANDARD_AXIOMS, "Literal audit used a nonstandard axiom")
        result[row.group(1)] = axioms
    return result


def validate_full_literal_evidence(originals, before, after, state, context,
                                   candidate, source_root, canonical_phase):
    prefix = "literal-audit-originals/"
    prior = parse(originals[prefix + "prior-source-after.json"])
    independent = parse(originals[prefix + "independent-acceptance.json"])
    accepted = parse(originals[prefix + "root-acceptance.json"])
    contract = parse(originals[prefix + "one-low-contract.json"])
    prior_candidate = {"commit": "badc7a32f1e20860b3ca2c35be668d8f91749ce8",
                       "tree": "351689419f45d064a5f1949cdfd8d71e0a2d10e4"}
    need(prior.get("status") == "changed-native-passed" and prior.get("action") == "after"
         and prior.get("candidate") == prior_candidate
         and prior.get("run", {}).get("GITHUB_RUN_ID") == "52004372980"
         and prior["run"].get("GITHUB_RUN_ATTEMPT") == "1"
         and prior.get("full_union_acceptance") is False,
         "Historical literal source-after differs")
    need(independent.get("schema") == "p196.independent-native46.actual-acceptance.v1"
         and independent.get("status") == "PASS_EXACT_NEW_NATIVE_DELTA_ORIGINAL_EVIDENCE"
         and independent.get("source_commit") == prior_candidate["commit"]
         and independent.get("source_tree") == prior_candidate["tree"]
         and accepted.get("schema") == "p196.root-fresh46-original-acceptance.v1"
         and accepted.get("status") == "ACCEPTED_EXACT_FRESH46_DELTA_ONLY",
         "Historical literal-audit acceptances differ")
    prior_native = prior["source"]["native_files"]
    need(all(name in state["native_inputs"] for name in prior_native),
         "A historical literal source path is absent from the final source")
    prior_native_changes = []
    for name, value in sorted(prior_native.items()):
        original = {"mode": value["mode"], "blob": value["git_blob"],
                    "bytes": value["bytes"], "sha256": value["sha256"]}
        if state["native_inputs"][name] != original:
            prior_native_changes.append({"path": name, "before": original,
                                         "after": state["native_inputs"][name]})
    audits = [prior["full_type_audit"], *prior["additional_full_type_audits"]]
    need(len(audits) == 3, "Exactly three original literal audits required")
    rows = []
    for label, audit in zip(("incoming", "twelve", "fourteen"), audits):
        spec = audit["source"]
        need(state["tracked_inventory"].get(spec["path"]) == {
            "mode": spec["mode"], "blob": spec["identity"]["git_blob"],
            "bytes": spec["identity"]["bytes"], "sha256": spec["identity"]["sha256"]},
            "Historical literal audit body differs")
        phase_raw = originals[prefix + label + "-phase.json"]
        log_raw = originals[prefix + label + ".log"]
        need(identity(phase_raw) == triple(audit["phase"]["receipt"])
             and identity(log_raw) == triple(audit["phase"]["log"]),
             "Historical literal original identity differs")
        phase = parse(phase_raw)
        need(phase == audit["phase"]["original"]
             and phase["run"].get("GITHUB_RUN_ID") == "52004372980"
             and phase["run"].get("GITHUB_RUN_ATTEMPT") == "1"
             and phase["run"].get("GITHUB_SHA") == prior["run"]["GITHUB_SHA"],
             "Historical literal phase/provider correspondence differs")
        original_phase(phase, log_raw, spec["phase"], 270, phase["run"],
                       prior_candidate, phase["argv"], phase["cwd"])
        axioms = literal_axioms(log_raw, [spec["endpoint"]])
        need(set(axioms[spec["endpoint"]]) == set(audit["observed_axioms"]),
             "Historical literal axiom observation differs")
        rows.append({"source": spec, "phase": audit["phase"]["receipt"],
                     "log": audit["phase"]["log"], "observed_axioms": axioms,
                     "reuse_scope": "Historical complete type and dependency evidence only; fresh current execution is mandatory",
                     "new_compiler_policy_replay_credit": 0})
    need(contract.get("schema") ==
         "p196.one-low-two-back-boundary.verification-contract.v1",
         "OneLow complete literal contract differs")
    spec = contract["literal_full_type_audit"]
    for expected in [contract["source"], contract["registry"], *contract["dependencies"], spec]:
        need(state["tracked_inventory"].get(expected["path"]) == {
            "mode": expected["mode"], "blob": expected["identity"]["git_blob"],
            "bytes": expected["identity"]["bytes"], "sha256": expected["identity"]["sha256"]},
            "OneLow source/dependency/registry/audit tuple differs")
    need(spec["command"] == ["lake", "env", "lean", "$ROOT/" + spec["path"]]
         and spec["cwd"] == "$ROOT/lean" and spec["full_endpoint_count"] == 6
         and spec["argument_counts"] == [17, 10, 9, 15, 12, 23]
         and sum(spec["argument_counts"]) == 86
         and len(spec["complete_original_types"]) == 6
         and spec["anonymous_examples_required"] == spec["axiom_queries_required"] == 6
         and len(spec["endpoints"]) == len(set(spec["endpoints"])) == 6
         and set(spec["allowed_axioms"]) == STANDARD_AXIOMS
         and spec["warning_or_error_acceptance"] is False,
         "Six complete OneLow type/argument obligations differ")
    full22_spec = FULL22_AUDIT
    for expected in [full22_spec["source"], full22_spec["registry"],
                     *full22_spec["dependencies"], full22_spec]:
        need(state["tracked_inventory"].get(expected["path"]) == {
            "mode": expected["mode"], "blob": expected["identity"]["git_blob"],
            "bytes": expected["identity"]["bytes"], "sha256": expected["identity"]["sha256"]},
            "Full22 source/dependency/registry/complete audit tuple differs")
    preserved = {key[len(prefix):]: value for key, value in FULL_LITERAL_ORIGINALS.items()}
    literal_before_raw = originals["literal-audits-before.json"]
    expected_before = {
        "schema": "p196.compiler-policy.literal-audits.before.v1",
        "status": "EXACT_HISTORICAL_LITERALS_AND_FIVE_FRESH_AUDIT_SOURCES_BOUND",
        "candidate": candidate,
        "prior_source_after": preserved["prior-source-after.json"],
        "root_acceptance": preserved["root-acceptance.json"],
        "independent_acceptance": preserved["independent-acceptance.json"],
        "prior_native_tuples_unchanged": len(prior_native) - len(prior_native_changes),
        "prior_native_changes": prior_native_changes,
        "prior_native_source": {"historical_source_after": preserved["prior-source-after.json"],
                                "current_binding_source_sha256": hashlib.sha256(
                                    json.dumps(state, sort_keys=True, separators=(",", ":")).encode()).hexdigest()},
        "prior_literal_audits": rows, "preserved_originals": preserved,
        "new_literal_contract": preserved["one-low-contract.json"],
        "new_literal_audit": spec, "new_literal_phase": "one-low-full-type-audit",
        "full22_literal_audit": full22_spec,
        "new_literal_timeout_seconds": 270, "current_native_acceptance": False,
        "new_compiler_policy_replay_credit": 0}
    need(parse(literal_before_raw) == expected_before
         and before.get("literal_audit_inputs") == pair(identity(literal_before_raw)),
         "Original literal source preflight differs")
    phase_raw = originals["one-low-full-type-audit.json"]
    log_raw = originals["one-low-full-type-audit.log"]
    phase = parse(phase_raw)
    original_phase(phase, log_raw, "one-low-full-type-audit", 270, context, candidate,
                   ["lake", "env", "lean", str(Path(source_root) / spec["path"])],
                   str(Path(source_root) / "lean"))
    need(datetime.datetime.fromisoformat(phase["started_at"]) >=
         datetime.datetime.fromisoformat(canonical_phase["finished_at"]),
         "New full-type audit did not follow complete canonical verification")
    final_phase = parse(originals["final-report-binding.json"])
    need(datetime.datetime.fromisoformat(final_phase["started_at"]) >=
         datetime.datetime.fromisoformat(phase["finished_at"]),
         "Completed after-binding phase predates the new literal audit")
    fresh_prior = []
    previous_finished = datetime.datetime.fromisoformat(canonical_phase["finished_at"])
    literal_limit = datetime.datetime.fromisoformat(phase["started_at"])
    for label, old_audit in zip(("incoming", "twelve", "fourteen"), rows):
        historical_spec = old_audit["source"]
        phase_name = "fresh-" + label + "-full-type-audit"
        fresh_phase_raw, fresh_log_raw = originals[phase_name + ".json"], originals[phase_name + ".log"]
        fresh_phase = parse(fresh_phase_raw)
        fresh_argv = [token.replace("$ROOT/", str(source_root) + "/")
                      for token in historical_spec["command"] if token != "-j1"]
        original_phase(fresh_phase, fresh_log_raw, phase_name, 270, context, candidate,
                       fresh_argv, str(Path(source_root) / "lean"))
        fresh_started = datetime.datetime.fromisoformat(fresh_phase["started_at"])
        fresh_finished = datetime.datetime.fromisoformat(fresh_phase["finished_at"])
        need(previous_finished <= fresh_started <= fresh_finished <= literal_limit,
             "Current three literal audits are missing or outside their exact fresh phase order")
        previous_finished = fresh_finished
        fresh_prior.append({"source": historical_spec,
                            "phase": identity(fresh_phase_raw), "log": identity(fresh_log_raw),
                            "observed_axioms": literal_axioms(fresh_log_raw, [historical_spec["endpoint"]]),
                            "argv": fresh_argv,
                            "compiler_thread_option": "sole wrapper -j1; duplicate historical -j1 removed",
                            "source_commit": candidate["commit"], "source_tree": candidate["tree"],
                            "fresh_execution": True, "new_compiler_policy_replay_credit": 0})
    full22_phase_raw = originals["full22-full-type-audit.json"]
    full22_log_raw = originals["full22-full-type-audit.log"]
    full22_phase = parse(full22_phase_raw)
    full22_argv = [token.replace("$ROOT/", str(source_root) + "/")
                  for token in full22_spec["command"]]
    original_phase(full22_phase, full22_log_raw, "full22-full-type-audit", 270,
                   context, candidate, full22_argv, str(Path(source_root) / "lean"))
    shared_started = datetime.datetime.fromisoformat(
        parse(originals["fresh-incoming-full-type-audit.json"])["started_at"])
    one_low_finished = datetime.datetime.fromisoformat(phase["finished_at"])
    full22_started = datetime.datetime.fromisoformat(full22_phase["started_at"])
    full22_finished = datetime.datetime.fromisoformat(full22_phase["finished_at"])
    need(shared_started <= one_low_finished <= full22_started <= full22_finished
         and (full22_finished - shared_started).total_seconds() <= 300,
         "Full22 must follow OneLow within the unchanged shared five-minute audit step")
    need(datetime.datetime.fromisoformat(final_phase["started_at"]) >= full22_finished,
         "Completed after-binding phase predates the fifth Full22 literal audit")
    full22 = {"source": full22_spec, "phase": identity(full22_phase_raw),
              "log": identity(full22_log_raw),
              "observed_axioms": literal_axioms(full22_log_raw, full22_spec["endpoints"]),
              "argv": full22_argv, "source_commit": candidate["commit"],
              "source_tree": candidate["tree"], "fresh_execution": True,
              "full_type_argument_count": 22, "new_compiler_policy_replay_credit": 0}
    expected_after = {
        "schema": "p196.compiler-policy.literal-audits.after.v1",
        "status": "FIVE_FRESH_LITERAL_AUDITS_PASSED_WITH_EXACT_HISTORICAL_ORIGINALS",
        "source_before": identity(literal_before_raw), "prior_literal_audits": rows,
        "fresh_prior_literal_audits": fresh_prior,
        "fresh_full22_literal_audit": full22,
        "prior_native_changes": prior_native_changes,
        "preserved_originals": preserved,
        "new_literal_contract": preserved["one-low-contract.json"],
        "new_literal_audit": spec, "actual_new_phase": identity(phase_raw),
        "actual_new_log": identity(log_raw),
        "observed_axioms": literal_axioms(log_raw, spec["endpoints"]),
        "complete_type_argument_count": 86, "new_compiler_policy_replay_credit": 0,
        "scope": "Literal statement obligations only; full-current build/replay/axioms remain separate"}
    need(after.get("literal_type_audits") == expected_after,
         "Original complete five-audit statement correspondence differs")
    return expected_after


def validate_full_progress_metadata(actual, before, source_root):
    """Check the original pre-checkout metadata phase without inventing a Git HEAD."""
    names = ("cache-metadata-preflight.json", "cache-metadata-request.json",
             "cache-metadata-response.body", "cache-metadata-phase.json",
             "cache-metadata-phase.log")
    need(all(len(actual[name]) <= 1024 * 1024 for name in names),
         "Original metadata records exceed their unchanged producer bound")
    value, request = parse(actual[names[0]]), parse(actual[names[1]])
    response, phase = parse(actual[names[2]]), parse(actual[names[3]])
    response_pin = identity(actual[names[2]])
    endpoint = ("https://api.github.com/repos/taco-jpg/p196-algorithm/actions/caches?key="
                + FULL_PROGRESS_DONOR["cache_key"] + "&ref="
                + FULL_PROGRESS_DONOR["ref"].replace("/", "%2F")
                + "&per_page=100&page=1")
    need(value.get("schema") == "p196.same-policy-full-progress.cache-metadata-preflight.v1"
         and value.get("status") == "EXACT_KEY_REF_PRESENT_METADATA_ONLY"
         and value.get("repository") == "taco-jpg/p196-algorithm"
         and value.get("ref") == FULL_PROGRESS_DONOR["ref"]
         and value.get("key") == FULL_PROGRESS_DONOR["cache_key"]
         and value.get("endpoint") == request.get("endpoint") == endpoint
         and value.get("request_initiations") == 1
         and value.get("response_complete") is True
         and value.get("response_retained") is True and value.get("http_status") == 200
         and value.get("native_acceptance") is False
         and value.get("cache_restore_performed") is False and value.get("error") is None,
         "Original exact-key/ref metadata preflight did not pass")
    need(value.get("response", {}).get("path") == names[2]
         and triple(value["response"]) == response_pin
         and value.get("response_observed_identity") == response_pin
         and request.get("schema") == "p196.same-policy-full-progress.cache-metadata-request.v1"
         and request.get("method") == "GET"
         and request.get("redirects_allowed") is False
         and request.get("automatic_retry") is False
         and request.get("token_retained") is False,
         "Complete original metadata request/response differs")
    entries = response.get("actions_caches")
    need(type(response.get("total_count")) is int and type(entries) is list
         and 0 <= response["total_count"] <= 100
         and len(entries) == response["total_count"]
         and value.get("total_count") == response["total_count"],
         "Original metadata page is not complete and bounded")
    matches = [item for item in entries if type(item) is dict
               and item.get("key") == FULL_PROGRESS_DONOR["cache_key"]
               and item.get("ref") == FULL_PROGRESS_DONOR["ref"]]
    need(matches and value.get("matching_caches") == matches,
         "The original metadata response lacks the exact donor key/ref")
    source_path = Path(source_root)
    need(source_path.is_absolute() and source_path.name == "repository",
         "Continuation candidate root differs from the exact workflow")
    workspace = source_path.parent
    control = workspace / ".migration-control/docs/audit/migrations/final-full-gate"
    context = before["provider_context"]
    need(phase.get("schema_version") == 1
         and phase.get("phase") == "cache-metadata-phase" and phase.get("status") == "passed"
         and phase.get("argv_exact") is True
         and type(phase.get("returncode")) is int and phase["returncode"] == 0
         and type(phase.get("runner_exit_code")) is int and phase["runner_exit_code"] == 0
         and phase.get("timeout_seconds") == 45 and phase.get("interruption_signal") is None
         and not phase.get("evidence_finalization_errors")
         and not phase.get("terminated_remaining_descendants")
         and phase.get("native_acceptance") == "not-assessed"
         and phase.get("run") == context
         and phase.get("argv") == [before["python_executable"], "-I", "-B",
                                   str(control / "cache_metadata_preflight.py")]
         and phase.get("cwd") == str(workspace),
         "Original pre-checkout metadata command/provider context differs")
    # This phase precedes the candidate checkout. The producer does not require a
    # candidate Git HEAD here; all later native phases retain original_phase().
    log, log_pin = phase["log"], identity(actual[names[4]])
    need(log.get("path") == names[4] and log.get("finalization") == "completed"
         and log.get("file_fsync_succeeded") is True
         and log.get("stdout_forwarded_completely") is True
         and log.get("bytes") == log.get("stream_bytes") == log_pin["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == log_pin["sha256"],
         "Original complete metadata phase/log correspondence differs")
    started = datetime.datetime.fromisoformat(phase["started_at"])
    finished = datetime.datetime.fromisoformat(phase["finished_at"])
    need(started.tzinfo is not None and finished.tzinfo is not None
         and started <= finished and 0 <= phase["elapsed_seconds"] <= 120,
         "Original metadata phase timing is incomplete")
    return {key: identity(actual[name]) for key, name in zip(
        ("preflight", "request", "response", "phase", "log"), names)}


def validate_full_progress(actual, binding, binding_raw, cache, runtime, before, source_root):
    """Admit only the pinned failed donor's build bytes; never its replay acceptance."""
    donor = {}
    pins = {}
    for name, item in FULL_PROGRESS_DONOR["files"].items():
        raw = actual["donor/" + name]
        need(identity(raw) == item["identity"], "Original donor record differs: " + name)
        donor[name], pins[name] = parse(raw), identity(raw)
    old = donor["final-binding.json"]
    need(binding["candidate_commit"] == old["candidate_commit"] == BASE_COMMIT
         and binding["candidate_tree"] == old["candidate_tree"] == BASE_TREE
         and binding["source"] == old["source"]
         and binding["source"]["counts"] == FULL_PROGRESS_DONOR["source_counts"]
         and binding["runtime_contract"] == old["runtime_contract"]
         and binding["native_command"] == old["native_command"]
         and binding["cache_epoch"] == old["cache_epoch"],
         "Continuation changed the exact donor source/runtime/native-command domain")
    changed = {"compilation_progress.py", "cache_metadata_preflight.py",
               "test_compiler_policy_transition.py", "workflow.yml.in"}
    policy_name = "compiler_policy_transition.py"
    gate_name = "final_full_gate.py"
    need(old["control_files"].get(policy_name) == {"bytes": 22363, "sha256": "ae6c7974da1e6b933aeebf97fccc18667ba027cd8d1ba3ba108284fb6d87e505"}
         and binding["control_files"].get(policy_name) == {"bytes": 22363, "sha256": "846ba695e62bc19cce9df618ab0904158baab8f4a589cbd62aac59b0767f9a08"},
         "Only the exact donor26/28 to current29/31 policy transition is admitted")
    need(old["control_files"].get(gate_name) == {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"}
         and binding["control_files"].get(gate_name) == {"bytes": 31692, "sha256": "4ee14e101f57e98d6c62d791bcce7287a7c87e2d88e965c163875ffaba538093"},
         "The reviewed complete-contract gate is literal on both sides")
    need(len(binding["control_files"]) == len(old["control_files"]) == 12
         and set(binding["control_files"]) == set(old["control_files"])
         and all(binding["control_files"][name] == value
                 for name, value in old["control_files"].items()
                 if name not in changed and name not in (policy_name, gate_name)),
         "An unchanged donor runtime/phase/report/literal control differs")
    prior_execution = old["compiler_policy_execution"]
    need(prior_execution == FULL_PROGRESS_PRIOR_EXECUTION
         and prior_execution.get("schema") == "p196.compiler-policy.same-policy-full-continuation.v1"
         and prior_execution.get("mode") == "same-policy-build-progress"
         and prior_execution.get("source_state_sha256") == fingerprint(old["source"])
         and prior_execution.get("fresh_official_replays_required") == FULL_MODULES
         and prior_execution.get("accepted_unchanged_count_required") == 0
         and prior_execution.get("inherited_replay_acceptance") is False
         and prior_execution.get("native_acceptance") is False,
         "The exact complete prior same-source progress execution differs")
    members = donor["member-inventory.json"].get("members")
    need(type(members) is list and len(members) == FULL_PROGRESS_DONOR_MEMBER_COUNT
         and donor["member-inventory.json"].get("regular_members") == FULL_PROGRESS_DONOR_MEMBER_COUNT
         and donor["member-inventory.json"].get("status") ==
             "COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY",
         "Original complete donor custody differs")
    by_path = {}
    for member in members:
        need(type(member) is dict and type(member.get("path")) is str
             and member["path"] not in by_path, "Duplicate original donor member")
        by_path[member["path"]] = member
    for name, item in FULL_PROGRESS_DONOR["files"].items():
        if item["original_member"] is not None:
            member = by_path.get(item["original_member"], {})
            need(triple(member.get("complete_body", {})) == pins[name]
                 and member.get("member_read_status") == "COMPLETE_SIZE_CRC_HASH_READBACK",
                 "Donor record is not the exact retained member: " + name)
    donor_before, donor_runtime = donor["source-before.json"], donor["runtime-preparation.json"]
    summary = {key: value for key, value in old["source"].items()
               if key not in ("tracked_inventory", "native_inputs",
                              "mathematical_inputs", "source_modules_sha256")}
    donor_context = donor_before["provider_context"]
    need(donor_before.get("status") == "ready-for-full-verification"
         and donor_before.get("source") == summary
         and donor_before.get("runtime") == FULL_PROGRESS_DONOR["runtime_key"]
         and donor_before.get("runtime_receipt") == pair(pins["runtime-preparation.json"])
         and donor_context.get("GITHUB_SHA") == FULL_PROGRESS_DONOR["controller_commit"]
         and donor_context.get("GITHUB_RUN_ID") == FULL_PROGRESS_DONOR["run_id"]
         and donor_context.get("GITHUB_RUN_ATTEMPT") == str(FULL_PROGRESS_DONOR["attempt"])
         and donor_context.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and donor_context.get("GITHUB_JOB") == "native"
         and donor_context.get("P196_CANDIDATE_COMMIT") == BASE_COMMIT
         and donor_context.get("P196_CANDIDATE_TREE") == BASE_TREE,
         "Original failed donor source/runtime/provider binding differs")
    failed, saved = donor["canonical-verification.json"], donor["cache-save-phase.json"]
    need(failed.get("run") == saved.get("run") == donor_context
         and failed.get("status") == "timed-out" and failed.get("returncode") == -9
         and failed.get("runner_exit_code") == 124 and failed.get("timeout_seconds") == 18480
         and failed.get("interruption_signal") is None
         and saved.get("status") == "passed" and saved.get("returncode") == 0
         and saved.get("runner_exit_code") == 0 and saved.get("interruption_signal") is None,
         "Original failed donor or successful progress-save phase was relabelled")
    report = donor["final-verification.json"]
    need(report.get("status") == "incomplete" and report.get("mode") == "full"
         and report.get("source_commit") == BASE_COMMIT
         and report.get("source_modules_sha256") == old["source"]["source_modules_sha256"]
         and set(report.get("phases", {})) == {"rules"}
         and report["phases"]["rules"].get("status") == "passed"
         and donor["cache-save-guard.json"].get("status") == "source-bound-progress-preserved"
         and donor["cache-save-guard.json"].get("marker") == FULL_PROGRESS_DONOR["marker"]
         and donor["cache-save-guard.json"].get("native_acceptance") == "not-asserted"
         and donor["job-outcomes.json"]["steps"]["cache_save"]["outcome"] == "success"
         and donor["job-outcomes.json"]["steps"]["canonical_gate"]["outcome"] == "failure",
         "Failed original report/progress custody must retain its actual status")
    need(original_runtime(donor_runtime, COMPILER_POLICY) == FULL_PROGRESS_DONOR["runtime_key"]
         and original_runtime(runtime, COMPILER_POLICY) == FULL_PROGRESS_DONOR["runtime_key"]
         and donor_runtime.get("replay_cache", {}).get("action") == "fresh-ledger-required"
         and donor_runtime["replay_cache"].get("previous_binding_matches") is False
         and donor_runtime.get("compiler_policy_transition", {}).get("inherited_replay_acceptance") is False,
         "Official compiler/checker policy differs from the exact donor")
    marker_name = "p196-final-source-cache.json"
    runtime_name = "p196-runtime-binding.json"
    ledger_name = "kernel-replay-ok.json"
    marker_raw, census_raw = (actual["progress-restored-cache-marker.json"],
                              actual["progress-restored-census.json"])
    need(len(actual["cache-source-check.json"]) <= 1024 * 1024
         and len(marker_raw) <= 16 * 1024 * 1024 and len(census_raw) <= 16 * 1024 * 1024
         and pair(identity(marker_raw)) == FULL_PROGRESS_DONOR["marker"],
         "The exact saved marker or bounded compact preflight differs")
    marker, census = parse(marker_raw), parse(census_raw)
    need(set(marker) == {"schema_version", "source", "runtime", "contents", "native_acceptance"}
         and marker.get("schema_version") == 1
         and marker.get("source") == donor_before["cache_source"]
         and marker.get("runtime") == FULL_PROGRESS_DONOR["runtime_key"]
         and marker.get("native_acceptance") ==
             "not-asserted; inspect original full report and final receipt"
         and marker.get("contents") == census
         and set(census) == {"files", "directories"},
         "Original complete marker/source/runtime/census correspondence differs")
    files, directories = census["files"], census["directories"]
    need(type(files) is dict and 0 < len(files) <= 65536
         and type(directories) is list and 0 < len(directories) <= 65536
         and all(type(name) is str for name in directories)
         and directories == sorted(set(directories)) and "build" in directories
         and runtime_name in files,
         "Original complete restored census shape differs")
    for name in list(files) + directories:
        need(type(name) is str and len(name.encode()) <= 4096
             and not name.startswith("/") and "\\" not in name
             and all(part not in ("", ".", "..") for part in name.split("/"))
             and (name == "build" or name.startswith("build/")
                  or name in (runtime_name, ledger_name)),
             "Restored census contains an invalid path")
    need(all(name == "build" or name.startswith("build/") for name in directories),
         "Restored directory census extends beyond the build tree")
    total = 0
    for name, item in files.items():
        need(type(item) is dict and set(item) == {"sha256", "bytes", "mode"}
             and type(item["bytes"]) is int and 0 <= item["bytes"] <= 2 * 1024 ** 3
             and type(item["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
             and type(item["mode"]) is str and re.fullmatch(r"0o[0-7]{1,4}", item["mode"])
             and name not in directories,
             "Restored file/mode identity is incomplete")
        total += item["bytes"]
    need(total <= 64 * 1024 ** 3, "Restored census exceeds its unchanged producer bound")
    has_ledger = ledger_name in files
    need((FULL_OPTIONAL_ORIGINAL_ROLE in actual) == has_ledger,
         "The original ledger role must exist exactly when the authenticated census lists it")
    retained = {marker_name: identity(marker_raw)}
    for name in (runtime_name, ledger_name):
        if name in files:
            raw = actual["progress-restored-" + name]
            need(len(raw) <= 16 * 1024 * 1024
                 and pair(identity(raw)) == pair(files[name]),
                 "Complete retained runtime/ledger bytes differ from the original census")
            retained[name] = identity(raw)
    previous = parse(actual["progress-restored-" + runtime_name])
    need(previous == donor_runtime["replay_cache"]["expected"],
         "Preserved donor runtime binding is not the authenticated original")
    expected_build = {"files": {name: item for name, item in files.items()
                                 if name.startswith("build/")},
                      "directories": directories}
    build_digest = fingerprint(expected_build)
    metadata = validate_full_progress_metadata(actual, before, source_root)
    progress = {
        "schema": "p196.same-policy-full-progress.restored-build.v1",
        "preserved_originals": retained, "observed_census": identity(census_raw),
        "build_census_sha256": build_digest,
        "restored_file_count": len(files), "restored_file_bytes": total,
        "retired_metadata": [name for name in (ledger_name, runtime_name, marker_name)
                             if name in retained],
        "build_artifacts_preserved": True, "inherited_replay_acceptance": False,
        "native_acceptance": False, "donor": FULL_PROGRESS_DONOR,
        "donor_record_pins": pins, "metadata": metadata,
    }
    binding_pin = identity(binding_raw)
    need(cache.get("schema_version") == 1
         and cache.get("action") == "same-policy-compilation-progress-fresh-replay-required"
         and cache.get("source") == summary
         and cache.get("cache_source") == {
             "binding_sha256": binding_pin["sha256"], "candidate_commit": BASE_COMMIT,
             "candidate_tree": BASE_TREE,
             "tracked_fingerprint_sha256": binding["source"]["tracked_fingerprint_sha256"],
             "mathematical_fingerprint_sha256": binding["source"]["mathematical_fingerprint_sha256"],
             "cache_epoch": binding["cache_epoch"]}
         and before.get("cache_source") == cache.get("cache_source")
         and cache.get("previous_marker") == identity(marker_raw)
         and cache.get("compiler_policy") == COMPILER_POLICY
         and cache.get("policy_binding") == binding_pin
         and cache.get("native_verification") == "not-run"
         and cache.get("main_updated") is False
         and cache.get("compilation_progress") == progress,
         "Original same-policy build-only transition differs")
    triple(cache["root_policy_authorization"])
    setup = runtime["compiler_policy_transition"]
    need(setup == {
             "status": "AUTHORIZED_SAME_POLICY_BUILD_PROGRESS_RUNTIME_SETUP",
             "binding": binding_pin, "preflight": identity(actual["cache-source-check.json"]),
             "root_authorization": cache["root_policy_authorization"],
             "compiler_policy": COMPILER_POLICY,
             "restored_build_census_sha256": build_digest,
             "preserved_originals": retained, "inherited_replay_acceptance": False,
             "native_acceptance": False},
         "Actual runtime did not consume the exact authenticated build-only transition")
    replay = runtime["replay_cache"]
    need(replay.get("action") == "fresh-ledger-required"
         and replay.get("previous_binding_matches") is False
         and replay.get("previous_binding_parse_error") is None
         and replay.get("retained_previous_binding") is None
         and replay.get("canonical_ledger_entries_rewritten") is False
         and "ledger_before" not in replay and "retained_ledger" not in replay
         and replay.get("expected") == previous,
         "Continuation must start with fresh replay accounting and zero inherited credit")
    validate_full_current_policy_tests(actual, before, source_root)


def require_bound_full_scope():
    need(all(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value)
             for value in (BASE_COMMIT, BASE_TREE)),
         "Final repaired FULL source literals remain unbound")
    ceilings = {"tracked_files": 65536, "native_inputs": 16384, "mathematical_inputs": 16384,
                "registry_fragments": 2048, "active_modules": 8192,
                "registered_projects": 2048, "registered_endpoints": 65536}
    need(set(FULL_SOURCE_COUNTS) == set(ceilings)
         and all(type(FULL_SOURCE_COUNTS[name]) is int and 0 < FULL_SOURCE_COUNTS[name] <= limit
                 for name, limit in ceilings.items())
         and (FULL_MODULES, FULL_INPUTS, FULL_PROJECTS, FULL_ENDPOINTS) ==
             tuple(FULL_SOURCE_COUNTS[name] for name in
                   ("active_modules", "mathematical_inputs", "registered_projects", "registered_endpoints"))
         and FULL_COVERAGE == {"active_modules": FULL_MODULES, "mathematical_inputs": FULL_INPUTS,
                               "registered_projects": FULL_PROJECTS, "endpoint_entries": FULL_ENDPOINTS},
         "Complete final source-count literals remain unbound or inconsistent")


def validate_full_fresh(actual, binding, binding_raw, cache, runtime, before, source_root):
    """Validate the actual empty-cache fresh path; historical donors supply no credit."""
    state = binding["source"]
    summary = {key: value for key, value in state.items()
               if key not in ("tracked_inventory", "native_inputs",
                              "mathematical_inputs", "source_modules_sha256")}
    binding_pin = identity(binding_raw)
    need(len(actual["cache-source-check.json"]) <= 1024 * 1024
         and cache.get("schema_version") == 1 and cache.get("action") == "fresh-empty-project-cache"
         and cache.get("source") == summary and cache.get("previous_marker") is None
         and cache.get("cache_source") == {
             "binding_sha256": binding_pin["sha256"], "candidate_commit": BASE_COMMIT,
             "candidate_tree": BASE_TREE,
             "tracked_fingerprint_sha256": state["tracked_fingerprint_sha256"],
             "mathematical_fingerprint_sha256": state["mathematical_fingerprint_sha256"],
             "cache_epoch": binding["cache_epoch"]}
         and before.get("cache_source") == cache["cache_source"]
         and cache.get("compiler_policy") == COMPILER_POLICY
         and cache.get("policy_binding") == binding_pin
         and cache.get("native_verification") == "not-run" and cache.get("main_updated") is False
         and "compilation_progress" not in cache,
         "Original exact fresh empty-cache source admission differs")
    triple(cache["root_policy_authorization"])
    need(runtime.get("compiler_policy_transition") == {
             "status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
             "binding": binding_pin, "preflight": identity(actual["cache-source-check.json"]),
             "root_authorization": cache["root_policy_authorization"],
             "compiler_policy": COMPILER_POLICY, "inherited_replay_acceptance": False,
             "native_acceptance": False},
         "Runtime did not consume the exact fresh empty-cache preflight")
    replay = runtime["replay_cache"]
    expected = {
        "schema_version": 2, "compiler_policy": COMPILER_POLICY, "toolchain": TOOLCHAIN,
        "lean_commit": LEAN_COMMIT, "checker_commit": CHECKER_COMMIT,
        "lean_native_sha256": runtime["lean"]["native"]["sha256"],
        "checker_native_sha256": runtime["checker_native"]["sha256"],
        "verifier_sha256": FULL_IDENTITY_SUPPORT["tools/verify.py"],
        "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)"}
    need(replay.get("action") == "fresh-ledger-required"
         and replay.get("previous_binding_matches") is False
         and replay.get("previous_binding_parse_error") is None
         and replay.get("retained_previous_binding") is None
         and replay.get("canonical_ledger_entries_rewritten") is False
         and "ledger_before" not in replay and "retained_ledger" not in replay
         and replay.get("expected") == expected,
         "Every current module must start with zero inherited replay acceptance")
    tests = parse(actual["compiler-policy-tests.json"])
    need(tests.get("schema") == "p196.compiler-policy.synthetic-tests.v1"
         and tests.get("synthetic_only") is True and tests.get("status") == "passed"
         and tests.get("expected_count") == tests.get("actual_count") == 40
         and type(tests.get("selected_tests")) is list
         and len(tests["selected_tests"]) == len(set(tests["selected_tests"])) == 40
         and all(type(name) is str for name in tests["selected_tests"])
         and all(tests.get(key) == [] for key in
                 ("failures", "errors", "skips", "expected_failures", "unexpected_successes"))
         and tests.get("network_calls") == tests.get("native_invocations") == 0
         and tests.get("production_approval") is False and tests.get("native_acceptance") is False,
         "All actual finite producer regression cases must pass without omissions")
    test_phase = parse(actual["compiler-policy-tests-phase.json"])
    log = test_phase.get("log", {})
    test_log_pin = identity(actual["compiler-policy-tests-phase.log"])
    need(test_phase.get("phase") == "compiler-policy-tests-phase"
         and test_phase.get("status") == "passed"
         and type(test_phase.get("returncode")) is int and test_phase["returncode"] == 0
         and type(test_phase.get("runner_exit_code")) is int and test_phase["runner_exit_code"] == 0
         and test_phase.get("timeout_seconds") == 45
         and test_phase.get("argv_exact") is True
         and test_phase.get("run") == before["provider_context"]
         and test_phase.get("interruption_signal") is None
         and not test_phase.get("evidence_finalization_errors")
         and not test_phase.get("terminated_remaining_descendants")
         and log.get("path") == "compiler-policy-tests-phase.log"
         and log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True
         and log.get("bytes") == log.get("stream_bytes") == test_log_pin["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == test_log_pin["sha256"],
         "Actual pre-checkout non-native regression phase/log differs")
    context, candidate = before["provider_context"], {"commit": BASE_COMMIT, "tree": BASE_TREE}
    for name, budget in (("cache-preflight", 210), ("runtime-setup", 540), ("source-before-phase", 210)):
        original_phase(parse(actual[name + ".json"]), actual[name + ".log"],
                       name, budget, context, candidate, expected_cwd=source_root)


def validate_full_current_policy_tests(actual, before, source_root):
    """Preserve the complete current 40-case and setup-phase admission."""
    tests = parse(actual["compiler-policy-tests.json"])
    need(tests.get("schema") == "p196.compiler-policy.synthetic-tests.v1"
         and tests.get("synthetic_only") is True and tests.get("status") == "passed"
         and tests.get("expected_count") == tests.get("actual_count") == 40
         and type(tests.get("selected_tests")) is list
         and len(tests["selected_tests"]) == len(set(tests["selected_tests"])) == 40
         and all(type(name) is str for name in tests["selected_tests"])
         and all(tests.get(key) == [] for key in
                 ("failures", "errors", "skips", "expected_failures", "unexpected_successes"))
         and tests.get("network_calls") == tests.get("native_invocations") == 0
         and tests.get("production_approval") is False and tests.get("native_acceptance") is False,
         "All actual finite producer regression cases must pass without omissions")
    test_phase = parse(actual["compiler-policy-tests-phase.json"])
    log = test_phase.get("log", {})
    test_log_pin = identity(actual["compiler-policy-tests-phase.log"])
    need(test_phase.get("phase") == "compiler-policy-tests-phase"
         and test_phase.get("status") == "passed"
         and type(test_phase.get("returncode")) is int and test_phase["returncode"] == 0
         and type(test_phase.get("runner_exit_code")) is int and test_phase["runner_exit_code"] == 0
         and test_phase.get("timeout_seconds") == 45
         and test_phase.get("argv_exact") is True
         and test_phase.get("run") == before["provider_context"]
         and test_phase.get("interruption_signal") is None
         and not test_phase.get("evidence_finalization_errors")
         and not test_phase.get("terminated_remaining_descendants")
         and log.get("path") == "compiler-policy-tests-phase.log"
         and log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True
         and log.get("bytes") == log.get("stream_bytes") == test_log_pin["bytes"]
         and log.get("sha256") == log.get("stream_sha256") == test_log_pin["sha256"],
         "Actual pre-checkout non-native regression phase/log differs")
    context, candidate = before["provider_context"], {"commit": BASE_COMMIT, "tree": BASE_TREE}
    for name, budget in (("cache-preflight", 210), ("runtime-setup", 540), ("source-before-phase", 210)):
        original_phase(parse(actual[name + ".json"]), actual[name + ".log"],
                       name, budget, context, candidate, expected_cwd=source_root)


def validate_full_build_streams(actual, report, validated, source_root):
    raw = actual["native-build-capture.json"]
    need(len(raw) <= 262144, "Native build capture receipt exceeds its finite bound")
    capture = parse(raw)
    need(capture == report["phases"]["build"].get("complete_streams")
         and capture.get("schema") == "p196.native-build.complete-streams.v1"
         and capture.get("status") == "COMPLETE_NATIVE_BUILD_STREAMS"
         and capture.get("complete") is True and capture.get("overflow") is False
         and capture.get("errors") == [] and capture.get("process_started") is True
         and type(capture.get("returncode")) is int and capture["returncode"] == 0
         and capture.get("argv") == ["lake", "build"] and capture.get("argv_exact") is True
         and capture.get("cwd") == str(Path(source_root) / "lean")
         and capture.get("maximum_combined_bytes") == 16 * 1024 * 1024
         and capture.get("native_acceptance") is False
         and set(capture.get("streams", {})) == {"stdout", "stderr"},
         "Actual complete FULL build stream capture differs")
    summary = validated["native_build_streams"]
    need(summary.get("complete") is True
         and summary.get("maximum_combined_bytes") == 16 * 1024 * 1024
         and triple(summary["receipt"]) == identity(raw),
         "Original validator did not retain the exact complete capture receipt")
    total = 0
    for name in ("stdout", "stderr"):
        data = actual["native-build." + name]
        pin = identity(data)
        need(capture["streams"][name] == {"path": "native-build." + name, **pin}
             and triple(summary[name]) == pin,
             "Original complete native build stream bytes differ: " + name)
        total += len(data)
    need(type(capture.get("retained_bytes")) is int
         and capture["retained_bytes"] == total <= 16 * 1024 * 1024,
         "Complete native build stream total exceeds its unchanged finite capture bound")


def validate_full_input(full, admission):
    require_bound_full_scope()
    need(full.get("source_commit") == BASE_COMMIT and full.get("source_tree") == BASE_TREE
         and full.get("producer_manifest") == FULL_PRODUCER_MANIFEST
         and full.get("producer_contract") == FULL_PRODUCER_CONTRACT,
         "Exact fresh-replay complete-source FULL contract required")
    report_raw = bound(full["report"], MAX_JSON)
    report = parse(report_raw)
    binding_raw = bound(full["source_binding"], MAX_JSON)
    binding = parse(binding_raw)
    need(binding.get("schema_version") == 1
         and binding.get("candidate_commit") == BASE_COMMIT
         and binding.get("candidate_tree") == BASE_TREE
         and binding.get("control_files") == FULL_CONTROL_FILES
         and binding.get("cache_epoch") == "compiler_j1_fresh_replay_v1"
         and binding.get("runtime_contract", {}).get("compiler_policy") == COMPILER_POLICY,
         "Original FULL source/control/policy binding differs")
    state = binding["source"]
    base_inputs = validate_original_input_map(state["mathematical_inputs"])
    native_names = set(base_inputs) | set(FULL_IDENTITY_SUPPORT) | {".gitattributes"}
    need(state["native_inputs"] == {
             name: state["tracked_inventory"][name] for name in sorted(native_names)},
         "Original FULL native domain must preserve every mathematical and side input")
    counts = state["counts"]
    need(counts.get("tracked_files") == len(state["tracked_inventory"])
         and counts.get("native_inputs") == len(state["native_inputs"])
         and counts.get("mathematical_inputs") == len(base_inputs)
         and state.get("tracked_fingerprint_sha256") == fingerprint(state["tracked_inventory"])
         and state.get("native_fingerprint_sha256") == fingerprint(state["native_inputs"]),
         "Original complete source inventory/count fingerprints differ")
    need(all(counts.get(k) == v for k, v in FULL_SOURCE_COUNTS.items())
         and state.get("mathematical_fingerprint_sha256") == fingerprint(base_inputs)
         and state.get("toolchain") == TOOLCHAIN,
         "Original full mathematical universe/counts differ")
    execution = binding["compiler_policy_execution"]
    need(execution == {
             "schema": "p196.compiler-policy.same-policy-full-continuation.v1",
             "mode": "same-policy-build-progress",
             "source_state_sha256": fingerprint(state), "donor": FULL_PROGRESS_DONOR,
             "cache_restore_allowed": True, "cache_fallback_allowed": False,
             "compilation_progress_only": True, "inherited_replay_acceptance": False,
             "fresh_official_replays_required": FULL_MODULES,
             "accepted_unchanged_count_required": 0,
             "prior_probe_success_required": False, "native_acceptance": False},
         "Original exact same-source build-progress execution binding differs")
    originals = full["original_evidence"]
    need(isinstance(originals, dict) and set(originals) == FULL_ORIGINAL_ROLES |
         ({FULL_OPTIONAL_ORIGINAL_ROLE} if FULL_OPTIONAL_ORIGINAL_ROLE in originals else set()),
         "Complete finite original FULL evidence roles required")
    need(sum(triple(d)["bytes"] for d in originals.values()) <= MAX_INPUT,
         "Complete original FULL evidence exceeds finite total bound")
    actual = {role: bound(desc, MAX_INPUT if role == "original-zip" else MAX_JSON)
              for role, desc in originals.items()}
    ci = full["ci"]
    need(ci.get("mode") == "full" and full.get("run_id") == ci.get("run_id")
         and full.get("attempt") == ci.get("attempt"),
         "Original full provider selectors differ")
    provider = original_provider(actual, ci, BASE_COMMIT, BASE_TREE)
    before = parse(actual["source-before.json"])
    after = parse(actual["final-full-gate.json"])
    runtime = parse(actual["runtime/runtime-preparation.json"])
    phase = parse(actual["canonical-verification.json"])
    cache = parse(actual["cache-source-check.json"])
    runtime_key = original_runtime(runtime, COMPILER_POLICY)
    source_summary = {key: value for key, value in state.items()
                      if key not in ("tracked_inventory", "mathematical_inputs",
                                     "source_modules_sha256", "native_inputs")}
    context = before["provider_context"]
    need(context.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and context.get("GITHUB_SHA") == ci["controller_commit"]
         and context.get("GITHUB_RUN_ID") == str(ci["run_id"])
         and context.get("GITHUB_RUN_ATTEMPT") == str(ci["attempt"])
         and context.get("P196_CANDIDATE_COMMIT") == BASE_COMMIT
         and context.get("P196_CANDIDATE_TREE") == BASE_TREE
         and isinstance(context.get("GITHUB_JOB"), str) and context["GITHUB_JOB"],
         "Original source-before provider context differs")
    need(before.get("status") == "ready-for-full-verification"
         and before.get("source") == after.get("source") == source_summary
         and before.get("runtime") == runtime_key
         and before.get("runtime_receipt") == pair(identity(actual["runtime/runtime-preparation.json"]))
         and before.get("native_verification") == "not-run"
         and before.get("main_updated") is False,
         "Actual original source/runtime before/after equality differs")
    need(after.get("schema_version") == 1
         and after.get("status") == "passed-final-integrated-full-verification"
         and after.get("candidate_commit") == BASE_COMMIT
         and after.get("candidate_tree") == BASE_TREE
         and after.get("provider_context") == context
         and after.get("source_before") == pair(identity(actual["source-before.json"]))
         and after.get("runtime_receipt") == pair(identity(actual["runtime/runtime-preparation.json"]))
         and after.get("phase_receipt") == pair(identity(actual["canonical-verification.json"]))
         and after.get("raw_report") == pair(identity(report_raw))
         and after.get("raw_report_modified") is False and after.get("main_updated") is False
         and after.get("compiler_policy") == COMPILER_POLICY
         and after.get("fresh_official_kernel_replays") == FULL_MODULES
         and after.get("accepted_unchanged_replays") == 0,
         "Original final FULL gate did not pass the exact fresh scope")
    validated = after["validated_report"]
    source_root = validated["candidate"]["root"]
    need(isinstance(source_root, str) and Path(source_root).is_absolute()
         and validated["candidate"].get("commit") == BASE_COMMIT
         and validated["candidate"].get("tree") == BASE_TREE
         and validated.get("schema") == "p196.final-integrated-full.report-validation.v1"
         and validated.get("status") == "passed" and validated.get("mode") == "full"
         and validated.get("coverage") == FULL_COVERAGE
         and validated.get("original_report_untouched") is True
         and validated.get("validation_performed_native_execution") is False
         and validated.get("projects_without_endpoints") == [],
         "Original complete-source validation scope differs")
    validate_full_progress(actual, binding, binding_raw, cache, runtime, before, source_root)
    validate_full_build_streams(actual, report, validated, source_root)
    original_phase(phase, actual["canonical-verification.log"],
                   "canonical-verification", 18480, context, provider["candidate"],
                   [before["python_executable"], "-B", "tools/verify.py", "--report-json",
                    validated["report"]["path"]], source_root)
    for key, raw in (("report", report_raw),
                     ("phase_receipt", actual["canonical-verification.json"]),
                     ("phase_log", actual["canonical-verification.log"]),
                     ("runtime_receipt", actual["runtime/runtime-preparation.json"])):
        need(pair(validated[key]) == pair(identity(raw)),
             "Original validator identity differs: " + key)
    need(actual["canonical-verification.log"].splitlines()
         and actual["canonical-verification.log"].splitlines()[-1] == b"ALL CHECKS PASSED",
         "Complete original full log lacks its final completion marker")
    need(report.get("status") == "passed" and report.get("errors") == []
         and report.get("mode") == "full" and report.get("source_commit") == BASE_COMMIT
         and report.get("source_modules_sha256") == state["source_modules_sha256"]
         and report.get("requested_build_modules") == sorted(state["source_modules_sha256"])
         and report.get("registered_projects") == FULL_PROJECTS
         and report.get("registered_endpoint_entries") == FULL_ENDPOINTS
         and report.get("registry_sha256") == state["registry_sha256"]
         and report.get("compiler_version") == runtime["lean"]["version"]
         and report.get("verification_script_sha256") == FULL_IDENTITY_SUPPORT["tools/verify.py"]
         and report.get("verification_support_sha256") == {
             Path(path).name: digest for path, digest in FULL_IDENTITY_SUPPORT.items()
             if path != "tools/verify.py"}
         and set(report.get("allowed_axioms", [])) == STANDARD_AXIOMS,
         "Original full report/source snapshot differs")
    replay = report["phases"]["kernel_replay"]
    need(replay.get("module_count") == replay.get("requested_replay_count") == FULL_MODULES
         and replay.get("accepted_unchanged_count") == replay.get("incomplete_count") == 0
         and set(replay["accepted_module_keys"]) == set(state["source_modules_sha256"])
         and validated.get("kernel_replay") == {
             key: replay[key] for key in ("module_count", "accepted_unchanged_count",
                                         "requested_replay_count", "incomplete_count")},
         "Original complete fresh replay was not established")
    final_phase = parse(actual["final-report-binding.json"])
    original_phase(final_phase, actual["final-report-binding.log"],
                   "final-report-binding", 270, context, provider["candidate"],
                   expected_cwd=source_root)
    need(datetime.datetime.fromisoformat(final_phase["started_at"]) >=
         datetime.datetime.fromisoformat(phase["finished_at"]),
         "Completed final binding phase does not follow the native phase")
    for key, raw in actual.items():
        if key.startswith("literal-audit-originals/"):
            need(identity(raw) == FULL_LITERAL_ORIGINALS[key],
                 "Retained historical literal source changed: " + key)
    validate_full_literal_evidence(actual, before, after, state, context,
                                   provider["candidate"], source_root, phase)
    accepted = {"run_id": full["run_id"], "source_commit": BASE_COMMIT,
                "source_tree": BASE_TREE, "report": triple(full["report"]),
                "source_binding": triple(full["source_binding"]), "ci": ci,
                "original_evidence": {key: triple(value) for key, value in originals.items()},
                "independent_acceptance": triple(full["independent_acceptance"]),
                "native_evidence_accepted": True, "fresh_official_replays": FULL_MODULES,
                "accepted_unchanged_replays": 0, "compiler_policy": COMPILER_POLICY}
    need(admission.get("admitted_full") == accepted,
         "Genuine Root acceptance of these complete original FULL bytes required")
    need(isinstance(parse(bound(full["independent_acceptance"], MAX_JSON)), dict),
         "Bound independent actual FULL acceptance is required")
    return {"report": report, "report_raw": report_raw, "binding": binding,
            "base_inputs": base_inputs, "originals": actual,
            "before": before, "after": after, "runtime": runtime,
            "validated": validated, "acceptance": accepted}


def original_projection_inputs(full):
    state = full["binding"]["source"]
    result = {}
    names = set(full["base_inputs"]) | set(FULL_IDENTITY_SUPPORT)
    for path in sorted(names):
        row = state["tracked_inventory"][path]
        need(row.get("mode") in ("100644", "100755")
             and state["native_inputs"].get(path) == row,
             "Original baseline input mode/ownership differs: " + path)
        if path in full["base_inputs"]:
            need(row.get("blob") == full["base_inputs"][path],
                 "Original mathematical input differs: " + path)
        else:
            need(row.get("sha256") == FULL_IDENTITY_SUPPORT[path],
                 "Original read-only consumer identity support differs: " + path)
        result[path] = {"mode": row["mode"], **triple({
            "bytes": row["bytes"], "sha256": row["sha256"], "git_blob": row["blob"]})}
    need(len(result) == FULL_INPUTS + len(FULL_IDENTITY_SUPPORT),
         "Complete typed baseline projection required")
    return result


def projection_census(root):
    files, directories, total = {}, set(), 0
    for parent, dirs, names in os.walk(root, followlinks=False):
        clock()
        parent = real_path(parent, directory=True)
        need(".git" not in dirs and ".lake" not in dirs and "__pycache__" not in dirs,
             "A projected source tree contains executable/cache metadata")
        for name in dirs:
            child = real_path(parent / name, directory=True)
            directories.add(child.relative_to(root).as_posix())
        for name in names:
            path = parent / name
            rel = relative(path.relative_to(root).as_posix())
            _, pin, info = read_file(path, MAX_FILE_BYTES, collect=False)
            mode = stat.S_IMODE(info.st_mode)
            need(mode in (0o644, 0o755), "Projection file mode differs")
            files[rel] = {**pin, "mode": "100755" if mode == 0o755 else "100644"}
            total += pin["bytes"]
            need(len(files) <= FULL_INPUTS + len(FULL_IDENTITY_SUPPORT)
                 and total <= MAX_SOURCE_BYTES,
                 "Projection exceeds complete finite source bounds")
    return {"files": files, "directories": sorted(directories), "bytes": total}


def copy_projection_file(source, destination, root, expected):
    source = real_path(source)
    before = source.lstat()
    wanted_mode = 0o755 if expected["mode"] == "100755" else 0o644
    need(stat.S_IMODE(before.st_mode) == wanted_mode
         and before.st_size == expected["bytes"] <= MAX_FILE_BYTES,
         "Projection source mode/size differs")
    destination = parents_owned(destination, root)
    input_fd = os.open(source, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    output_fd = None
    try:
        opened = os.fstat(input_fd)
        need(stat_key(opened) == stat_key(before), "Projection source changed before read")
        output_fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL
                            | os.O_NOFOLLOW | os.O_CLOEXEC, wanted_mode)
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
        size = 0
        while True:
            clock()
            block = os.read(input_fd, 1024 * 1024)
            if not block:
                break
            size += len(block)
            need(size <= expected["bytes"], "Projection source grew")
            sha.update(block)
            git.update(block)
            view = memoryview(block)
            while view:
                count = os.write(output_fd, view)
                need(count > 0, "Short projection write")
                view = view[count:]
        need({"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
             == triple(expected), "Projection source whole identity differs")
        need(stat_key(os.fstat(input_fd)) == stat_key(opened)
             and stat_key(source.lstat()) == stat_key(opened),
             "Projection source changed during copy")
        os.fchmod(output_fd, wanted_mode)
        os.fsync(output_fd)
    finally:
        if output_fd is not None:
            os.close(output_fd)
        os.close(input_fd)
    fsync_directory(destination.parent)
    _, actual, info = read_file(destination, MAX_FILE_BYTES, collect=False)
    need(actual == triple(expected) and stat.S_IMODE(info.st_mode) == wanted_mode,
         "Projection complete literal readback differs")


def create_baseline_projection(full, current_inputs):
    expected = original_projection_inputs(full)
    need(all(BEFORE["files"].get(path) == item for path, item in expected.items()),
         "Current candidate changed an original full-baseline byte or mode")
    need(set(full["base_inputs"]) <= set(current_inputs),
         "A full-baseline mathematical input is missing from the current candidate")
    root = Path(BINDING["private_runtime_root"]) / "baseline-input-projection"
    need(root.parent == Path(BINDING["private_runtime_root"])
         and root != REPO and root != OUT
         and not root.is_relative_to(REPO) and not root.is_relative_to(OUT)
         and not REPO.is_relative_to(root) and not OUT.is_relative_to(root)
         and not root.exists() and not root.is_symlink(),
         "A fresh disjoint owned baseline projection is required")
    expected_bytes = sum(item["bytes"] for item in expected.values())
    space = os.statvfs(root.parent)
    need(expected_bytes <= MAX_SOURCE_BYTES
         and space.f_bavail * space.f_frsize >= expected_bytes + 128 * 1024 * 1024,
         "Insufficient bounded space for the exact baseline projection")
    root.mkdir(mode=0o700)
    real_path(root, directory=True)
    need(root.stat().st_uid == os.getuid() and stat.S_IMODE(root.stat().st_mode) == 0o700,
         "Projection directory ownership differs")
    fsync_directory(root.parent)
    for path, item in sorted(expected.items()):
        copy_projection_file(REPO / path, root / path, root, item)
    census = projection_census(root)
    validate_census(census, expected)
    need(math_map(census) == full["base_inputs"],
         "Projected complete mathematical input map differs")
    extra = sorted(set(current_inputs) - set(full["base_inputs"]))
    tree, _ = tree_identities(expected)
    record = {
        "schema": "p196.native-packaging.exact-baseline-projection.v1",
        "classification": "IDENTITY_PROJECTION_NOT_NEW_NATIVE_VERIFICATION",
        "root": str(root), "original_source_commit": BASE_COMMIT,
        "original_source_tree": BASE_TREE, "projection_tree": tree,
        "original_source_binding": triple(BINDING["full"]["source_binding"]),
        "original_report": triple(BINDING["full"]["report"]),
        "complete_projection_tuples": expected,
        "mathematical_input_count": FULL_INPUTS,
        "read_only_identity_support": {
            path: expected[path] for path in sorted(FULL_IDENTITY_SUPPORT)},
        "projected_bytes": expected_bytes,
        "projected_input_fingerprint_sha256": fingerprint(full["base_inputs"]),
        "all_original_bytes_and_modes_match_current": True,
        "omitted_original_mathematical_inputs": [],
        "extra_current_mathematical_inputs_excluded": [
            {"path": path, **BEFORE["files"][path]} for path in extra],
        "extra_input_acceptance_from_projection": False,
        "original_checkout_reconstruction_claimed": False,
        "projected_tools_executed": False, "git_metadata_copied": False,
        "native_execution": False}
    document("baseline/projection-before.json", census)
    document("baseline/projection-correspondence.json", record)
    return root, census, record


def validate_full_canonical(value, raw, archive_pin, input_map):
    need(isinstance(value, dict) and value.get("schema") == 2
         and value.get("status") == "passed" and value.get("mode") == "full-evidence"
         and value.get("errors") == [] and value.get("extensions") == [],
         "Unchanged canonical full-baseline-only consumer did not pass")
    need(value.get("input_git_blob_sha1") == input_map
         and value["identity"]["input_fingerprint_sha256"] == fingerprint(input_map),
         "Canonical complete baseline mathematical map differs")
    baseline = value["baseline"]
    need(baseline.get("audited_commit") == baseline.get("source_commit") == BASE_COMMIT
         and baseline.get("ci") == BINDING["full"]["ci"]
         and baseline.get("mode") == "full"
         and baseline.get("archive_sha256") == archive_pin["sha256"]
         and baseline.get("report_sha256") == BINDING["full"]["report"]["sha256"]
         and "postprocessing_recovery" not in baseline,
         "Canonical successful full-baseline provenance differs")
    expected = {**FULL_COVERAGE, "unchanged_baseline_modules": FULL_MODULES,
                "new_modules": [], "extension_overlap_modules": [],
                "changed_registry_projects": [], "checked_extension_modules": 0,
                "extension_audited_projects": 0, "extension_audited_endpoint_entries": 0,
                "baseline_only_projects": FULL_PROJECTS,
                "baseline_only_endpoint_entries": FULL_ENDPOINTS}
    need(value.get("coverage") == expected and identity(raw)["bytes"] > 0,
         "Canonical full-baseline-only coverage differs")
    return value


def check_baseline_projection(full, archive_pin, current_inputs):
    root, before, correspondence = create_baseline_projection(full, current_inputs)
    verify_execution_sources()
    run_gate("baseline-full", [
        PYTHON, "-B", "tools/check_composed_evidence.py", "--root", str(root),
        "--baseline", str(REPO / BASELINE_TAR), "--full-baseline-only", "--include-inputs"],
        GATE_SECONDS)
    raw = command_stdout("baseline-full")
    result = validate_full_canonical(parse(raw), raw, archive_pin, full["base_inputs"])
    after = projection_census(root)
    need(after == before, "The read-only canonical consumer changed the projection")
    document("baseline/projection-after.json", after)
    document("baseline/actual-full-only-consumer.json", {
        "schema": "p196.native-packaging.projected-full-consumer.v1",
        "projection_correspondence": identity(encoded(correspondence)),
        "canonical_stdout": identity(raw), "canonical_stdout_path": "commands/baseline-full.stdout",
        "original_stdout_preserved_whole": True,
        "mode": result["mode"], "coverage": result["coverage"],
        "native_execution": False, "later_input_acceptance": False})
    return result, raw


def extension_originals(extension):
    originals = extension["original_evidence"]
    required = set(THREE_ARTIFACT_ROLES) | {
        "provider-run", "provider-job", "original-zip", "member-manifest"}
    required |= {"controller/" + name for name in THREE_CONTROLLER_ROLES}
    need(isinstance(originals, dict) and required <= set(originals)
         and sum(triple(item)["bytes"] for item in originals.values()) <= MAX_INPUT,
         "Complete original three-module custody exceeds or omits its bound")
    runtime_raw = bound(originals["runtime/runtime-preparation.json"], MAX_JSON)
    runtime = parse(runtime_raw)
    commands = runtime.get("commands")
    need(isinstance(commands, list) and 0 < len(commands) <= 64,
         "Complete finite runtime command observations required")
    log_roles = set()
    for index, item in enumerate(commands, 1):
        name = "runtime/runtime-command-" + format(index, "03d") + ".log"
        need(item.get("log") == Path(name).name and item.get("status") == "passed"
             and type(item.get("returncode")) is int and item["returncode"] == 0
             and isinstance(item.get("argv"), list) and item["argv"]
             and isinstance(item.get("cwd"), str) and Path(item["cwd"]).is_absolute(),
             "An original runtime command is incomplete")
        log_roles.add(name)
    need(set(originals) == required | log_roles,
         "Three-module original roles differ from the producer contract")
    actual = {name: bound(desc, MAX_INPUT if name == "original-zip" else MAX_JSON)
              for name, desc in originals.items()}
    for item in commands:
        log = actual["runtime/" + item["log"]]
        need(item.get("log_bytes") == len(log)
             and item.get("log_sha256") == identity(log)["sha256"],
             "Complete original runtime-command log differs")
    return actual, runtime


def validate_three_controller(extension, actual, candidate):
    binding_raw = bound(extension["source_binding"], MAX_JSON)
    need(binding_raw == actual["controller/binding.json"],
         "Original producer binding custody differs")
    b = parse(binding_raw)
    need(b.get("schema") == "p196.one-low-three-native.binding.v1"
         and b.get("action") == "VERIFY_EXACT_FRESH_J1_THREE_NATIVE_DELTA"
         and b.get("owner") == THREE_OWNER and b.get("candidate") == candidate
         and candidate == THREE_CANDIDATE
         and b.get("candidate_source_review") == THREE_CANDIDATE_SOURCE_REVIEW
         and b.get("candidate_adoption") == THREE_CANDIDATE_ADOPTION
         and b.get("base") == {"commit": BASE_COMMIT, "tree": BASE_TREE}
         and b.get("guard") == THREE_GUARD
         and b.get("runtime_contract") == THREE_RUNTIME_CONTRACT
         and b.get("compiler_policy_execution") == THREE_POLICY_EXECUTION
         and b.get("component_source_reviews") == THREE_COMPONENT_REVIEWS,
         "Exact separately authorized changed-mode producer binding differs")
    controls = b["control_files"]
    need(set(controls) == set(THREE_STATIC_CONTROLS) | {"plan.json"}
         and all(controls[name] == value for name, value in THREE_STATIC_CONTROLS.items()),
         "Reviewed three-module control universe differs")
    need(identity(actual["controller/plan.json"]) == controls["plan.json"] == THREE_PLAN_ACTUAL
         and identity(actual["controller/selection.json"]) == THREE_SELECTION
         and actual["controller/selection.json"] == bound(extension["selection"], MAX_JSON)
         and identity(actual["controller/source-correspondence.json"]) == THREE_SOURCE_CORRESPONDENCE,
         "Original complete plan, selection or correspondence differs")
    plan = parse(actual["controller/plan.json"])
    need(plan.get("candidate_source") == candidate, "Original plan candidate differs")
    normalized = dict(plan, candidate_source={"commit": None, "tree": None})
    need(fingerprint(normalized) == THREE_PLAN_FINGERPRINT,
         "Producer plan changed beyond its two authorized candidate fields")
    for name, field in (("source-review.json", "source_review"),
                        ("input-review.json", "input_review"),
                        ("authority.json", "authority"),
                        ("lease-proof.json", "lease_proof"),
                        ("candidate-review.json", "candidate_source_review"),
                        ("candidate-adoption.json", "candidate_adoption")):
        need(identity(actual["controller/" + name]) == triple(b[field])
             and isinstance(parse(actual["controller/" + name]), dict),
             "Original controller DATA identity differs: " + name)
    need(identity(actual["controller/component-review-00.json"]) ==
         THREE_COMPONENT_REVIEWS[0]["review"],
         "Original independent component review differs")
    subject = {"guard": b["guard"], "control_files": controls,
               "source_components": [item["identity"] for item in plan["source_components"]],
               "component_source_reviews": b["component_source_reviews"],
               "action": b["action"], "runtime_contract": THREE_RUNTIME_CONTRACT,
               "compiler_policy_execution": THREE_POLICY_EXECUTION}
    source_review = parse(actual["controller/source-review.json"])
    need(source_review.get("schema") == "p196.one-low-three-native.source-review.v1"
         and source_review.get("status") == "APPROVED_SOURCE_ONLY"
         and source_review.get("reviewer_agent") == 301
         and source_review.get("subject") == subject,
         "Genuine original producer SOURCE approval differs")
    input_review = parse(actual["controller/input-review.json"])
    input_subject = {key: b[key] for key in (
         "action", "owner", "candidate", "base", "controller", "execution_slot",
         "guard", "control_files", "source_review", "component_source_reviews",
         "authority", "lease_proof", "runtime_contract", "compiler_policy_execution",
         "candidate_source_review", "candidate_adoption")}
    need(input_review.get("schema") == "p196.one-low-three-native.input-review.v1"
         and input_review.get("status") == "APPROVED_EXACT_NATIVE_DELTA_INPUT"
         and input_review.get("reviewer_agent") == 301
         and input_review.get("subject") == input_subject,
         "Genuine original producer INPUT approval differs")
    authority = parse(actual["controller/authority.json"])
    need(authority.get("schema") == "p196.one-low-three-native.execution-authorization.v1"
         and authority.get("executor") == THREE_OWNER
         and authority.get("repository") == "taco-jpg/p196-algorithm"
         and authority.get("action") == b["action"] and authority.get("candidate") == candidate
         and authority.get("guard") == THREE_GUARD
         and authority.get("plan") == controls["plan.json"]
         and authority.get("lease_proof") == b["lease_proof"]
         and authority.get("execution_slot") == b["execution_slot"]
         and authority.get("runtime_contract") == THREE_RUNTIME_CONTRACT
         and authority.get("compiler_policy_execution") == THREE_POLICY_EXECUTION
         and authority.get("single_run") is True and authority.get("attempt") == 1
         and authority.get("cache_restore_allowed") is False
         and authority.get("native_acceptance") is False
         and authority.get("lease_receipts_are_separate") is True,
         "Original finite changed-mode authority differs")
    return b, plan, authority


def validate_optional_extension(binding, admission, full):
    extension = binding.get("extension")
    if extension is None:
        need(admission.get("admitted_extensions") == [],
             "Unexpected later evidence acceptance")
        return None
    need(isinstance(extension, dict)
         and extension.get("producer_manifest") == THREE_PRODUCER_MANIFEST
         and triple(extension["producer_contract"]) == THREE_OUTPUT_CONTRACT
         and identity(bound(extension["producer_contract"], MAX_JSON)) == THREE_OUTPUT_CONTRACT
         and triple(extension["selection"]) == THREE_SELECTION
         and triple(extension["target_manifest"]) == THREE_TARGET_MANIFEST
         and identity(bound(extension["target_manifest"], MAX_JSON)) == THREE_TARGET_MANIFEST,
         "Exact source-reviewed new-three producer contract required")
    candidate = {"commit": extension["source_commit"], "tree": extension["source_tree"]}
    need(all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value)
             for value in candidate.values()),
         "Actual extension source identity remains unbound")
    actual, runtime = extension_originals(extension)
    b, plan, authority = validate_three_controller(extension, actual, candidate)
    report_raw = bound(extension["report"], MAX_JSON)
    need(report_raw == actual["delta-verification.json"],
         "Original changed report was rewritten or differs from custody")
    report = parse(report_raw)
    ci = extension["ci"]
    need(ci.get("mode") == "changed" and ci.get("attempt") == 1
         and extension.get("run_id") == ci.get("run_id")
         and extension.get("attempt") == ci.get("attempt"),
         "Exact original changed provider selectors required")
    original_provider(actual, ci, candidate["commit"], candidate["tree"])
    before = parse(actual["delta-source-before.json"])
    after = parse(actual["delta-source-after.json"])
    canonical = parse(actual["canonical-verification.json"])
    context = canonical["run"]
    need(context.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and context.get("GITHUB_SHA") == ci["controller_commit"]
         and context.get("GITHUB_RUN_ID") == str(ci["run_id"])
         and context.get("GITHUB_RUN_ATTEMPT") == str(ci["attempt"])
         and context.get("P196_CANDIDATE_COMMIT") == candidate["commit"]
         and context.get("P196_CANDIDATE_TREE") == candidate["tree"]
         and isinstance(context.get("GITHUB_JOB"), str) and context["GITHUB_JOB"],
         "Original extension phase/provider context differs")
    original_run = {key: context[key] for key in
                    ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
    for value, action, status in ((before, "before", "source-and-runtime-passed"),
                                  (after, "after", "changed-native-passed")):
        need(value.get("schema") == "p196.migrated-native-delta.check.v1"
             and value.get("action") == action and value.get("status") == status
             and value.get("candidate") == candidate and value.get("base") == b["base"]
             and value.get("binding") == triple(extension["source_binding"])
             and value.get("plan") == b["control_files"]["plan.json"]
             and value.get("run") == original_run and value.get("main_updated") is False
             and value.get("full_union_acceptance") is False
             and value.get("compiler_policy_execution") == THREE_POLICY_EXECUTION
             and value.get("source_component_reviews") == THREE_COMPONENT_REVIEWS
             and value.get("expected_selection") == {
                 "modules": THREE_MODULES, "projects": THREE_PROJECTS,
                 "delta_counts": THREE_DELTA_COUNTS, "current_counts": THREE_SOURCE_COUNTS},
             "Original changed before/after scope differs")
    need(before["source"] == after["source"] and before["runtime"] == after["runtime"]
         and before["approval"] == after["approval"]
         and before["source_cache_preflight"] == after["source_cache_preflight"]
         and before.get("native_acceptance") == "not-run"
         and after.get("base_modules_accepted_by_this_run") == 0
         and after.get("required_full_base_source") == BASE_COMMIT
         and after.get("required_full_base_tree") == BASE_TREE
         and after.get("successful_full_base_acceptance") is None
         and after.get("independent_native_acceptance") is None
         and after.get("composition_required") is True,
         "Original changed execution or its limited acceptance scope differs")
    state = after["source"]
    inputs = validate_original_input_map(state["input_git_blob_sha1"],
                                         THREE_SOURCE_COUNTS["mathematical_inputs"])
    changes = {row["path"]: {key: row[key] for key in ("mode", "bytes", "sha256", "git_blob")}
               for row in THREE_CHANGES}
    expected_inputs = dict(full["base_inputs"])
    need(not set(changes) & set(expected_inputs), "New mathematical inputs overlap the full baseline")
    expected_inputs.update({name: row["git_blob"] for name, row in changes.items()})
    need(inputs == expected_inputs and len(inputs) == THREE_SOURCE_COUNTS["mathematical_inputs"]
         and state.get("input_fingerprint_sha256") == fingerprint(inputs)
         and state.get("requested_build_modules") == THREE_MODULES
         and state.get("requested_audit_projects") == THREE_PROJECTS
         and state.get("exact_dependency_imports") == plan["dependency_graph"]["imports"],
         "Complete extension input map or exact dependency scope differs")
    base_native = {name: row for name, row in
                   full["binding"]["source"]["tracked_inventory"].items()
                   if ((name.startswith("lean/") and name != "lean/README.md")
                       or name in FULL_IDENTITY_SUPPORT)}
    expected_native = {name: {"mode": row["mode"], "bytes": row["bytes"],
                             "sha256": row["sha256"], "git_blob": row["blob"]}
                       for name, row in base_native.items()}
    need(not set(changes) & set(expected_native), "Extension reuses an existing native input path")
    expected_native.update(changes)
    need(state.get("native_files") == expected_native
         and state.get("base_native_entries") == len(base_native)
         and state.get("new_native_entries") == {
             name: {"mode": row["mode"], "git_blob": row["git_blob"]}
             for name, row in changes.items()},
         "Complete native-source correspondence to the original FULL differs")
    expected_modules = dict(full["report"]["source_modules_sha256"])
    expected_modules.update({module_name(name): row["sha256"] for name, row in changes.items()
                             if name.endswith(".lean")})
    need(state.get("source_modules_sha256") == expected_modules
         and len(expected_modules) == THREE_SOURCE_COUNTS["modules"],
         "Extension changed an admitted original module or omitted a new module")
    expected_audits = {row["path"]: {"mode": row["mode"], **row["identity"]}
                       for row in THREE_FULL_TYPE_AUDITS}
    need(state.get("non_native_evidence") == expected_audits,
         "Original literal audit bodies differ")
    runtime_key = original_runtime(runtime, COMPILER_POLICY)
    need(runtime_key == original_runtime(full["runtime"], COMPILER_POLICY),
         "Original FULL and extension official runtime identities differ")
    cache = parse(actual["cache-source-check.json"])
    expected_transition = {
        "status": "AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP",
        "binding": triple(extension["source_binding"]),
        "preflight": identity(actual["cache-source-check.json"]),
        "root_authorization": b["authority"], "compiler_policy": COMPILER_POLICY,
        "inherited_replay_acceptance": False, "native_acceptance": False}
    need(cache.get("action") == "fresh-empty-project-cache"
         and cache.get("status") == "source-and-empty-cache-passed"
         and cache.get("candidate") == candidate and cache.get("base") == b["base"]
         and cache.get("previous_marker") is None and cache.get("native_verification") == "not-run"
         and cache.get("main_updated") is False and cache.get("cache_restore_allowed") is False
         and cache.get("inherited_replay_acceptance") is False
         and cache.get("compiler_policy") == COMPILER_POLICY
         and cache.get("policy_binding") == triple(extension["source_binding"])
         and cache.get("root_policy_authorization") == b["authority"]
         and runtime.get("compiler_policy_transition") == expected_transition,
         "Extension did not start at the genuine fresh-policy boundary")
    observed_runtime = after["runtime"]
    replay_binding = {"schema_version": 2, "compiler_policy": COMPILER_POLICY,
        "toolchain": TOOLCHAIN, "lean_commit": LEAN_COMMIT,
        "lean_native_sha256": runtime["lean"]["native"]["sha256"],
        "checker_commit": CHECKER_COMMIT,
        "checker_native_sha256": runtime["checker_native"]["sha256"],
        "verifier_sha256": FULL_IDENTITY_SUPPORT["tools/verify.py"],
        "replay_key_contract": "sha256(toolchain + olean + optional Lake trace)"}
    need(observed_runtime.get("receipt") == identity(actual["runtime/runtime-preparation.json"])
         and observed_runtime.get("native") == runtime["lean"]["native"]
         and observed_runtime.get("checker") == runtime["checker_native"]
         and observed_runtime.get("compiler_wrapper") == runtime["lean"]["wrapper"]
         and observed_runtime.get("checker_wrapper") == runtime["checker_wrapper"]
         and observed_runtime.get("exports") == runtime["exports"]
         and observed_runtime.get("compiler_version") == runtime["lean"]["version"]
         and observed_runtime.get("compiler_policy") == COMPILER_POLICY
         and observed_runtime.get("compiler_policy_transition") == expected_transition
         and observed_runtime["policy_runtime_binding"].get("original") == replay_binding
         and runtime["replay_cache"].get("expected") == replay_binding
         and observed_runtime.get("resource_bounds") == {
             key: runtime[key] for key in
             ("wall_seconds", "cpu_seconds", "virtual_memory_kib", "stack_kib")},
         "Original policy-aware runtime correspondence differs")
    need(report.get("schema") == 1 and report.get("status") == "passed"
         and report.get("errors") == [] and report.get("mode") == "changed"
         and report.get("base") == BASE_COMMIT and report.get("source_commit") == candidate["commit"]
         and report.get("toolchain") == TOOLCHAIN
         and report.get("compiler_version") == full["report"]["compiler_version"]
         and report.get("source_modules_sha256") == expected_modules
         and report.get("requested_build_modules") == THREE_MODULES
         and report.get("requested_audit_projects") == THREE_PROJECTS
         and report.get("registered_projects") == THREE_SOURCE_COUNTS["projects"]
         and report.get("registered_endpoint_entries") == THREE_SOURCE_COUNTS["endpoints"]
         and report.get("registry_sha256") == state["registry_sha256"]
         and report.get("source_tree_sha256") == state["source_tree_sha256"]
         and report.get("verification_script_sha256") == FULL_IDENTITY_SUPPORT["tools/verify.py"]
         and report.get("verification_support_sha256") == {
             Path(path).name: digest for path, digest in FULL_IDENTITY_SUPPORT.items()
             if path != "tools/verify.py"}
         and set(report.get("allowed_axioms", [])) == STANDARD_AXIOMS
         and all(report["phases"][name].get("status") == "passed"
                 for name in ("rules", "build", "kernel_replay", "axioms")),
         "Complete original changed report did not pass the exact source universe")
    replay = report["phases"]["kernel_replay"]
    need(report["phases"]["build"].get("returncode") == 0
         and report["phases"]["build"].get("selected_module_count") == 3
         and replay.get("module_count") == replay.get("requested_replay_count") == 3
         and replay.get("accepted_unchanged_count") == replay.get("incomplete_count") == 0
         and replay.get("batch_size") == 1
         and set(replay["accepted_module_keys"]) == set(THREE_MODULES)
         and all(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key)
                 for key in replay["accepted_module_keys"].values()),
         "Exact three fresh official replays were not established")
    audits = report["endpoint_audits"]
    need(set(audits) == set(THREE_PROJECTS)
         and report["phases"]["axioms"].get("endpoint_entries_checked") == 9,
         "Exact nine endpoint audit entries required")
    for project in THREE_PROJECTS:
        endpoints = plan["projects"][project]["contract"]["endpoints"]
        row = audits[project]
        need(row.get("requested") == endpoints and set(row["observed_axioms"]) == set(endpoints)
             and all(isinstance(items, list) and all(isinstance(item, str) for item in items)
                     and set(items) <= STANDARD_AXIOMS
                     for items in row["observed_axioms"].values()),
             "Original project endpoint or standard-axiom scope differs")
    source_root = canonical["cwd"]
    need(isinstance(source_root, str) and Path(source_root).is_absolute(),
         "Original isolated source root required")
    source_before_phase = parse(actual["source-before.json"])
    before_argv = source_before_phase["argv"]
    need(isinstance(before_argv, list) and len(before_argv) == 12
         and Path(before_argv[0]).is_absolute() and before_argv[1] == "-B"
         and Path(before_argv[2]).is_absolute()
         and Path(before_argv[2]).name == "native_delta_gate.py"
         and before_argv[3:5] == ["before", "--binding"]
         and before_argv[5] == str(Path(before_argv[2]).parent / "binding.json")
         and before_argv[6:8] == ["--binding-sha256", triple(extension["source_binding"])["sha256"]]
         and before_argv[8:10] == ["--repo", source_root]
         and before_argv[10] == "--evidence" and Path(before_argv[11]).is_absolute(),
         "Original source-before invocation differs")
    evidence_root = before_argv[11]
    original_phase(source_before_phase, actual["source-before.log"], "source-before",
                   270, context, candidate, before_argv, source_root)
    original_phase(canonical, actual["canonical-verification.log"], "canonical-verification",
                   8400, context, candidate,
                   [before_argv[0], "-B", "tools/verify.py", "--changed", BASE_COMMIT,
                    "--report-json", str(Path(evidence_root) / "delta-verification.json")],
                   source_root)
    source_after_phase = parse(actual["source-after.json"])
    after_argv = list(before_argv)
    after_argv[3] = "after"
    original_phase(source_after_phase, actual["source-after.log"], "source-after",
                   270, context, candidate, after_argv, source_root)
    def phase_record(name):
        value = parse(actual[name + ".json"])
        return {"receipt": identity(actual[name + ".json"]),
                "log": identity(actual[name + ".log"]), "original": value}
    need(after.get("completed_canonical_phase") == phase_record("canonical-verification")
         and after.get("completed_source_before_phase") == phase_record("source-before")
         and after.get("report") == triple(extension["report"])
         and after.get("phases") == report["phases"],
         "Original embedded phase/report correspondence differs")
    setup_phase = parse(actual["runtime-setup.json"])
    original_phase(setup_phase, actual["runtime-setup.log"], "runtime-setup", 1140,
                   context, candidate, expected_cwd=source_root)
    need(observed_runtime.get("completed_preparation_phase") == phase_record("runtime-setup"),
         "Original completed runtime preparation differs")
    cache_phase = parse(actual["source-cache-preflight.json"])
    cache_argv = list(before_argv)
    cache_argv[3] = "preflight"
    original_phase(cache_phase, actual["source-cache-preflight.log"], "source-cache-preflight",
                   270, context, candidate, cache_argv, source_root)
    need(after.get("source_cache_preflight") == {
         "receipt": identity(actual["cache-source-check.json"]),
         "completed_phase": phase_record("source-cache-preflight")},
         "Original fresh source/cache phase correspondence differs")
    literal_rows = after.get("full_type_audits")
    need(isinstance(literal_rows, list) and len(literal_rows) == 3,
         "Complete three original full-type audits required")
    previous_finish = canonical["finished_at"]
    for expected, item in zip(THREE_FULL_TYPE_AUDITS, literal_rows):
        name = expected["phase"]
        phase = parse(actual[name + ".json"])
        original_phase(phase, actual[name + ".log"], name, 270, context, candidate,
                       ["lake", "env", "lean", str(Path(source_root) / expected["path"])],
                       str(Path(source_root) / "lean"))
        observed = literal_axioms(actual[name + ".log"].replace(b"\n ", b" "),
                                  expected["endpoints"])
        need(item.get("source") == expected and item.get("phase") == phase_record(name)
             and item.get("observed_axioms") == observed
             and datetime.datetime.fromisoformat(phase["started_at"]) >=
                 datetime.datetime.fromisoformat(previous_finish),
             "Original literal full-type source, phase or order differs")
        previous_finish = phase["finished_at"]
    need(datetime.datetime.fromisoformat(canonical["started_at"]) >=
         datetime.datetime.fromisoformat(source_before_phase["finished_at"])
         and datetime.datetime.fromisoformat(source_after_phase["started_at"]) >=
         datetime.datetime.fromisoformat(previous_finish),
         "Completed source-before/native/full-type/source-after order differs")
    issued = datetime.datetime.fromisoformat(authority["issued_at"])
    expires = datetime.datetime.fromisoformat(authority["execution_expires_at"])
    need(issued.tzinfo is not None and expires.tzinfo is not None
         and 0 < (expires - issued).total_seconds() <= 14400
         and issued <= datetime.datetime.fromisoformat(source_before_phase["started_at"])
         and datetime.datetime.fromisoformat(source_after_phase["finished_at"]) <= expires,
         "Actual changed native execution exceeded its genuine finite authorization")
    accepted = {"run_id": extension["run_id"], "source_commit": candidate["commit"],
         "source_tree": candidate["tree"], "base": BASE_COMMIT,
         "producer_manifest": THREE_PRODUCER_MANIFEST,
         "producer_contract": THREE_OUTPUT_CONTRACT,
         "target_manifest": THREE_TARGET_MANIFEST,
         "selection": THREE_SELECTION, "source_binding": triple(extension["source_binding"]),
         "report": triple(extension["report"]), "ci": ci,
         "original_evidence": {name: triple(desc) for name, desc in extension["original_evidence"].items()},
         "independent_acceptance": triple(extension["independent_acceptance"]),
         "native_evidence_accepted": True, "fresh_official_replays": 3,
         "accepted_unchanged_replays": 0, "audited_projects": 3,
         "audited_endpoints": 9, "literal_full_type_audits": 3,
         "compiler_policy": COMPILER_POLICY, "full_baseline_acceptance_transferred": False}
    need(admission.get("admitted_extensions") == [accepted]
         and isinstance(parse(bound(extension["independent_acceptance"], MAX_JSON)), dict),
         "Genuine distinct Root acceptance of the exact three-module originals required")
    return {"report": report, "report_raw": report_raw, "binding": b, "plan": plan,
            "input_map": inputs, "native_files": expected_native,
            "modules": THREE_MODULES, "projects": THREE_PROJECTS,
            "originals": actual, "after": after, "runtime": runtime, "acceptance": accepted}



def validate_retained_literal_audits(value, admission, full):
    """Reuse only the fixed accepted R3 literal audits with exact current inputs."""
    need(isinstance(value, dict) and set(value) == {"mode", "records"}
         and value["mode"] == RETAINED_R3["mode"]
         and isinstance(value["records"], dict)
         and set(value["records"]) == set(RETAINED_R3["records"]),
         "Exact separately retained R3 literal-audit roles required")
    descriptors = value["records"]
    need(all(triple(descriptors[name]) == pin
             for name, pin in RETAINED_R3["records"].items())
         and sum(pin["bytes"] for pin in RETAINED_R3["records"].values()) <= MAX_JSON,
         "Retained R3 complete identities or existing finite byte bound differ")
    raw = {name: bound(descriptors[name], MAX_JSON) for name in sorted(descriptors)}
    root = parse(raw["root-acceptance.json"])
    admitted = parse(raw["admitted.json"])
    peer = parse(raw["independent-acceptance.json"])
    proof = parse(raw["source-equivalence-review.json"])
    proof_evidence = parse(raw["source-equivalence-evidence.json"])
    historical = RETAINED_R3["historical"]
    candidate = {"commit": historical["source_commit"], "tree": historical["source_tree"]}
    need(root.get("reviewer_task") == "/root"
         and root.get("status") == "ACCEPTED_ACTUAL_THREE_MODULE_NATIVE_EVIDENCE"
         and all(root.get(key) == historical[key] for key in
                 ("run_id", "attempt", "job_id", "source_commit", "source_tree"))
         and root.get("accepted_extension_data") == identity(raw["admitted.json"])
         and root.get("independent_native_review") == identity(raw["independent-acceptance.json"])
         and peer.get("status") == "PASS_NATIVE_EXTENSION_ONLY"
         and peer.get("native_evidence_accepted") is True
         and peer.get("ci") == admitted.get("ci") == historical["ci"]
         and peer.get("source_commit") == admitted.get("source_commit") == candidate["commit"]
         and peer.get("source_tree") == admitted.get("source_tree") == candidate["tree"],
         "Genuine fixed R3 Root, admitted and independent receipts differ")
    need(admitted.get("native_evidence_accepted") is True
         and admitted.get("fresh_official_replays") == 3
         and admitted.get("accepted_unchanged_replays") == 0
         and admitted.get("audited_projects") == 3 and admitted.get("audited_endpoints") == 9
         and admitted.get("literal_full_type_audits") == 3
         and admitted.get("compiler_policy") == COMPILER_POLICY
         and admitted.get("full_baseline_acceptance_transferred") is False
         and peer.get("scope", {}).get("original_public_type_arguments") == 213
         and peer["scope"].get("literal_full_type_audits") == 3
         and peer["scope"].get("full_baseline_acceptance_transferred") is False,
         "Historical R3 scope must stay three audits and grant no FULL credit")
    need(admitted.get("source_binding") == identity(raw["source-binding.json"])
         and admitted.get("selection") == identity(raw["selection.json"])
         and admitted.get("producer_contract") == identity(raw["output-contract.json"])
         and admitted.get("target_manifest") == identity(raw["target-manifest.json"])
         and parse(raw["plan.json"]).get("full_type_audits") == THREE_FULL_TYPE_AUDITS
         and parse(raw["selection.json"]).get("full_type_audits") == THREE_FULL_TYPE_AUDITS
         and [row["full_argument_count"] for row in THREE_FULL_TYPE_AUDITS]
             == RETAINED_R3["argument_counts"],
         "Retained exact three full types, original arguments or source selectors differ")
    need(proof.get("status") == "PASS_EXACT_RETAINED_LITERAL_SCOPE_AT_CURRENT_9FA"
         and proof.get("historical", {}).get("Root_acceptance")
             == identity(raw["root-acceptance.json"])
         and proof.get("historical", {}).get("admitted") == identity(raw["admitted.json"])
         and proof.get("historical", {}).get("independent")
             == identity(raw["independent-acceptance.json"])
         and proof.get("dependencies", {}).get("imports") == RETAINED_R3["dependency_imports"]
         and proof.get("complete_evidence") == identity(raw["source-equivalence-evidence.json"]),
         "Exact independent retained-source equivalence evidence differs")
    need({row["path"]: {"mode": "100644", **row["identity"]}
          for row in proof_evidence["complete_source_records"]} == RETAINED_R3["files"],
         "Retained equivalence evidence omitted or changed a source/configuration file")
    state = full["binding"]["source"]
    need(all(state["tracked_inventory"].get(path) ==
             {"mode": pin["mode"], "bytes": pin["bytes"], "sha256": pin["sha256"],
              "blob": pin["git_blob"]}
             for path, pin in RETAINED_R3["files"].items()),
         "The final FULL candidate changed a retained R3 source, audit, registry or configuration")
    need(all(state["source_modules_sha256"].get(module) ==
             RETAINED_R3["files"]["lean/" + module.replace(".", "/") + ".lean"]["sha256"]
             for module in RETAINED_R3["dependency_imports"])
         and set(RETAINED_R3["dependency_imports"]) ==
             {"P196.Foundations.LychrelDigitSums",
              "P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary", *THREE_MODULES},
         "The exact five-module retained R3 dependency closure changed")
    runtime = parse(raw["runtime.json"])
    need(admitted["original_evidence"].get("runtime/runtime-preparation.json") == identity(raw["runtime.json"]),
         "Retained R3 runtime receipt is not the admitted original")
    runtime_key = original_runtime(runtime, COMPILER_POLICY)
    need(runtime_key == original_runtime(full["runtime"], COMPILER_POLICY),
         "Current FULL and retained literal-audit official runtime identities differ")
    literals = []
    previous_finish = None
    for expected, arguments, reviewed in zip(
            THREE_FULL_TYPE_AUDITS, RETAINED_R3["argument_counts"], peer["literal_audits"]):
        name = expected["phase"]
        phase_raw, log_raw = raw[name + ".json"], raw[name + ".log"]
        need(admitted["original_evidence"].get(name + ".json") == identity(phase_raw)
             and admitted["original_evidence"].get(name + ".log") == identity(log_raw),
             "A retained literal phase/log is not the exact admitted original")
        phase = original_phase(parse(phase_raw), log_raw, name, 270,
                               RETAINED_R3["context"], candidate,
                               ["lake", "env", "lean",
                                str(Path(RETAINED_R3["source_root"]) / expected["path"])],
                               str(Path(RETAINED_R3["source_root"]) / "lean"))
        axioms = literal_axioms(log_raw.replace(b"\n ", b" "), expected["endpoints"])
        need(reviewed == {"path": expected["path"], "source": expected["identity"],
                          "phase": identity(phase_raw), "log": identity(log_raw),
                          "observed_axioms": axioms, "full_argument_count": arguments,
                          "literal_examples": 3}
             and expected["full_argument_count"] == arguments
             and expected["literal_examples"] == 3
             and expected["anonymous_full_type_check_required"] is True
             and expected["standard_axiom_audit_required"] is True
             and expected["original_queries_preserved"] is True
             and (previous_finish is None or
                  datetime.datetime.fromisoformat(phase["started_at"]) >=
                  datetime.datetime.fromisoformat(previous_finish)),
             "Retained R3 anonymous full type, axioms, arguments, query or order differs")
        previous_finish = phase["finished_at"]
        literals.append(reviewed)
    need(len(literals) == 3 and sum(row["full_argument_count"] for row in literals) == 213,
         "All three retained R3 literal audits and 213 arguments are mandatory")
    accepted = {
        "mode": RETAINED_R3["mode"], "historical": historical,
        "records": RETAINED_R3["records"], "source_files": RETAINED_R3["files"],
        "source_files_fingerprint_sha256": fingerprint(RETAINED_R3["files"]),
        "dependency_imports": RETAINED_R3["dependency_imports"],
        "final_candidate": {"commit": BASE_COMMIT, "tree": BASE_TREE},
        "final_full": {"run_id": full["acceptance"]["run_id"],
                       "source_binding": full["acceptance"]["source_binding"],
                       "fresh_official_replays": FULL_MODULES, "accepted_unchanged_replays": 0},
        "runtime": runtime_key, "literal_audits": literals,
        "new_native_executions": 0, "inherited_replay_credit": 0,
        "final_fresh_full_required": True,
        "historical_full_baseline_acceptance_transferred": False}
    need(admission.get("admitted_retained_literal_audits") == accepted,
         "Genuine Root INPUT must bind the separate exact retained R3 predicate")
    return accepted


def validate_current_inputs(full, current_inputs):
    need(set(full["base_inputs"]) <= set(current_inputs)
         and all(current_inputs[path] == oid for path, oid in full["base_inputs"].items()),
         "An admitted original FULL mathematical input changed or disappeared")
    need(all(BEFORE["files"].get(path) == value
             for path, value in original_projection_inputs(full).items()),
         "A baseline source or verifier/support tuple differs")
    need(all(BEFORE["files"].get(path) == pin
             for path, pin in RETAINED_R3["files"].items()),
         "The actual packaging checkout changed a retained R3 literal-audit input")
    full_native = full["binding"]["source"]["native_inputs"]
    need(all(BEFORE["files"].get(path) == {
             "mode": value["mode"], "git_blob": value["blob"],
             "bytes": value["bytes"], "sha256": value["sha256"]}
             for path, value in full_native.items()),
         "A complete baseline native side input or its mode changed")
    if EXTENSION is None:
        need(current_inputs == full["base_inputs"],
             "Extra current mathematical inputs require separately admitted new evidence")
    else:
        need(current_inputs == EXTENSION["input_map"]
             and all(BEFORE["files"].get(path) == value
                     for path, value in EXTENSION["native_files"].items())
             and all(BEFORE["files"].get(row["path"]) ==
                     {"mode": row["mode"], **row["identity"]}
                     for row in THREE_FULL_TYPE_AUDITS),
             "The current source or literal audit identity differs from the admitted extension")
    return sorted(set(current_inputs) - set(full["base_inputs"]))



def validate_request(raw, request_path):
    global BINDING, REPO, PYTHON, PYTHON_IDENTITY, EXTENSION
    require_bound_full_scope()
    value = parse(raw)
    need(value.get("schema") == SCHEMA and set(value) ==
         {"schema", "binding", "source_review", "input_review"}, "Request schema differs")
    b = value["binding"]
    need(isinstance(b, dict) and b["action"] == ACTION
         and b["scope"] == "FRESH_ISOLATED_CANDIDATE_ONLY", "Packaging scope differs")
    need(b["consumers"] == CONSUMERS and b["current_preimages"] == CURRENT,
         "Canonical source or current-record pins differ")
    need(b["budgets"] == {"work_seconds": WORK_SECONDS, "total_seconds": TOTAL_SECONDS,
                         "gate_seconds": GATE_SECONDS, "git_seconds": GIT_SECONDS,
                         "cleanup_term_seconds": 60, "cleanup_kill_reap_seconds": 10,
                         "retention_seconds": RETAIN_SECONDS},
         "Reviewed budgets differ")
    need(b["runtime_policy"] == "MEASURE_AND_RECHECK_IN_SAME_REVIEWED_PROCESS",
         "Runtime observation policy differs")
    for key in ("candidate_commit", "candidate_tree"):
        need(isinstance(b[key], str) and re.fullmatch(r"[0-9a-f]{40}", b[key]),
             "Exact candidate Git identity is unbound")
    for key in ("repository", "output", "private_runtime_root"):
        need(isinstance(b[key], str) and Path(b[key]).is_absolute(), "Runtime path is unbound")
    BINDING = b
    validate_authority()
    authority_raw = bound(b["authority"]["evidence"], MAX_JSON)
    need(isinstance(parse(authority_raw), dict), "Authority evidence must be a bound JSON record")
    helper = stream_identity(Path(__file__).resolve())
    need(helper == triple(b["helper_source"]), "Helper source differs from reviewed bytes")
    source = parse(bound(value["source_review"], MAX_JSON))
    need(source.get("status") == "PASS"
         and source.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_SOURCE"
         and source.get("reviewer_task") == "/root"
         and source.get("binding") == {"helper_source": helper, "consumers": CONSUMERS},
         "Genuine independent Root SOURCE review required")
    admission = parse(bound(value["input_review"], MAX_JSON))
    need(admission.get("status") == "PASS"
         and admission.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_INPUT"
         and admission.get("reviewer_task") == "/root"
         and admission.get("binding_sha256") == fingerprint(b)
         and admission.get("source_review") == triple(value["source_review"]),
         "Genuine exact Root INPUT review required")
    full = validate_full_input(b["full"], admission)
    need(b.get("extension") is None and admission.get("admitted_extensions") == [],
         "The new FULL covers all current modules; historical R3 grants no additive replay credit")
    EXTENSION = None
    full["retained_literal_audits"] = validate_retained_literal_audits(
        b.get("retained_literal_audits"), admission, full)
    ALLOWED.clear()
    ALLOWED.update(ALLOWED_BASE)
    if EXTENSION is not None:
        ALLOWED.add(EXTENSION_PATH)
    private = real_path(b["private_runtime_root"], directory=True)
    need(private.stat().st_uid == os.getuid()
         and stat.S_IMODE(private.stat().st_mode) == 0o700,
         "Owned private runtime root with mode0700 required")
    REPO = real_path(b["repository"], directory=True)
    target = Path(b["output"])
    need(".." not in target.parts and target == target.absolute(), "Canonical output path required")
    need(REPO.is_relative_to(private) and REPO != private
         and target.is_relative_to(private) and target != private
         and not target.is_relative_to(REPO) and not REPO.is_relative_to(target)
         and target.parent.exists() and not target.exists()
         and not target.is_symlink(), "Fresh disjoint isolated runtime paths required")
    real_path(target.parent, directory=True)
    need(real_path(REPO / ".git", directory=True).stat().st_uid == os.getuid(),
         "Standalone owned checkout required")
    need(not (REPO / ".git/objects/info/alternates").exists(),
         "An alternate object store is not admitted")
    need(not Path(request_path).is_relative_to(REPO), "Request must stay outside checkout")
    PYTHON = str(Path(sys.executable).resolve(strict=True))
    PYTHON_IDENTITY = stream_identity(PYTHON)
    return value, full


def preflight_records():
    for name in ("argparse", "copy", "hashlib", "json", "os", "pathlib", "re", "sys", "tarfile"):
        for candidate in (REPO / ("tools/" + name + ".py"), REPO / ("tools/" + name)):
            need(not candidate.exists() and not candidate.is_symlink(),
                 "Canonical standard-library import shadow is not admitted")
    retained = {}
    for path, pin in CURRENT.items():
        raw, found, info = read_file(REPO / path, MAX_JSON)
        need(found == pin and stat.S_IMODE(info.st_mode) == 0o644,
             "Current-three preimage differs: " + path)
        retained[path] = raw
    for path, pin in CONSUMERS.items():
        _, actual, info = read_file(REPO / path, MAX_JSON, collect=False)
        need(actual == pin and stat.S_IMODE(info.st_mode) == 0o644,
             "Canonical consumer/dependency differs: " + path)
    for path in ALLOWED - set(CURRENT):
        target = REPO / path
        need(not target.exists() and not target.is_symlink(),
             "Fresh history target is occupied: " + path)
    return retained



def baseline_records(full):
    original = BINDING["full"]
    report_pin = triple(original["report"])
    base_inputs = full["base_inputs"]
    origin = {
        "classification": "DERIVED_PACKAGING_METADATA_FROM_ADMITTED_ORIGINALS",
        "original_program_receipt_claimed": False,
        "original_report": report_pin,
        "original_source_binding": triple(original["source_binding"]),
        "original_input_map_pointer": "/source/mathematical_inputs",
        "independent_acceptance": triple(original["independent_acceptance"]),
        "original_evidence": {k: triple(v) for k, v in original["original_evidence"].items()},
        "compiler_policy": COMPILER_POLICY,
        "fresh_official_kernel_replays": FULL_MODULES,
        "accepted_unchanged_replays": 0,
        "historical_0103_or_delta_acceptance_transferred": False,
    }
    manifest = {
        "schema": 4, "status": "passed", "verification_mode": "full",
        "baseline_commit": BASE_COMMIT, "verified_ci_commit": BASE_COMMIT,
        "verified_ci_run": original["run_id"], "input_count": len(base_inputs),
        "input_git_blob_sha1": base_inputs,
        "inputs_fingerprint_sha256": fingerprint(base_inputs),
        "working_copy_matches_verified_inputs": True, "mismatched_paths": [],
        "working_copy_scope": "The exact admitted original b1e mathematical input map; later inputs require separate verification.",
        "packaging_derivation": origin,
    }
    receipt = {
        "schema": 4, "status": "passed", "audited_commit": BASE_COMMIT,
        "verified_ci_commit": BASE_COMMIT, "ci": original["ci"],
        "report": {"path": "active_ci_report.json", **report_pin},
        "identity": {"input_manifest": "lean_input_manifest.json",
                     "input_count": len(base_inputs),
                     "inputs_fingerprint_sha256": fingerprint(base_inputs)},
        "packaging_derivation": origin, "new_native_execution": False,
    }
    return encoded(receipt), encoded(manifest)



def baseline_archive(raw_report, raw_receipt, raw_manifest):
    members = {"active_ci_report.json": raw_report,
               "lean_ci_verification.json": raw_receipt,
               "lean_input_manifest.json": raw_manifest}
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.USTAR_FORMAT) as archive:
        for name, body in members.items():
            info = tarfile.TarInfo(name)
            info.size = len(body)
            info.mode = 0o644
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            info.type = tarfile.REGTYPE
            archive.addfile(info, io.BytesIO(body))
    raw = buffer.getvalue()
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        entries = archive.getmembers()
        need(len(entries) == 3 and {x.name for x in entries} == set(members)
             and all(x.isreg() for x in entries), "Baseline TAR member universe differs")
        for item in entries:
            need(archive.extractfile(item).read() == members[item.name],
                 "Baseline TAR complete member bytes differ")
    document("baseline/member-correspondence.json", {
        "archive": identity(raw),
        "members": [{"name": name, **identity(body),
                     "original_report_unchanged": name == "active_ci_report.json"}
                    for name, body in members.items()],
        "native_execution": False,
    })
    return raw



def current_records(canonical, stdout_pin, input_map, lean_tree, history_pins):
    candidate = {"commit": BINDING["candidate_commit"], "tree": BINDING["candidate_tree"]}
    full = BINDING["full"]
    extensions = [] if EXTENSION is None else [BINDING["extension"]]
    sources = [BASE_COMMIT] + [item["source_commit"] for item in extensions]
    runs = [full["run_id"]] + [item["run_id"] for item in extensions]
    source_runs = [{"run_id": full["run_id"], "mode": "full", "source_commit": BASE_COMMIT,
                    "source_tree": BASE_TREE,
                    "original_report": triple(full["report"]),
                    "independent_acceptance": triple(full["independent_acceptance"]),
                    "compiler_policy": COMPILER_POLICY,
                    "fresh_official_replays": FULL_MODULES,
                    "accepted_unchanged_replays": 0}]
    for item in extensions:
        source_runs.append({
            "run_id": item["run_id"], "mode": "changed", "source_commit": item["source_commit"],
            "source_tree": item["source_tree"], "base": BASE_COMMIT,
            "original_report": triple(item["report"]),
            "independent_acceptance": triple(item["independent_acceptance"]),
            "compiler_policy": COMPILER_POLICY,
            "fresh_official_replays": len(EXTENSION["modules"]),
            "accepted_unchanged_replays": 0})
    exact_baseline_inputs = EXTENSION is None
    manifest = {
        "schema": 4, "status": "passed", "verification_mode": canonical["mode"],
        "baseline_commit": candidate["commit"],
        "current_composed_lean_git_tree": lean_tree,
        "input_count": len(input_map), "input_git_blob_sha1": input_map,
        "inputs_fingerprint_sha256": canonical["identity"]["input_fingerprint_sha256"],
        "verified_source_commits": sources, "verified_ci_runs": runs,
        "working_copy_matches_verified_inputs": True,
        "composed_coverage_matches_current_inputs": True,
        "single_verified_checkout_matches_all_current_inputs": exact_baseline_inputs,
        "single_full_ci_run_claimed": exact_baseline_inputs and candidate["commit"] == BASE_COMMIT,
        "mismatched_paths": [],
        "composition_validation": {"path": "docs/audit/current_composition_validation.json",
                                   **stdout_pin},
        "identity_check_scope": "Current mathematical input identity; no new Lean execution.",
        "source_candidate": candidate, "history": history_pins,
        "fresh_full_baseline": {"commit": BASE_COMMIT, "tree": BASE_TREE,
                                "run_id": full["run_id"], "input_count": FULL_INPUTS},
        "later_extensions_required_for_extra_inputs": not exact_baseline_inputs,
    }
    receipt = {
        "schema": 4, "status": "passed",
        "evidence_type": ("fresh-full-baseline-exact-input-identity" if exact_baseline_inputs
                          else "fresh-full-baseline-plus-ordered-exact-source-bound-changed-gates"),
        "audited_commit": candidate["commit"], "source_candidate_tree": candidate["tree"],
        "ci": {"mode": canonical["mode"], "conclusion": "success",
               "single_full_ci_run_claimed": manifest["single_full_ci_run_claimed"],
               "source_runs": source_runs},
        "baseline": canonical["baseline"], "extensions": canonical["extensions"],
        "coverage": canonical["coverage"], "counts": canonical["coverage"],
        "identity": {**canonical["identity"],
                     "input_manifest": "docs/audit/lean_input_manifest.json",
                     "input_count": len(input_map)},
        "composition_validation": {"path": "docs/audit/current_composition_validation.json",
                                   **stdout_pin},
        "baseline_projection_validation": {
            "canonical_stdout": next(item["stdout"]["identity"] for item in COMMANDS
                                     if item["name"] == "baseline-full"),
            "external_custody_only": True, "later_input_acceptance": False},
        "history": history_pins, "limits": canonical["limits"],
        "compiler_policy": COMPILER_POLICY,
        "historical_0103_or_delta_acceptance_transferred": False,
        "native_executed_by_packager": False,
        "canonical_result_preserved_whole": True, "derived_metadata": True,
    }
    return encoded(receipt), encoded(manifest)



def runtime_observation():
    return {
        "schema": "p196.native-packaging.runtime-observation.v1",
        "status": "OBSERVED_IN_THIS_PROCESS_NOT_INDEPENDENT_REVIEW",
        "pid": os.getpid(), "uid": os.getuid(),
        "python": {"path": PYTHON, **PYTHON_IDENTITY,
                   "version": list(sys.version_info[:3]),
                   "isolated": sys.flags.isolated,
                   "dont_write_bytecode": sys.flags.dont_write_bytecode,
                   "optimize": sys.flags.optimize},
        "repository": {"path": str(REPO), "device": REPO.stat().st_dev,
                       "inode": REPO.stat().st_ino},
        "output": {"path": str(OUT), "device": OUT.stat().st_dev,
                   "inode": OUT.stat().st_ino},
        "authority": BINDING["authority"],
        "inherited_environment_dumped": False,
    }


def retain_original_roles(label, descriptors):
    need(label in ("full", "extension"), "Fixed custody role family required")
    correspondence = {}
    for number, (role, descriptor) in enumerate(sorted(descriptors.items())):
        relative(role)
        name = label + "-original-" + format(number, "02d") + ".bin"
        retain_input(name, descriptor)
        correspondence[role] = {"input_role": name, **INPUTS[name]}
    document("original-inputs/" + label + "-role-correspondence.json", correspondence)
    return correspondence


def retain_bound_inputs(request, raw):
    write_new(OUT / "original-request.json", raw, OUT)
    retain_input("source-review.json", request["source_review"], MAX_JSON)
    retain_input("input-review.json", request["input_review"], MAX_JSON)
    retain_input("authority.json", BINDING["authority"]["evidence"], MAX_JSON)
    retain_input("helper.py", {"path": str(Path(__file__).resolve()),
                              **triple(BINDING["helper_source"])}, MAX_JSON)
    for path, pin in CONSUMERS.items():
        retain_input(Path(path).name, {"path": str(REPO / path), **pin}, MAX_JSON)
    full = BINDING["full"]
    report = retain_input("full-original-report.json", full["report"], MAX_JSON)
    retain_input("full-original-source-binding.json", full["source_binding"], MAX_JSON)
    retain_input("full-independent-acceptance.json", full["independent_acceptance"], MAX_JSON)
    retain_original_roles("full", full["original_evidence"])
    for name in sorted(RETAINED_R3["records"]):
        retain_input("retained-r3-" + name,
                     BINDING["retained_literal_audits"]["records"][name], MAX_JSON)
    later = None
    if EXTENSION is not None:
        extension = BINDING["extension"]
        for field in ("selection", "source_binding", "producer_contract",
                      "target_manifest", "independent_acceptance"):
            retain_input("extension-" + field + ".json", extension[field], MAX_JSON)
        later = retain_input("extension-original-report.json", extension["report"], MAX_JSON)
        retain_original_roles("extension", extension["original_evidence"])
    document("original-inputs/manifest.json", INPUTS)
    return report, later


def validate_current_canonical(value, raw, archive_pin, input_map):
    if EXTENSION is None:
        return validate_full_canonical(value, raw, archive_pin, input_map)
    need(isinstance(value, dict) and value.get("schema") == 2
         and value.get("status") == "passed" and value.get("mode") == "composed"
         and value.get("errors") == [] and isinstance(value.get("extensions"), list)
         and len(value["extensions"]) == 1,
         "The unchanged canonical ordered-extension consumer did not pass")
    baseline = value["baseline"]
    need(baseline.get("audited_commit") == baseline.get("source_commit") == BASE_COMMIT
         and baseline.get("ci") == BINDING["full"]["ci"] and baseline.get("mode") == "full"
         and baseline.get("archive_sha256") == archive_pin["sha256"]
         and baseline.get("report_sha256") == BINDING["full"]["report"]["sha256"]
         and "postprocessing_recovery" not in baseline,
         "Canonical fresh FULL provenance differs")
    expected_coverage = {
        "active_modules": THREE_SOURCE_COUNTS["modules"],
        "mathematical_inputs": THREE_SOURCE_COUNTS["mathematical_inputs"],
        "registered_projects": THREE_SOURCE_COUNTS["projects"],
        "endpoint_entries": THREE_SOURCE_COUNTS["endpoints"],
        "unchanged_baseline_modules": FULL_MODULES, "new_modules": THREE_MODULES,
        "extension_overlap_modules": [], "changed_registry_projects": THREE_PROJECTS,
        "checked_extension_modules": 3, "extension_audited_projects": 3,
        "extension_audited_endpoint_entries": 9, "baseline_only_projects": FULL_PROJECTS,
        "baseline_only_endpoint_entries": FULL_ENDPOINTS}
    expected_cohort = {
        "source_commit": BINDING["extension"]["source_commit"], "base": BASE_COMMIT,
        "mode": "changed", "report_path": EXTENSION_PATH,
        "report_sha256": BINDING["extension"]["report"]["sha256"],
        "selected_modules": 3, "audited_projects": 3, "endpoint_entries": 9,
        "accepted_unchanged_replay_keys": 0, "fresh_replays": 3,
        "new_modules": THREE_MODULES, "overlap_modules": [],
        "new_or_changed_contracts": THREE_PROJECTS,
        "source_tree_sha256": EXTENSION["report"]["source_tree_sha256"],
        "registry_sha256": EXTENSION["report"]["registry_sha256"],
        "base_context": {"kind": "exact-previous-source",
                         "source_commit": BASE_COMMIT, "base_commit": BASE_COMMIT}}
    need(value.get("coverage") == expected_coverage
         and value["extensions"] == [expected_cohort]
         and value.get("extension") == expected_cohort
         and value.get("input_git_blob_sha1") == input_map
         and value["identity"]["input_fingerprint_sha256"] == fingerprint(input_map)
         and value["identity"]["source_tree_sha256"] == EXTENSION["report"]["source_tree_sha256"]
         and value["identity"]["registry_sha256"] == EXTENSION["report"]["registry_sha256"]
         and value["identity"]["verification_script_sha256"] == FULL_IDENTITY_SUPPORT["tools/verify.py"]
         and value["identity"]["verification_support_sha256"] ==
             EXTENSION["report"]["verification_support_sha256"]
         and identity(raw)["bytes"] > 0,
         "Canonical complete current input and ordered original cohort coverage differs")
    return value



def input_custody_bytes():
    full = BINDING["full"]
    total = sum(triple(item)["bytes"] for item in full["original_evidence"].values())
    total += sum(triple(full[key])["bytes"]
                 for key in ("report", "source_binding", "independent_acceptance"))
    if EXTENSION is not None:
        item = BINDING["extension"]
        total += sum(triple(value)["bytes"] for value in item["original_evidence"].values())
        total += sum(triple(item[key])["bytes"] for key in
                     ("selection", "source_binding", "producer_contract",
                      "target_manifest", "independent_acceptance", "report"))
    need(total <= 2 * MAX_INPUT, "Complete original input custody exceeds its finite bound")
    return total



def verify_execution_sources():
    validate_authority()
    need(stream_identity(PYTHON) == PYTHON_IDENTITY, "Interpreter changed")
    for path, pin in CONSUMERS.items():
        need(stream_identity(REPO / path) == pin, "Canonical consumer/dependency changed")
    need(git_metadata() == GIT_BEFORE, "Git controls changed before consumer")


def execute(request, raw, full):
    global BEFORE, GIT_BEFORE
    document("runtime-observation.json", runtime_observation())
    full_raw, later_raw = retain_bound_inputs(request, raw)
    need(full_raw == full["report_raw"], "Original admitted FULL report changed")
    if EXTENSION is not None:
        need(later_raw == EXTENSION["report_raw"], "Original admitted extension report changed")
    GIT_BEFORE = git_metadata()
    document("git-before.json", GIT_BEFORE)
    tracked = inspect_tree()
    BEFORE = source_census()
    validate_census(BEFORE, tracked)
    before_tree, before_subtrees = tree_identities(BEFORE["files"])
    need(before_tree == BINDING["candidate_tree"], "Complete actual source tree differs")
    document("source-before.json", BEFORE)
    originals = preflight_records()
    current_inputs = math_map(BEFORE)
    added_inputs = validate_current_inputs(full, current_inputs)
    document("source-equations.json", {
        "original_full_source_binding": triple(BINDING["full"]["source_binding"]),
        "original_full_input_map_pointer": "/source/mathematical_inputs",
        "baseline_input_count": len(full["base_inputs"]),
        "baseline_input_fingerprint_sha256": fingerprint(full["base_inputs"]),
        "current_input_count": len(current_inputs),
        "current_input_fingerprint_sha256": fingerprint(current_inputs),
        "exact_added_inputs": [{"path": p, **BEFORE["files"][p]} for p in added_inputs],
        "all_original_inputs_and_modes_unchanged": True,
        "consumer_sources": CONSUMERS, "native_execution": False,
        "ordered_original_extensions": [] if EXTENSION is None
                                       else [triple(BINDING["extension"]["report"])],
        "historical_0103_or_delta_acceptance_transferred": False,
        "retained_literal_audits": full["retained_literal_audits"],
    })
    history = []
    for path in CURRENT:
        validate_authority()
        target = HISTORY + Path(path).name
        operation = apply_file(target, originals[path])
        history.append({"former_current_path": path, "path": target,
                        **operation["after"], "mode": "100644",
                        "transformation": "None; exact complete historical bytes."})
    raw_receipt, raw_manifest = baseline_records(full)
    write_new(OUT / "baseline/lean_ci_verification.json", raw_receipt, OUT)
    write_new(OUT / "baseline/lean_input_manifest.json", raw_manifest, OUT)
    archive = baseline_archive(full_raw, raw_receipt, raw_manifest)
    validate_authority()
    apply_file(BASELINE_TAR, archive)
    if EXTENSION is not None:
        apply_file(EXTENSION_PATH, later_raw)
    projected, projected_raw = check_baseline_projection(
        full, identity(archive), current_inputs)
    verify_execution_sources()
    argv = [PYTHON, "-B", "tools/check_composed_evidence.py",
            "--root", str(REPO), "--baseline", BASELINE_TAR]
    if EXTENSION is None:
        argv.append("--full-baseline-only")
    else:
        argv.extend(["--extension", EXTENSION_PATH])
    argv.append("--include-inputs")
    run_gate("compose", argv, GATE_SECONDS)
    stdout = command_stdout("compose")
    canonical = validate_current_canonical(
        parse(stdout), stdout, identity(archive), current_inputs)
    new_receipt, new_manifest = current_records(
        canonical, identity(stdout), current_inputs, before_subtrees["lean"], history)
    write_new(OUT / "derived/current-receipt.json", new_receipt, OUT)
    write_new(OUT / "derived/current-input-manifest.json", new_manifest, OUT)
    document("derived/field-correspondence.json", {
        "classification": "NEW_DERIVED_METADATA_NOT_ORIGINAL_NATIVE_RECEIPTS",
        "full_baseline_member_report": {
            "source": INPUTS["full-original-report.json"]["retained"],
            "target": BASELINE_TAR + "!/active_ci_report.json",
            "transformation": "None; complete original report bytes."},
        "baseline_metadata": {
            "source_binding": INPUTS["full-original-source-binding.json"]["retained"],
            "source_input_map_pointer": "/source/mathematical_inputs",
            "report": INPUTS["full-original-report.json"]["retained"],
            "provider_ci_fields": BINDING["full"]["ci"],
            "generated_receipt": identity(raw_receipt),
            "generated_manifest": identity(raw_manifest)},
        "baseline_projection": {
            "canonical_stdout": identity(projected_raw),
            "original_stdout_member": "commands/baseline-full.stdout",
            "coverage": projected["coverage"], "later_input_acceptance": False},
        "current_three": {
            "composition_validation": {"source": "commands/compose.stdout",
                                       "identity": identity(stdout),
                                       "transformation": "None; all unknown fields and formatting preserved."},
            "manifest_input_map": {"source_json_pointer": "/input_git_blob_sha1",
                                  "target_json_pointer": "/input_git_blob_sha1",
                                  "value_equality_verified": True},
            "manifest_fingerprint": {"source_json_pointer": "/identity/input_fingerprint_sha256",
                                    "target_json_pointer": "/inputs_fingerprint_sha256"},
            "receipt_direct_copies": ["/baseline", "/extensions", "/coverage", "/limits"],
            "receipt_identity": "Complete canonical /identity plus explicit current manifest path/count.",
            "source_candidate": {"commit": BINDING["candidate_commit"],
                                 "tree": BINDING["candidate_tree"]},
            "physical_candidate_is_original_full_checkout":
                BINDING["candidate_commit"] == BASE_COMMIT},
        "native_execution": False,
    })
    validate_authority()
    apply_file("docs/audit/current_composition_validation.json", stdout)
    apply_file("docs/audit/lean_input_manifest.json", new_manifest)
    apply_file("docs/audit/lean_ci_verification.json", new_receipt)
    verify_execution_sources()
    run_gate("input-identity", [PYTHON, "-B", "tools/check_lean_evidence.py",
                              "--root", str(REPO)], GATE_SECONDS)
    expected_stdout = (
        f"SOURCE IDENTITY MATCHES: {len(current_inputs)} mathematical inputs match the "
        "recorded verification manifest. This command did not run Lean.\n").encode()
    need(command_stdout("input-identity") == expected_stdout,
         "Canonical identity-consumer output differs")
    expected_files = dict(BEFORE["files"])
    for operation in OPERATIONS:
        need(operation["published"], "An isolated output was not completed")
        expected_files[operation["path"]] = {**operation["after"], "mode": "100644"}
    expected_count = 7 if EXTENSION is None else 8
    need(len(OPERATIONS) == expected_count and {op["path"] for op in OPERATIONS} == ALLOWED,
         "Exact finite full-current packaging scope differs")
    after = source_census()
    validate_census(after, expected_files)
    need(math_map(after) == current_inputs, "Mathematical inputs changed during packaging")
    need(git_metadata() == GIT_BEFORE, "Git metadata changed during packaging")
    after_tree, subtrees = tree_identities(after["files"])
    need(subtrees["lean"] == before_subtrees["lean"], "Complete Lean subtree changed")
    document("source-after.json", after)
    document("git-after.json", git_metadata())
    document("file-correspondence.json", {
        "schema": "p196.native-packaging.complete-file-correspondence.v1",
        "source_commit": BINDING["candidate_commit"],
        "source_tree": before_tree, "isolated_result_tree": after_tree,
        "operations": OPERATIONS,
        "counts": {"replacements": 3, "additions": expected_count - 3, "removals": 0},
        "all_other_source_bytes_and_modes_unchanged": True,
        "git_index_refs_controls_unchanged": True,
        "complete_inverse_bodies_retained": True,
        "physical_map_application": None, "current_owner_binding_required": True,
        "native_execution": False, "publication": None,
    })
    validate_authority()
    return {
        "schema": "p196.native-evidence-packaging.execution-receipt.v1",
        "status": "PACKAGED_AND_CANONICALLY_VALIDATED",
        "source": {"commit": BINDING["candidate_commit"], "tree": before_tree},
        "isolated_result_tree": after_tree,
        "candidate_commit_created": False, "refs_updated": False,
        "baseline_archive": {"path": BASELINE_TAR, **identity(archive)},
        "original_full_report": triple(BINDING["full"]["report"]),
        "original_full_source_binding": triple(BINDING["full"]["source_binding"]),
        "fresh_full_source": {"commit": BASE_COMMIT, "tree": BASE_TREE,
                              "run_id": BINDING["full"]["run_id"]},
        "full_admission": full["acceptance"],
        "retained_literal_audits": full["retained_literal_audits"],
        "ordered_original_delta_reports": [] if EXTENSION is None
                                          else [triple(BINDING["extension"]["report"])],
        "extension_admission": None if EXTENSION is None else EXTENSION["acceptance"],
        "baseline_projection_result": identity(projected_raw),
        "baseline_projection_later_input_acceptance": False,
        "preserved_current_history": history,
        "current_records": {p: expected_files[p] for p in CURRENT},
        "canonical_result": identity(stdout),
        "coverage": canonical["coverage"], "identity": canonical["identity"],
        "compiler_policy": COMPILER_POLICY, "commands": COMMANDS,
        "source_and_git_guards_passed": True,
        "native_invocations": 0, "original_endpoint_calls": 0,
        "index_writes": 0, "ref_writes": 0,
        "historical_0103_or_delta_acceptance_transferred": False,
        "single_full_current_run_claimed":
            EXTENSION is None and BINDING["candidate_commit"] == BASE_COMMIT,
        "outer_returncode": None,
        "acceptance_requires_actual_outer_exit_zero": True,
        "map_accounting_and_final_publication": None,
    }



def failure_observations():
    result = {"originals_and_partial_outputs_retained": True,
              "automatic_rollback": False, "automatic_retry": False,
              "original_R_stage08": "UNKNOWN_UNCHANGED_BY_THIS_HELPER",
              "operations": OPERATIONS, "commands": COMMANDS}
    if GIT_BEFORE is not None:
        try:
            observed = git_metadata()
            result["git_after_failure"] = observed
            result["git_controls_unchanged"] = observed == GIT_BEFORE
        except BaseException as error:
            result["git_observation_error"] = {"type": type(error).__name__, "message": str(error)}
    if BEFORE is not None:
        try:
            after = source_census()
            descriptor = document("source-after-failure.json", after)
            result["source_after_failure"] = descriptor
            before_files, after_files = BEFORE["files"], after["files"]
            differences = sorted(p for p in set(before_files) | set(after_files)
                                 if before_files.get(p) != after_files.get(p))
            result["actual_changed_paths"] = differences
            result["unexpected_changed_paths"] = sorted(set(differences) - ALLOWED)
            result["mathematical_inputs_unchanged"] = math_map(BEFORE) == math_map(after)
        except BaseException as error:
            result["source_observation_error"] = {"type": type(error).__name__, "message": str(error)}
    return result


def main(argv=None):
    global OUT, RETAINING
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args(argv)
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    exit_code = 1
    result = None
    try:
        need(sys.flags.isolated == 1 and sys.flags.dont_write_bytecode == 1
             and sys.flags.optimize == 0 and sys.version_info >= (3, 10),
             "Run the reviewed helper with Python -I -B and optimization disabled")
        need(not Path(__file__).is_symlink(), "Helper must be a real source file")
        raw, pin, _ = read_file(args.request, MAX_JSON)
        need(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256)
             and pin["sha256"] == args.request_sha256, "Exact request hash differs")
        request, full = validate_request(raw, str(args.request))
        target = Path(BINDING["output"])
        info = os.statvfs(target.parent)
        required_space = 2 * input_custody_bytes() + 128 * 1024 * 1024
        need(info.f_bavail * info.f_frsize >= required_space,
             "Insufficient space for complete original custody and outputs")
        target.mkdir(mode=0o700)
        OUT = real_path(target, directory=True)
        need(OUT.stat().st_dev == REPO.stat().st_dev,
             "Isolated candidate and output must share a filesystem")
        fsync_directory(OUT.parent)
        result = execute(request, raw, full)
        exit_code = 0
    except BaseException as error:
        result = {
            "schema": "p196.native-evidence-packaging.execution-receipt.v1",
            "status": "FAILED_UNACCEPTED",
            "error": {"type": type(error).__name__, "message": str(error)},
            "outer_returncode": None, "native_acceptance_inferred": False,
            "original_endpoint_calls": 0, "automatic_retry": False,
        }
        RETAINING = True
        if OUT is not None:
            result["failure_observations"] = failure_observations()
    finally:
        RETAINING = True
        if result is None:
            result = {"status": "FAILED_WITHOUT_RESULT", "outer_returncode": None}
        result["elapsed_seconds"] = time.monotonic() - START
        result["stop_signal"] = STOP_SIGNAL
        result["process_exit_code_intended"] = exit_code
        result["actual_outer_exit_record_required"] = True
        if OUT is not None:
            try:
                receipt = document("execution-receipt.json", result)
                os.write(1, encoded({"status": result["status"], "receipt": receipt,
                                     "actual_outer_exit_record_required": True}))
            except BaseException as error:
                exit_code = 1
                try:
                    os.write(2, encoded({
                        "status": "TERMINAL_CUSTODY_OR_STDOUT_FAILURE",
                        "error_type": type(error).__name__,
                        "verified_outputs_are_not_rolled_back": True,
                        "actual_outer_exit_record_required": True}))
                except BaseException:
                    pass
        else:
            try:
                os.write(2, encoded(result))
            except BaseException:
                pass
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
