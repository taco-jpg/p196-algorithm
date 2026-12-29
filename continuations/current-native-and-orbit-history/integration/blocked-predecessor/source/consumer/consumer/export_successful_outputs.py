#!/usr/bin/env python3
"""Export the exact admitted full-current evidence outputs as reusable Git blobs.

The complete original capsule is uploaded and read back before this optional
helper is called. Only a complete required-output export can expose candidate-output leaves.
This helper reads captured evidence and payloads, never a candidate checkout.
It creates no reference, reruns no native work, and grants no proof acceptance.
"""
from pathlib import Path
import base64
import hashlib
import json
import os
import resource
import re
import stat
import time
import urllib.error
import urllib.request

MAX_BODY = 96_000_000
MAX_RESPONSE = 144 * 1024 ** 2
MAX_TOTAL_OUTPUTS = 384 * 1024 ** 2
ADDRESS_SPACE_LIMIT = 1536 * 1024 ** 2
MAX_SECONDS = 600
HTTP_SECONDS = 60
MAX_METADATA = 32 * 1024 ** 2
SCHEMA = "p196.native-evidence-hosted.successful-output-export.v1"
OUTPUTS = ["docs/audit/history/current_evidence_before_full_base_0103_delta_100896/lean_ci_verification.json", "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/lean_input_manifest.json", "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/current_composition_validation.json", "docs/audit/history/full_current_canonical.tar", "docs/audit/history/native_delta_one_low_three.json", "docs/audit/current_composition_validation.json", "docs/audit/lean_input_manifest.json", "docs/audit/lean_ci_verification.json"]
CURRENT = {
    "docs/audit/lean_ci_verification.json": {
        "bytes": 294365,
        "sha256": "bc198b907f806f91b075a136b82bfb8dc534163d9e5548fb5eb87b5e1602ffd3",
        "git_blob": "f2fc19a818fd43b34e3aa65e7eadb4c50e9d0e21"
    },
    "docs/audit/lean_input_manifest.json": {
        "bytes": 732031,
        "sha256": "b358a824fd224e271a1ecaf987bdb3384bb93a8857b83eabd3526b025fb5b762",
        "git_blob": "60ae30647c8a060a6199e87a160c237b735ee0a2"
    },
    "docs/audit/current_composition_validation.json": {
        "bytes": 855229,
        "sha256": "1c40fa3cd269edbddaa3bd61181e690ed9f9215263af38ab2b931bab985503ca",
        "git_blob": "2094bf457b0d60e13f61c3cd061981c5ee762fcb"
    }
}
HISTORY = "docs/audit/history/current_evidence_before_full_base_0103_delta_100896/"
BASELINE_TAR = "docs/audit/history/full_current_canonical.tar"
EXTENSION_PATH = "docs/audit/history/native_delta_one_low_three.json"
BASE_OUTPUTS = [path for path in OUTPUTS if path != EXTENSION_PATH]
BASE_COMMIT = "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"  # Bound only by a separately reviewed exact final-scope successor.
BASE_TREE = "cf93856c95ce7cdbc468fee77003b0610adbdadd"
FULL_INPUTS = 8181
FULL_MODULES = 7492
FULL_PROJECTS = 685
FULL_ENDPOINTS = 13362
MAX_ORIGINAL_INPUT = 256 * 1024 ** 2
COMPILER_POLICY = {
    "schema_version": 1,
    "policy_id": "lean419-compiler-explicit-j1-v1",
    "compiler_argv_prefix": ["-j1"],
    "checker_argv_prefix": [],
    "competing_thread_options": "rejected-before-native",
    "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087",
    "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"
}
FULL_ORIGINAL_ROLES = set(['job-started.json', 'compiler-policy-tests-phase.json', 'compiler-policy-tests-phase.log', 'compiler-policy-tests.json', 'cache-preflight.json', 'cache-preflight.log', 'cache-source-check.json', 'literal-audits-before.json', 'runtime-setup.json', 'runtime-setup.log', 'runtime/runtime-preparation.json', 'source-before-phase.json', 'source-before-phase.log', 'source-before.json', 'canonical-verification.json', 'canonical-verification.log', 'native-build-capture.json', 'native-build.stdout', 'native-build.stderr', 'fresh-incoming-full-type-audit.json', 'fresh-incoming-full-type-audit.log', 'fresh-twelve-full-type-audit.json', 'fresh-twelve-full-type-audit.log', 'fresh-fourteen-full-type-audit.json', 'fresh-fourteen-full-type-audit.log', 'one-low-full-type-audit.json', 'one-low-full-type-audit.log', 'full22-full-type-audit.json', 'full22-full-type-audit.log', 'final-report-binding.json', 'final-report-binding.log', 'final-full-gate.json', 'cache-save-phase.json', 'cache-save-phase.log', 'cache-save-guard.json', 'job-outcomes.json', 'literal-audit-originals/prior-source-after.json', 'literal-audit-originals/one-low-contract.json', 'literal-audit-originals/incoming-phase.json', 'literal-audit-originals/incoming.log', 'literal-audit-originals/twelve-phase.json', 'literal-audit-originals/twelve.log', 'literal-audit-originals/fourteen-phase.json', 'literal-audit-originals/fourteen.log', 'literal-audit-originals/independent-acceptance.json', 'literal-audit-originals/root-acceptance.json', 'provider-run', 'provider-job', 'original-zip', 'member-manifest', 'cache-metadata-request.json', 'cache-metadata-response.body', 'cache-metadata-preflight.json', 'cache-metadata-phase.json', 'cache-metadata-phase.log', 'progress-restored-cache-marker.json', 'progress-restored-census.json', 'progress-restored-p196-runtime-binding.json', 'donor/member-inventory.json', 'donor/cache-save-guard.json', 'donor/cache-source-check.json', 'donor/source-before.json', 'donor/runtime-preparation.json', 'donor/final-verification.json', 'donor/canonical-verification.json', 'donor/cache-save-phase.json', 'donor/job-outcomes.json', 'donor/final-binding.json'])
FULL_OPTIONAL_ORIGINAL_ROLE = "progress-restored-kernel-replay-ok.json"
FULL_PROGRESS_DONOR = {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb-52441574576-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "bae9e5842ea58076f1ebaaca102e8846daa67429", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "8e407dd2ce4514fe9df0475b37e1bccf9754dba3", "sha256": "c3adbb07bb6d0c43aebdd096753535b8c7618d7804933d7dc458674141d1bbab"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "f40fb712dee3ff8b85e350759257b7eb03cdff24", "sha256": "f6e9c852bd886a7e5a369346da962e2cc872d7dbe00c69dc4c2d5cc1f9174af3"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 12475, "git_blob": "69786d83986633044608948446825597988804b1", "sha256": "ace52551ebfab20b48d58641ec4f52b511e4b33e72bd888038178e693f4ebba5"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1890, "git_blob": "260552e388f2aa9b15d252b9ab7fa0c8465b68a5", "sha256": "cbc1adaf9870e820e2bcca19bbdab4970b73e27398debe6299bf7bd86599d12a"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13501130, "git_blob": "741fefc214d940e85ecf3bd9eea53390009b47c9", "sha256": "5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "6d08ca673c7c26e1820f9def638bcd099b9fbf8d", "sha256": "14c7851a6e7eeaeea4dcafb481e4bd98e27caf696555d1d186716c4231aca41a"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2636, "git_blob": "dd20cdefdb5af345adfd996a1bdd71ebd405f25a", "sha256": "3786bb65034ba48383e3f7fcfccce270784336257fa36887a1626da2a8fdae01"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 61896, "git_blob": "bd0602925dc33a2e3d0b3a486ae897f050c7bfb4", "sha256": "7ac1fd39805b59f9737ad09a5a7dcf07d4979d312aca707af1527a712e7b58d4"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 15573, "git_blob": "27176980b51c4d9e375fb1953fe2222608ace849", "sha256": "60873423b942eaa81d61ccdb732259a3cdc7c60533b92022ded29a7a6deaa99e"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "a6a4140c841c28509adc009ae8102fb934228d8f", "sha256": "ff2de66b710703f6bcb1c11e4b1c8600ed29f89e8d73a4f256c45a69f77565f7"}, "original_member": "source-before.json"}}, "job_id": "162225651832", "marker": {"bytes": 8014721, "sha256": "a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"}, "native_acceptance": False, "original_data_commit": "c25609d39aa4bbeb5cdfdb26e99921c751760eb0", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52441574576", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}
HELPER = {"bytes": 214416, "sha256": "d71d8f375f15a3a9474f6f2c169f5dd2925fdabe87804eefdd26a53bcdb0f811", "git_blob": "bf484d798dc5ac67dac27e5292a0b9a94ca8d46f"}

THREE_PRODUCER_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_OUTPUT_CONTRACT = json.loads(r'''{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"}''')
THREE_TARGET_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_SELECTION = json.loads(r'''{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"}''')
THREE_CANDIDATE = json.loads(r'''{"commit":"8df2161cb63749e8891d6b88507b427410fda83d","tree":"e36401a77da24d1c9c29af4f13d60964a42970d7"}''')
THREE_SOURCE_COUNTS = json.loads(r'''{"modules":7253,"mathematical_inputs":7913,"projects":656,"endpoints":13267}''')
THREE_MODULES = json.loads(r'''["P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture","P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor","P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture"]''')
THREE_PROJECTS = json.loads(r'''["OneLowTwoBackEightDeparture","OneLowTwoBackNineCorridor","OneLowTwoBackOddDeparture"]''')
THREE_CHANGES = json.loads(r'''[{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean","mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean","mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},{"path":"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean","mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json","mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json","mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},{"path":"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json","mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"}]''')
THREE_ARTIFACT_ROLES = json.loads(r'''["job-started.json","delta-admission.json","cache-source-check.json","delta-source-before.json","delta-source-after.json","delta-verification.json","runtime/runtime-preparation.json","step-outcomes.json","control-admission.json","control-admission.log","synthetic-delta-policy-tests.json","synthetic-delta-policy-tests.log","source-cache-preflight.json","source-cache-preflight.log","elan-install.json","elan-install.log","runtime-setup.json","runtime-setup.log","source-before.json","source-before.log","canonical-verification.json","canonical-verification.log","nine-corridor-full-type-audit.json","nine-corridor-full-type-audit.log","eight-departure-full-type-audit.json","eight-departure-full-type-audit.log","odd-departure-full-type-audit.json","odd-departure-full-type-audit.log","source-after.json","source-after.log"]''')
THREE_CONTROLLER_ROLES = json.loads(r'''["binding.json","plan.json","selection.json","source-correspondence.json","source-review.json","input-review.json","authority.json","lease-proof.json","component-review-00.json","candidate-review.json","candidate-adoption.json"]''')

RETAINED_R3 = json.loads(r'''{"mode":"RETAINED_EXACT_R3_LITERAL_AUDITS_WITH_ZERO_NEW_REPLAY_CREDIT","historical":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"source_commit":"8df2161cb63749e8891d6b88507b427410fda83d","source_tree":"e36401a77da24d1c9c29af4f13d60964a42970d7","ci":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"mode":"changed","conclusion":"success","job_conclusion":"success","controller_commit":"0a877361138184acb2a49a4f3993708765e411e8","controller_tree":"e6c9b409cdd4f37d7583459d56657ac32d33585a"}},"files":{"lean/P196/Foundations/LychrelDigitSums.lean":{"mode":"100644","bytes":218869,"sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889","git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackBoundary.lean":{"mode":"100644","bytes":11946,"sha256":"296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb","git_blob":"139d6701dc53c4101444fd641a96917c2d38aa4b"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean":{"mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean":{"mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean":{"mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json":{"mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json":{"mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json":{"mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"},"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean":{"mode":"100644","bytes":6621,"sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f","git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6"},"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean":{"mode":"100644","bytes":9715,"sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188","git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2"},"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean":{"mode":"100644","bytes":7250,"sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f","git_blob":"a402986da61df46b060c02594c57b13cfcaf803f"},"lean/lake-manifest.json":{"mode":"100644","bytes":110,"sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331","git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e"},"lean/lakefile.toml":{"mode":"100644","bytes":105,"sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647","git_blob":"c042d94099d3a864983ba27e588b25363f244414"},"lean/lean-toolchain":{"mode":"100644","bytes":25,"sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea","git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74"}},"dependency_imports":{"P196.Foundations.LychrelDigitSums":["Std"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary":["P196.Foundations.LychrelDigitSums"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"]},"records":{"root-acceptance.json":{"bytes":13006,"sha256":"8355efa2917fd395f1a1062cf8ef1cef0881e9bd3eb5a4e096cda517e44fca49","git_blob":"45631ca295a4ba3a6d74aad1bac34c1267989eea"},"admitted.json":{"bytes":14849,"sha256":"645e20184e0fb72019ccd4abef4f35c4ef60aa5773bcb37325fbe0d3da64d9fa","git_blob":"6f79b9611e05768ea8125eb0d9661d7465c68039"},"independent-acceptance.json":{"bytes":24126,"sha256":"042ed55bcd139836ed513f2c3fe17c2a403feef85d032bee04f87f008412f89e","git_blob":"aa5b0ed3ee0091f2952d7a0af4adc53292ca1536"},"source-binding.json":{"bytes":6156,"sha256":"e711640b72843ab3d3fa26425a05598012b509ceb4d9440b329cddc6bd673d2d","git_blob":"611c4d93b47ebdad9399c6dfa8d33cb4f17e50cb"},"selection.json":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"plan.json":{"bytes":23712,"sha256":"235427f9238c687b987644b7b8000f2e2b6b3b7346ff4746a9e5c0b64d27cba9","git_blob":"cf795bb84e0fbf795db3007ca9349be57836ac19"},"output-contract.json":{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"},"target-manifest.json":{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"},"source-equivalence-review.json":{"bytes":10845,"sha256":"82f069d0ae0d79e2446732f241aba5e0eb8a0439bbb115cef8fd3fa11ec13d98","git_blob":"3d8308a432ff5ee83c570236eaaa79d0fe8cd773"},"source-equivalence-evidence.json":{"bytes":715431,"sha256":"08f5df8dc5133d461f171a350390b6c3c53068bcc25aa8b613a52a4c0628965a","git_blob":"9a08d3a48a2bcb70dcb4ae92056fecf92da72e4a"},"runtime.json":{"bytes":15103,"sha256":"e970265c11cd3304b5131705129aa6f14d30104b00e1508a2c94ab737e9464c2","git_blob":"b9b570ecdc52c488b64d1c6b80c6c41f55bd1305"},"nine-corridor-full-type-audit.json":{"bytes":1958,"sha256":"84ca12869da1b28c7d9082cf01ed9a85c9ec0982befe56bc01982611641a35a1","git_blob":"74156369e6b1025a1400247f287bdc48ade36337"},"nine-corridor-full-type-audit.log":{"bytes":392,"sha256":"e6661a3a63cf9efb17c6167af50bb26c85d9f1af4c9be209d6c68cb8f5fc7856","git_blob":"f5b520e899aa458405274c444b08c68893c15536"},"eight-departure-full-type-audit.json":{"bytes":1964,"sha256":"b484e116d0324febc6e4976b25105233ad08fd974fac5ed787b6e651b41e4225","git_blob":"3657346f2937483d9046c14fd99fefded8fcf19c"},"eight-departure-full-type-audit.log":{"bytes":438,"sha256":"2895ae23de278e7d04489ef113635515cca79aa0b2ef8e83844da12ff558d709","git_blob":"32efb9697090fa1a4574b7ea49cd513067ae55af"},"odd-departure-full-type-audit.json":{"bytes":1955,"sha256":"b8f021d9f41b1ba8a3a49f59847d10b13d4687866079d749df8a6ab04dd9e041","git_blob":"9fefd28d573b446b7656e25346109e52f26c7af2"},"odd-departure-full-type-audit.log":{"bytes":439,"sha256":"6d53b1c049489c592da1bb3d417daffb2c196932a0b5db7c37e0db769de44284","git_blob":"625f887fa6e53a3d986a9081547c15eb9c61c1d5"}},"context":{"GITHUB_EVENT_NAME":"push","GITHUB_JOB":"native_delta","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"52027032630","GITHUB_SHA":"0a877361138184acb2a49a4f3993708765e411e8","GITHUB_WORKFLOW":"Verify three exact OneLow additions with the fixed j1 policy","P196_CANDIDATE_COMMIT":"8df2161cb63749e8891d6b88507b427410fda83d","P196_CANDIDATE_TREE":"e36401a77da24d1c9c29af4f13d60964a42970d7"},"source_root":"/home/runner/work/p196-algorithm/p196-algorithm/repository","argument_counts":[60,74,79],"new_native_executions":0,"inherited_replay_credit":0}''')


def eligible(T, binding, outcome, terminal):
    return (
        outcome.get("schema") == "p196.native-evidence-hosted.actual-outer-outcome.v1"
        and outcome.get("status") == "ACTUAL_CHILD_EXIT_OBSERVED_NOT_ACCEPTANCE"
        and type(outcome.get("returncode")) is int and outcome["returncode"] == 0
        and type(outcome.get("actual_child_returncode")) is int
        and outcome["actual_child_returncode"] == 0
        and outcome.get("child_creation_attempted") is True
        and outcome.get("process_handle_created") is True
        and outcome.get("process_started") is True
        and outcome.get("direct_child_reaped") is True
        and outcome.get("owned_descendant_cleanup_complete") is True
        and outcome.get("interruption") is None and outcome.get("signal") is None
        and outcome.get("error") is None and outcome.get("native_runs") == 0
        and outcome.get("old_runtime_acceptance_recreated") is False
        and terminal.get("schema") == "p196.native-evidence-packaging.execution-receipt.v1"
        and terminal.get("status") == "PACKAGED_AND_CANONICALLY_VALIDATED"
        and terminal.get("source") == {"commit": binding["candidate"]["commit"],
                                       "tree": binding["candidate"]["tree"]}
        and terminal.get("source_and_git_guards_passed") is True
        and terminal.get("candidate_commit_created") is False
        and terminal.get("refs_updated") is False
        and terminal.get("native_invocations") == 0
        and terminal.get("original_endpoint_calls") == 0
        and terminal.get("index_writes") == 0 and terminal.get("ref_writes") == 0
        and type(terminal.get("single_full_current_run_claimed")) is bool
        and terminal.get("outer_returncode") is None
        and terminal.get("acceptance_requires_actual_outer_exit_zero") is True
        and terminal.get("process_exit_code_intended") == 0
        and terminal.get("actual_outer_exit_record_required") is True
        and terminal.get("stop_signal") is None
        and terminal.get("map_accounting_and_final_publication") is None
    )

def source_identity(T, path, maximum):
    path = T.real(path)
    before = path.lstat()
    T.need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
           and before.st_nlink == 1 and before.st_size <= maximum,
           "Successful output is not a bounded owned independent regular file")
    raw = T.read(path, maximum)
    T.need(T.stamp(path.lstat()) == T.stamp(before), "Successful output changed")
    mode = "100755" if before.st_mode & 0o111 else "100644"
    return raw, {**T.pin(raw), "mode": mode}, T.stamp(before)


def api(T, method, suffix, token, payload, deadline):
    T.deadline()
    remaining = deadline - time.monotonic()
    T.need(remaining > 0, "Finite complete-output export deadline reached")
    T.need((method == "POST" and suffix == "/git/blobs")
           or (method == "GET" and re.fullmatch(r"/git/blobs/[0-9a-f]{40}", suffix)),
           "Large response route is restricted to immutable Git blobs")
    body = None if payload is None else T.encoded(payload)
    T.need(body is None or len(body) <= 4 * ((MAX_BODY + 2) // 3) + 4096,
           "Complete-output request-body bound exceeded")
    request = urllib.request.Request("https://api.github.com/repos/" + T.REPOSITORY + suffix,
        data=body, method=method,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    pieces, length = [], 0
    try:
        with urllib.request.build_opener(T.NoRedirect()).open(
                request, timeout=min(HTTP_SECONDS, remaining)) as response:
            while True:
                T.deadline()
                T.need(time.monotonic() < deadline, "Complete-output response deadline")
                block = response.read(1024 * 1024)
                if not block:
                    break
                length += len(block)
                T.need(length <= MAX_RESPONSE, "Complete-output response bound exceeded")
                pieces.append(block)
    except urllib.error.HTTPError as error:
        raise RuntimeError("Successful-output Git blob HTTP status " + str(error.code)) from None
    result = T.parse(b"".join(pieces))
    T.need(time.monotonic() < deadline, "Complete-output API deadline")
    return result


def upload(T, raw, token, expected, deadline, attempts):
    T.need(0 < len(raw) <= MAX_BODY and T.pin(raw) == T.triple(expected),
           "Complete-output upload identity or body bound differs")
    attempt = {"path": expected["path"], "identity": T.triple(expected),
               "created": False, "full_remote_readback": False}
    attempts.append(attempt)
    created = api(T, "POST", "/git/blobs", token,
                  {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}, deadline)
    T.need(created.get("sha") == expected["git_blob"], "Complete server Git blob differs")
    attempt["created"] = True
    observed = api(T, "GET", "/git/blobs/" + expected["git_blob"], token, None, deadline)
    T.need(observed.get("sha") == expected["git_blob"]
           and observed.get("encoding") == "base64", "Complete server blob response differs")
    value = observed.get("content")
    T.need(isinstance(value, str) and len(value) <= MAX_RESPONSE,
           "Bounded complete base64 blob content required")
    decoded = base64.b64decode(value.replace("\n", ""), validate=True)
    T.need(decoded == raw and T.pin(decoded) == T.triple(expected),
           "Full server byte readback differs from the actual output")
    attempt["full_remote_readback"] = True
    return {"path": expected["path"], "mode": expected["mode"], "type": "blob",
            "sha": expected["git_blob"], "identity": T.triple(expected),
            "complete_runner_byte_readback": True}



class Captured:
    """Read only exact regular-file entries already present in the sealed capsule."""

    def __init__(self, T, entries, deadline):
        T.need(isinstance(entries, list) and len(entries) <= T.MAX_FILES,
               "Bounded captured-original inventory required")
        self.T, self.deadline, self.entries, self.used = T, deadline, {}, {}
        for entry in entries:
            name = entry["source_path"]
            T.need(isinstance(name, str) and name not in self.entries,
                   "Duplicate captured original path")
            self.entries[name] = entry

    def clock(self):
        self.T.deadline()
        self.T.need(time.monotonic() < self.deadline,
                    "Finite captured-output export deadline reached")

    def read(self, path, maximum=MAX_METADATA):
        self.clock()
        path = self.T.real(path)
        name = str(path)
        entry = self.entries.get(name)
        self.T.need(isinstance(entry, dict) and type(entry["bytes"]) is int
                    and 0 <= entry["bytes"] <= maximum,
                    "Required original was not captured within the finite read bound")
        raw, actual, observed = source_identity(self.T, path, maximum)
        self.T.need(self.T.triple(actual) == self.T.triple(entry)
                    and stat.S_IMODE(observed[2]) == entry["mode"],
                    "Current retained bytes or mode differ from the complete capsule")
        record = {"identity": self.T.pin(raw), "filesystem_mode": entry["mode"],
                  "capsule_member": entry["member"], "stamp": observed,
                  "maximum": maximum}
        if name in self.used:
            self.T.need(self.used[name] == record, "Captured original changed between reads")
        self.used[name] = record
        return raw

    def json(self, path, maximum=MAX_METADATA):
        return self.T.parse(self.read(path, maximum))

    def recheck(self):
        for name in list(self.used):
            self.read(name, self.used[name]["maximum"])

    def pins(self):
        return {name: {k: v for k, v in item.items() if k not in ("stamp", "maximum")}
                for name, item in sorted(self.used.items())}


def parent_set(T, paths):
    result = set()
    for name in paths:
        current = Path(T.relative(name)).parent
        while current != Path("."):
            result.add(current.as_posix())
            current = current.parent
    return sorted(result)


def tree_identities(T, files):
    root = {}
    for name, item in files.items():
        parts = Path(T.relative(name)).parts
        node = root
        for part in parts[:-1]:
            existing = node.setdefault(part, {})
            T.need(isinstance(existing, dict), "Tree file/directory collision")
            node = existing
        T.need(parts[-1] not in node, "Duplicate tree entry")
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


def validate_census(T, census):
    T.need(isinstance(census, dict) and set(census) == {"files", "directories", "bytes"}
           and isinstance(census["files"], dict) and 0 < len(census["files"]) <= 50000,
           "Complete captured source census required")
    total = 0
    for name, row in census["files"].items():
        T.relative(name)
        T.need(".git" not in Path(name).parts and ".lake" not in Path(name).parts
               and "__pycache__" not in Path(name).parts
               and not name.endswith((".pyc", ".pyo"))
               and isinstance(row, dict) and set(row) == {"bytes", "sha256", "git_blob", "mode"}
               and type(row["bytes"]) is int and 0 <= row["bytes"] <= 1024 ** 3
               and isinstance(row["sha256"], str)
               and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
               and isinstance(row["git_blob"], str)
               and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
               and row["mode"] in ("100644", "100755"), "Captured source tuple differs")
        total += row["bytes"]
    T.need(type(census["bytes"]) is int and census["bytes"] == total <= 16 * 1024 ** 3
           and census["directories"] == parent_set(T, census["files"]),
           "Captured complete source byte/directory census differs")


def math_map(census):
    return {path: item["git_blob"] for path, item in sorted(census["files"].items())
            if path.startswith("lean/") and ".lake" not in Path(path).parts
            and (path.endswith((".lean", ".json", ".toml"))
                 or Path(path).name == "lean-toolchain")}


def extension_evidence(T, native, terminal, actual_input, captured, base_inputs):
    extension = native["binding"].get("extension")
    if extension is None:
        T.need(actual_input.get("admitted_extensions") == []
               and terminal.get("extension_admission") is None
               and terminal.get("ordered_original_delta_reports") == [],
               "Unexpected extension acceptance without an original extension")
        return base_inputs, BASE_OUTPUTS, None
    T.need(extension.get("producer_manifest") == THREE_PRODUCER_MANIFEST
           and T.triple(extension["producer_contract"]) == THREE_OUTPUT_CONTRACT
           and T.triple(extension["target_manifest"]) == THREE_TARGET_MANIFEST
           and T.triple(extension["selection"]) == THREE_SELECTION
           and {"commit": extension["source_commit"], "tree": extension["source_tree"]}
               == THREE_CANDIDATE,
           "Captured new-three producer and exact target contract differ")
    for field in ("selection", "source_binding", "producer_contract",
                  "target_manifest", "independent_acceptance", "report"):
        raw = captured.read(extension[field]["path"], MAX_METADATA)
        T.need(T.pin(raw) == T.triple(extension[field]),
               "Captured extension input identity differs: " + field)
    originals = extension["original_evidence"]
    required = set(THREE_ARTIFACT_ROLES) | {
        "provider-run", "provider-job", "original-zip", "member-manifest"}
    required |= {"controller/" + name for name in THREE_CONTROLLER_ROLES}
    T.need(isinstance(originals, dict) and required <= set(originals)
           and sum(T.triple(value)["bytes"] for value in originals.values()) <= MAX_ORIGINAL_INPUT,
           "Complete extension original custody roles or bounds differ")
    runtime_raw = captured.read(originals["runtime/runtime-preparation.json"]["path"], MAX_METADATA)
    T.need(T.pin(runtime_raw) == T.triple(originals["runtime/runtime-preparation.json"]),
           "Captured original extension runtime differs")
    runtime = T.parse(runtime_raw)
    commands = runtime.get("commands")
    T.need(isinstance(commands, list) and 0 < len(commands) <= 64,
           "Captured finite runtime command population differs")
    command_roles = {"runtime/runtime-command-" + format(i, "03d") + ".log"
                     for i in range(1, len(commands) + 1)}
    T.need(set(originals) == required | command_roles,
           "Captured extension roles differ from its original runtime")
    for role, descriptor in sorted(originals.items()):
        body = captured.read(descriptor["path"],
                             MAX_ORIGINAL_INPUT if role == "original-zip" else MAX_METADATA)
        T.need(T.pin(body) == T.triple(descriptor),
               "Captured original extension identity differs: " + role)
        del body
    for number, command in enumerate(commands, 1):
        role = "runtime/runtime-command-" + format(number, "03d") + ".log"
        pin = T.triple(originals[role])
        T.need(command.get("log") == Path(role).name
               and command.get("status") == "passed" and command.get("returncode") == 0
               and command.get("log_bytes") == pin["bytes"]
               and command.get("log_sha256") == pin["sha256"],
               "Captured original runtime command/log correspondence differs")
    source_binding = captured.json(extension["source_binding"]["path"])
    T.need(source_binding["candidate"] == THREE_CANDIDATE
           and source_binding["base"] == {"commit": BASE_COMMIT, "tree": BASE_TREE}
           and T.triple(originals["controller/binding.json"]) == T.triple(extension["source_binding"])
           and T.triple(originals["delta-verification.json"]) == T.triple(extension["report"]),
           "Captured controller binding or raw extension report differs")
    after = captured.json(originals["delta-source-after.json"]["path"])
    report = captured.json(extension["report"]["path"])
    current_inputs = dict(base_inputs)
    T.need(not set(current_inputs) & {row["path"] for row in THREE_CHANGES},
           "New extension paths overlap the baseline")
    current_inputs.update({row["path"]: row["git_blob"] for row in THREE_CHANGES})
    T.need(len(current_inputs) == THREE_SOURCE_COUNTS["mathematical_inputs"]
           and after.get("schema") == "p196.migrated-native-delta.check.v1"
           and after.get("status") == "changed-native-passed" and after.get("action") == "after"
           and after.get("candidate") == THREE_CANDIDATE
           and after.get("base") == source_binding["base"]
           and after.get("binding") == T.triple(extension["source_binding"])
           and after.get("report") == T.triple(extension["report"])
           and after["source"]["input_git_blob_sha1"] == current_inputs
           and after.get("full_union_acceptance") is False
           and after.get("base_modules_accepted_by_this_run") == 0
           and after.get("successful_full_base_acceptance") is None
           and after.get("composition_required") is True
           and after.get("independent_native_acceptance") is None,
           "Captured extension scope or original complete input map differs")
    replay = report["phases"]["kernel_replay"]
    T.need(report.get("schema") == 1 and report.get("status") == "passed"
           and report.get("errors") == [] and report.get("mode") == "changed"
           and report.get("base") == BASE_COMMIT
           and report.get("source_commit") == THREE_CANDIDATE["commit"]
           and report.get("requested_build_modules") == THREE_MODULES
           and report.get("requested_audit_projects") == THREE_PROJECTS
           and report.get("registered_projects") == THREE_SOURCE_COUNTS["projects"]
           and report.get("registered_endpoint_entries") == THREE_SOURCE_COUNTS["endpoints"]
           and replay.get("module_count") == replay.get("requested_replay_count") == 3
           and replay.get("accepted_unchanged_count") == replay.get("incomplete_count") == 0
           and report["phases"]["axioms"].get("endpoint_entries_checked") == 9
           and len(after["full_type_audits"]) == 3,
           "Captured exact original changed verification did not pass")
    ci = extension["ci"]
    T.need(ci["mode"] == "changed" and ci["run_id"] == extension["run_id"]
           and ci["attempt"] == extension["attempt"] == 1
           and ci["conclusion"] == ci["job_conclusion"] == "success",
           "Captured actual successful extension provider is absent")
    admitted = {
        "run_id": extension["run_id"], "source_commit": THREE_CANDIDATE["commit"],
        "source_tree": THREE_CANDIDATE["tree"], "base": BASE_COMMIT,
        "producer_manifest": THREE_PRODUCER_MANIFEST,
        "producer_contract": THREE_OUTPUT_CONTRACT, "target_manifest": THREE_TARGET_MANIFEST,
        "selection": THREE_SELECTION, "source_binding": T.triple(extension["source_binding"]),
        "report": T.triple(extension["report"]), "ci": ci,
        "original_evidence": {name: T.triple(value) for name, value in originals.items()},
        "independent_acceptance": T.triple(extension["independent_acceptance"]),
        "native_evidence_accepted": True, "fresh_official_replays": 3,
        "accepted_unchanged_replays": 0, "audited_projects": 3, "audited_endpoints": 9,
        "literal_full_type_audits": 3, "compiler_policy": COMPILER_POLICY,
        "full_baseline_acceptance_transferred": False}
    T.need(actual_input.get("admitted_extensions") == [admitted]
           and terminal.get("extension_admission") == admitted
           and terminal.get("ordered_original_delta_reports") == [T.triple(extension["report"])],
           "Distinct actual Root extension acceptance differs")
    return current_inputs, OUTPUTS, {"request": extension, "report": report, "after": after}


def validate_retained_literal_export(T, native, terminal, actual_input, captured,
                                     original_binding, runtime, before, after, worker):
    retained = native["binding"].get("retained_literal_audits")
    T.need(isinstance(retained, dict) and set(retained) == {"mode", "records"}
           and retained["mode"] == RETAINED_R3["mode"]
           and isinstance(retained["records"], dict)
           and set(retained["records"]) == set(RETAINED_R3["records"]),
           "Captured separate retained R3 input roles differ")
    originals = {}
    for name, pin in sorted(RETAINED_R3["records"].items()):
        descriptor = retained["records"][name]
        raw = captured.read(descriptor["path"], MAX_METADATA)
        copy = captured.read(worker / "original-inputs" / ("retained-r3-" + name), MAX_METADATA)
        T.need(T.triple(descriptor) == pin and T.pin(raw) == pin and copy == raw,
               "Captured retained R3 original or complete worker custody differs: " + name)
        originals[name] = raw
    state = original_binding["source"]
    T.need(all(state["tracked_inventory"].get(path) ==
               {"mode": pin["mode"], "bytes": pin["bytes"], "sha256": pin["sha256"],
                "blob": pin["git_blob"]}
               and before["files"].get(path) == after["files"].get(path) == pin
               for path, pin in RETAINED_R3["files"].items()),
           "Captured final FULL or before/after packaging changed a retained R3 source tuple")
    T.need(all(state["source_modules_sha256"].get(module) ==
               RETAINED_R3["files"]["lean/" + module.replace(".", "/") + ".lean"]["sha256"]
               for module in RETAINED_R3["dependency_imports"]),
           "Captured five-module retained R3 closure differs")
    old_runtime = T.parse(originals["runtime.json"])
    def runtime_key(value):
        return {"toolchain": value["toolchain"], "lean_commit": value["lean_commit"],
                "checker_commit": value["checker_commit"],
                "lean_version": value["lean"]["version"],
                "lean_native": {key: value["lean"]["native"][key] for key in ("bytes", "sha256")},
                "checker_native": {key: value["checker_native"][key] for key in ("bytes", "sha256")},
                "compiler_policy": value["compiler_policy"]}
    old_key = runtime_key(old_runtime)
    T.need(old_key == runtime_key(runtime) and old_key["compiler_policy"] == COMPILER_POLICY,
           "Captured current and retained R3 official runtime identities differ")
    peer = T.parse(originals["independent-acceptance.json"])
    literals = peer["literal_audits"]
    T.need(len(literals) == 3
           and [row["full_argument_count"] for row in literals] == [60, 74, 79]
           and all(row["literal_examples"] == 3 for row in literals),
           "Captured retained R3 literal full types or original argument counts differ")
    full = native["binding"]["full"]
    expected = {
        "mode": RETAINED_R3["mode"], "historical": RETAINED_R3["historical"],
        "records": RETAINED_R3["records"], "source_files": RETAINED_R3["files"],
        "source_files_fingerprint_sha256": hashlib.sha256(json.dumps(
            RETAINED_R3["files"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest(),
        "dependency_imports": RETAINED_R3["dependency_imports"],
        "final_candidate": {"commit": BASE_COMMIT, "tree": BASE_TREE},
        "final_full": {"run_id": full["run_id"], "source_binding": T.triple(full["source_binding"]),
                       "fresh_official_replays": FULL_MODULES, "accepted_unchanged_replays": 0},
        "runtime": old_key, "literal_audits": literals,
        "new_native_executions": 0, "inherited_replay_credit": 0,
        "final_fresh_full_required": True,
        "historical_full_baseline_acceptance_transferred": False}
    T.need(terminal.get("retained_literal_audits") ==
           actual_input.get("admitted_retained_literal_audits") == expected,
           "Captured helper and genuine Root INPUT retained R3 bindings differ")


def validate_evidence(T, binding, request_raw, outcome, terminal, captured):
    T.need(all(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value)
               for value in (BASE_COMMIT, BASE_TREE))
           and all(type(value) is int and 0 < value <= maximum for value, maximum in
                   ((FULL_INPUTS, 16384), (FULL_MODULES, 8192),
                    (FULL_PROJECTS, 2048), (FULL_ENDPOINTS, 65536))),
           "Final repaired FULL source/count literals remain unbound")
    worker = Path(binding["paths"]["output"])
    outer = Path(binding["paths"]["outer"])
    source = Path(binding["paths"]["source_root"])
    native_descriptor = binding["native_request"]
    native_path = Path(binding["paths"]["input_root"]) / "native-request.json"
    T.need(native_descriptor["path"] == str(native_path)
           and outcome["request_sha256"] == hashlib.sha256(request_raw).hexdigest()
           and outcome["native_request"] == T.triple(native_descriptor)
           and captured.json(outer / "outcome.json") == outcome,
           "Actual caller outcome does not bind the exact hosted and native requests")
    native_raw = captured.read(native_path, 1024 * 1024)
    T.need(T.pin(native_raw) == T.triple(native_descriptor), "Captured native request differs")
    native = T.parse(native_raw)
    T.need(native.get("schema") == "p196.native-evidence-packaging.request.v1",
           "Actual native request schema differs")
    b = native["binding"]
    T.need(b["helper_source"] == HELPER
           and b["action"] == "PACKAGE_ADMITTED_FRESH_CANONICAL_FULL"
           and b["scope"] == "FRESH_ISOLATED_CANDIDATE_ONLY"
           and b["candidate_commit"] == binding["candidate"]["commit"]
           and b["candidate_tree"] == binding["candidate"]["tree"]
           and b["repository"] == binding["paths"]["repository"]
           and b["output"] == str(worker)
           and b["private_runtime_root"] == binding["paths"]["private_runtime_root"]
           and b["current_preimages"] == CURRENT
           and b["authority"]["executor"] == binding["owner"]
           and b["authority"]["fence"] == binding["fence"]
           and b["authority"]["expires_at"] == binding["expires_at"],
           "Actual helper action, source, scope, authority or candidate differs")
    manifest_raw = captured.read(source / "source-manifest.json")
    T.need(T.pin(manifest_raw) == T.triple(binding["source_manifest"]),
           "Captured executable source manifest differs")
    manifest = T.parse(manifest_raw)
    for name, pin in manifest["files"].items():
        body = captured.read(source / T.relative(name))
        T.need(T.pin(body) == T.triple(pin)
               and captured.used[str(source / name)]["filesystem_mode"] == pin["filesystem_mode"],
               "Captured executable source bytes or mode differ")
    T.need(T.triple(manifest["files"]["package_native_evidence.py"]) == HELPER,
           "Captured packager is not the exact independently admitted helper")
    full = b["full"]
    T.need(full["source_commit"] == BASE_COMMIT and full["source_tree"] == BASE_TREE
           and full["ci"]["mode"] == "full"
           and full["ci"]["run_id"] == full["run_id"]
           and full["ci"]["conclusion"] == full["ci"]["job_conclusion"] == "success",
           "Captured genuine fresh full identity is incomplete")
    original_binding_raw = captured.read(full["source_binding"]["path"], MAX_METADATA)
    T.need(T.pin(original_binding_raw) == T.triple(full["source_binding"]),
           "Captured original full source binding differs")
    original_binding = T.parse(original_binding_raw)
    T.need(original_binding["candidate_commit"] == BASE_COMMIT
           and original_binding["candidate_tree"] == BASE_TREE,
           "Captured original full candidate differs")
    base_inputs = original_binding["source"]["mathematical_inputs"]
    T.need(isinstance(base_inputs, dict) and len(base_inputs) == FULL_INPUTS,
           "Complete original baseline input map required")
    report_raw = captured.read(full["report"]["path"], MAX_METADATA)
    T.need(T.pin(report_raw) == T.triple(full["report"]),
           "Captured original complete full report differs")
    report = T.parse(report_raw)
    T.need(report.get("status") == "passed" and report.get("mode") == "full"
           and report.get("source_commit") == BASE_COMMIT and report.get("errors") == []
           and len(report["requested_build_modules"]) == FULL_MODULES
           and report["registered_projects"] == FULL_PROJECTS
           and report["registered_endpoint_entries"] == FULL_ENDPOINTS
           and report["phases"]["kernel_replay"]["accepted_unchanged_count"] == 0
           and report["phases"]["kernel_replay"]["requested_replay_count"] == FULL_MODULES,
           "Captured original full scope is not complete fresh verification")
    del report_raw
    originals = full["original_evidence"]
    T.need(isinstance(originals, dict) and set(originals) == FULL_ORIGINAL_ROLES |
           ({FULL_OPTIONAL_ORIGINAL_ROLE} if FULL_OPTIONAL_ORIGINAL_ROLE in originals else set())
           and sum(T.triple(value)["bytes"] for value in originals.values()) <= MAX_ORIGINAL_INPUT,
           "Complete original FULL evidence roles/bounds differ")
    for role, descriptor in sorted(originals.items()):
        body = captured.read(descriptor["path"],
                             MAX_ORIGINAL_INPUT if role == "original-zip" else MAX_METADATA)
        T.need(T.pin(body) == T.triple(descriptor),
               "Captured original FULL evidence identity differs: " + role)
        del body
    preflight = T.parse(captured.read(originals["cache-source-check.json"]["path"], 1024 * 1024))
    runtime = T.parse(captured.read(originals["runtime/runtime-preparation.json"]["path"], MAX_METADATA))
    T.need(original_binding.get("compiler_policy_execution", {}).get("mode") == "same-policy-build-progress"
           and original_binding["compiler_policy_execution"].get("donor") == FULL_PROGRESS_DONOR
           and original_binding["compiler_policy_execution"].get("cache_restore_allowed") is True
           and original_binding["compiler_policy_execution"].get("cache_fallback_allowed") is False
           and original_binding["compiler_policy_execution"].get("inherited_replay_acceptance") is False
           and original_binding["compiler_policy_execution"].get("fresh_official_replays_required") == FULL_MODULES
           and original_binding["compiler_policy_execution"].get("accepted_unchanged_count_required") == 0
           and preflight.get("action") == "same-policy-compilation-progress-fresh-replay-required"
           and preflight.get("previous_marker", {}).get("bytes") == FULL_PROGRESS_DONOR["marker"]["bytes"]
           and preflight.get("previous_marker", {}).get("sha256") == FULL_PROGRESS_DONOR["marker"]["sha256"]
           and preflight.get("compilation_progress", {}).get("donor") == FULL_PROGRESS_DONOR
           and preflight["compilation_progress"].get("inherited_replay_acceptance") is False
           and preflight["compilation_progress"].get("native_acceptance") is False
           and (FULL_OPTIONAL_ORIGINAL_ROLE in full["original_evidence"]) ==
               ("kernel-replay-ok.json" in preflight["compilation_progress"].get("preserved_originals", {}))
           and runtime.get("compiler_policy_transition", {}).get("status") ==
               "AUTHORIZED_SAME_POLICY_BUILD_PROGRESS_RUNTIME_SETUP"
           and runtime["compiler_policy_transition"].get("restored_build_census_sha256") ==
               preflight["compilation_progress"].get("build_census_sha256")
           and runtime["compiler_policy_transition"].get("preserved_originals") ==
               preflight["compilation_progress"].get("preserved_originals")
           and runtime["compiler_policy_transition"].get("inherited_replay_acceptance") is False
           and runtime["compiler_policy_transition"].get("native_acceptance") is False
           and preflight.get("policy_binding") == T.triple(full["source_binding"])
           and runtime["compiler_policy_transition"].get("binding") == T.triple(full["source_binding"])
           and runtime["replay_cache"].get("action") == "fresh-ledger-required"
           and runtime["replay_cache"].get("previous_binding_matches") is False
           and runtime["replay_cache"].get("previous_binding_parse_error") is None
           and runtime["replay_cache"].get("retained_previous_binding") is None
           and runtime["replay_cache"].get("canonical_ledger_entries_rewritten") is False
           and "ledger_before" not in runtime["replay_cache"] and "retained_ledger" not in runtime["replay_cache"],
           "Captured source/runtime does not describe authenticated build progress with fresh replay")
    capture = T.parse(captured.read(originals["native-build-capture.json"]["path"], 262144))
    T.need(capture == report["phases"]["build"].get("complete_streams")
           and capture.get("schema") == "p196.native-build.complete-streams.v1"
           and capture.get("status") == "COMPLETE_NATIVE_BUILD_STREAMS"
           and capture.get("complete") is True and capture.get("overflow") is False
           and capture.get("errors") == [] and capture.get("process_started") is True
           and type(capture.get("returncode")) is int and capture["returncode"] == 0
           and capture.get("argv") == ["lake", "build"] and capture.get("argv_exact") is True
           and capture.get("maximum_combined_bytes") == 16 * 1024 * 1024
           and capture.get("native_acceptance") is False
           and set(capture.get("streams", {})) == {"stdout", "stderr"},
           "Captured complete native build stdout/stderr receipt differs")
    stream_total = 0
    for stream_name in ("stdout", "stderr"):
        role = "native-build." + stream_name
        body = captured.read(originals[role]["path"], 16 * 1024 * 1024)
        T.need(capture["streams"][stream_name] == {"path": role, **T.pin(body)},
               "Captured complete native stream bytes differ")
        stream_total += len(body)
    T.need(type(capture.get("retained_bytes")) is int
           and capture["retained_bytes"] == stream_total <= 16 * 1024 * 1024
           and b.get("extension") is None,
           "Fresh FULL cannot omit native stream bytes or use historical extension credit")
    actual_input_raw = captured.read(native["input_review"]["path"], MAX_METADATA)
    T.need(T.pin(actual_input_raw) == T.triple(native["input_review"]),
           "Captured genuine Root native INPUT review differs")
    actual_input = T.parse(actual_input_raw)
    T.need(actual_input.get("status") == "PASS"
           and actual_input.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_INPUT"
           and actual_input.get("reviewer_task") == "/root"
           and actual_input.get("binding_sha256") == hashlib.sha256(json.dumps(
               b, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest()
           and actual_input.get("source_review") == T.triple(native["source_review"])
           and actual_input.get("admitted_full") == terminal["full_admission"]
           and terminal["full_admission"]["native_evidence_accepted"] is True
           and terminal["full_admission"]["report"] == T.triple(full["report"])
           and terminal["full_admission"]["source_binding"] == T.triple(full["source_binding"])
           and terminal["full_admission"]["source_commit"] == BASE_COMMIT
           and terminal["full_admission"]["source_tree"] == BASE_TREE
           and terminal["full_admission"]["compiler_policy"] == COMPILER_POLICY
           and terminal["full_admission"]["fresh_official_replays"] == FULL_MODULES
           and terminal["full_admission"]["accepted_unchanged_replays"] == 0,
           "Actual Root full original-evidence acceptance is missing or different")
    current_inputs, required_outputs, extension = extension_evidence(
        T, native, terminal, actual_input, captured, base_inputs)
    T.need(terminal.get("compiler_policy") == COMPILER_POLICY
           and terminal.get("historical_0103_or_delta_acceptance_transferred") is False
           and terminal.get("fresh_full_source") == {
               "commit": BASE_COMMIT, "tree": BASE_TREE, "run_id": full["run_id"]}
           and terminal.get("single_full_current_run_claimed") ==
               (extension is None and binding["candidate"]["commit"] == BASE_COMMIT),
           "Full-current provenance or physical-checkout qualification differs")
    cleanup_path = outer / "owned-process-custody.json"
    cleanup_raw = captured.read(cleanup_path)
    T.need(outcome["owned_process_custody"]["path"] == str(cleanup_path)
           and T.pin(cleanup_raw) == T.triple(outcome["owned_process_custody"]),
           "Actual owned-descendant custody descriptor differs")
    cleanup = T.parse(cleanup_raw)
    T.need(cleanup.get("schema") == "p196.native-evidence-hosted.owned-process-custody.v1"
           and cleanup.get("complete") is True and cleanup.get("direct_child_reaped") is True
           and cleanup.get("errors") == [] and cleanup.get("foreign_process_signals") == 0
           and cleanup.get("cleanup_deadline_reached") is False,
           "Actual caller cleanup is incomplete")
    phase = captured.json(outer / "phases/native-evidence-package.json")
    argv = outcome["argv"]
    command_record = captured.json(outer / "command.json")
    T.need(command_record.get("argv") == argv
           and command_record.get("cwd") == binding["paths"]["repository"]
           and command_record.get("request_sha256") == outcome["request_sha256"]
           and command_record.get("native_request") == T.triple(native_descriptor)
           and command_record.get("phase_seconds") == 1800
           and command_record.get("outer_timeout_seconds") == 1830
           and command_record.get("outer_kill_after_seconds") == 10
           and command_record.get("watchdog_seconds") == 1860
           and command_record.get("term_grace_seconds") == 60
           and command_record.get("kill_reap_seconds") == 10
           and command_record.get("native_execution") is False,
           "Original actual command receipt differs")
    T.need(isinstance(argv, list) and len(argv) == 22
           and isinstance(argv[0], str) and Path(argv[0]).is_absolute()
           and isinstance(argv[4], str) and Path(argv[4]).is_absolute()
           and argv[1:4] == ["--signal=TERM", "--kill-after=10s", "1830s"]
           and argv[5:14] == ["-I", "-B", str(source / "run_phase.py"),
                              "--evidence-dir", str(outer / "phases"), "--timeout",
                              "1800", "native-evidence-package", "--"]
           and argv[14:] == [argv[4], "-I", "-B", str(source / "package_native_evidence.py"),
                              "--request", str(native_path), "--request-sha256",
                              native_descriptor["sha256"]]
           and phase.get("schema_version") == 1 and phase.get("phase") == "native-evidence-package"
           and phase.get("status") == "passed"
           and type(phase.get("returncode")) is int and phase["returncode"] == 0
           and type(phase.get("runner_exit_code")) is int and phase["runner_exit_code"] == 0
           and phase.get("argv_exact") is True and phase.get("argv") == argv[14:]
           and phase.get("cwd") == outcome["cwd"] == binding["paths"]["repository"]
           and phase.get("timeout_seconds") == 1800
           and phase.get("interruption_signal") is None
           and not phase.get("terminated_remaining_descendants")
           and not phase.get("evidence_finalization_errors"),
           "Original phase, command, budget or actual exit differs")
    phase_log = captured.read(outer / "phases/native-evidence-package.log", MAX_BODY)
    log = phase["log"]
    T.need(log.get("path") == "native-evidence-package.log"
           and log.get("finalization") == "completed" and log.get("file_fsync_succeeded") is True
           and log.get("bytes") == len(phase_log)
           and log.get("sha256") == hashlib.sha256(phase_log).hexdigest()
           and log.get("stream_bytes") == len(phase_log)
           and log.get("stream_sha256") == hashlib.sha256(phase_log).hexdigest(),
           "Complete original phase log differs")
    del phase_log
    correspondence = captured.json(worker / "file-correspondence.json")
    T.need(correspondence.get("schema") == "p196.native-packaging.complete-file-correspondence.v1"
           and correspondence.get("source_commit") == binding["candidate"]["commit"]
           and correspondence.get("source_tree") == binding["candidate"]["tree"]
           and correspondence.get("isolated_result_tree") == terminal["isolated_result_tree"]
           and correspondence.get("counts") == {"replacements": 3, "additions": len(required_outputs) - 3, "removals": 0}
           and correspondence.get("all_other_source_bytes_and_modes_unchanged") is True
           and correspondence.get("git_index_refs_controls_unchanged") is True
           and correspondence.get("complete_inverse_bodies_retained") is True
           and correspondence.get("physical_map_application") is None
           and correspondence.get("current_owner_binding_required") is True
           and correspondence.get("native_execution") is False
           and correspondence.get("publication") is None, "Actual complete output correspondence differs")
    before, after = (captured.json(worker / name) for name in ("source-before.json", "source-after.json"))
    validate_census(T, before)
    validate_census(T, after)
    validate_retained_literal_export(T, native, terminal, actual_input, captured,
                                     original_binding, runtime, before, after, worker)
    T.need(len(before["files"]) == binding["candidate"]["tracked_files"],
           "Captured source count differs from the exact candidate")
    before_tree, before_subtrees = tree_identities(T, before["files"])
    after_tree, after_subtrees = tree_identities(T, after["files"])
    T.need(before_tree == binding["candidate"]["tree"]
           and after_tree == terminal["isolated_result_tree"]
           and before_subtrees.get("lean") == after_subtrees.get("lean")
           and math_map(before) == math_map(after) == current_inputs
           and len(current_inputs) == (FULL_INPUTS if extension is None else
                                      THREE_SOURCE_COUNTS["mathematical_inputs"]),
           "Captured source trees or exact mathematical input invariance differ")
    full_native = original_binding["source"]["native_inputs"]
    T.need(set(full_native) == set(base_inputs) | {
               ".gitattributes", "tools/verify.py", "tools/lean_source.py",
               "tools/registry_fragments.py"}
           and all(before["files"].get(path) == {
               "mode": row["mode"], "bytes": row["bytes"],
               "sha256": row["sha256"], "git_blob": row["blob"]}
               for path, row in full_native.items()),
           "A baseline mathematical or native side-input tuple differs")
    if extension is not None:
        T.need(all(before["files"].get(path) == row
                   for path, row in extension["after"]["source"]["native_files"].items()),
               "A captured extension native input tuple differs")
    git_before, git_after = (captured.json(worker / name) for name in ("git-before.json", "git-after.json"))
    T.need(isinstance(git_before, dict) and git_before == git_after
           and all(k in git_before for k in ("HEAD", "index", "config", "packed-refs", "shallow")),
           "Captured raw Git controls changed")
    operations = correspondence["operations"]
    T.need(isinstance(operations, list) and len(operations) == len(required_outputs)
           and all(isinstance(op, dict) for op in operations)
           and {op["path"] for op in operations} == set(required_outputs),
           "Exactly the admitted output paths are required")
    expected, seen_payloads = {}, set()
    model = dict(before["files"])
    for op in operations:
        name = op["path"]
        row = after["files"][name]
        T.need(op["mode"] == row["mode"] == "100644"
               and T.triple(row) == op["after"] and 0 < row["bytes"] <= MAX_BODY
               and op["before"] == before["files"].get(name)
               and op.get("published") is True and op.get("native_execution") is False
               and op.get("map_operation") is None
               and op.get("accounting_status") == "EXACT_FILE_CORRESPONDENCE_REQUIRES_CURRENT_OWNER_BINDING",
               "Published output identity, mode or accounting boundary differs")
        descriptor = op["complete_payload"]
        payload = Path(descriptor["path"])
        T.need(payload.parent == worker / "payloads"
               and re.fullmatch(r"[0-9]{2}\.bin", payload.name)
               and str(payload) not in seen_payloads and descriptor.get("filesystem_mode") == 0o600
               and T.triple(descriptor) == op["after"],
               "Genuine distinct retained payload mapping required")
        seen_payloads.add(str(payload))
        if name in CURRENT:
            T.need(op["action"] == "replace"
                   and T.triple(op["before"]) == CURRENT[name],
                   "Current-record replacement preimage differs")
            original = op["complete_original"]
            original_path = Path(original["path"])
            T.need(original_path.parent == worker / "preimages"
                   and re.fullmatch(r"[0-9]{2}\.bin", original_path.name)
                   and original.get("filesystem_mode") == 0o600
                   and T.triple(original) == CURRENT[name],
                   "Complete current preimage descriptor differs")
        else:
            T.need(op["action"] == "add" and op["before"] is None
                   and op["complete_original"] is None and op["content_edits"] == []
                   and op.get("inverse") == {"action": "remove_only_exact_added_path",
                                             "expected": op["after"]},
                   "Historical addition or exact inverse differs")
        model[name] = row
        expected[name] = {"path": name, **row, "payload": str(payload), "operation": op}
    T.need(model == after["files"] and set(after["files"]) - set(before["files"]) == set(required_outputs) - set(CURRENT)
           and sum(item["bytes"] for item in expected.values()) <= MAX_TOTAL_OUTPUTS,
           "Only the exact three replacements and declared additions may differ")
    for name, original in CURRENT.items():
        history = HISTORY + Path(name).name
        T.need(T.triple(expected[history]) == original
               and terminal["current_records"][name] == after["files"][name],
               "Historical copy or terminal current-record tuple differs")
    T.need({item["path"] for item in terminal["preserved_current_history"]}
           == {HISTORY + Path(name).name for name in CURRENT}
           and len(terminal["preserved_current_history"]) == 3,
           "Exactly three complete former-current records must be retained")
    for item in terminal["preserved_current_history"]:
        name = item["former_current_path"]
        T.need(name in CURRENT and item["path"] == HISTORY + Path(name).name
               and item["mode"] == "100644" and T.triple(item) == CURRENT[name],
               "Original current history record differs")
    T.need(terminal["baseline_archive"]["path"] == BASELINE_TAR
           and T.triple(terminal["baseline_archive"]) == T.triple(expected[BASELINE_TAR])
           and terminal["original_full_report"] == T.triple(full["report"])
           and terminal["original_full_source_binding"] == T.triple(full["source_binding"])
           and terminal["canonical_result"] == T.triple(expected["docs/audit/current_composition_validation.json"]),
           "Original full report, binary TAR or canonical stdout correspondence differs")
    commands = terminal["commands"]
    T.need(isinstance(commands, list) and len(commands) == 7
           and [row["name"] for row in commands] ==
               ["git-head", "git-commit", "git-tree", "git-index",
                "baseline-full", "compose", "input-identity"],
           "All seven original source and read-only canonical commands are required")
    for command in commands:
        name = command["name"]
        T.need(captured.json(worker / ("commands/" + name + ".json")) == command
               and type(command["returncode"]) is int and command["returncode"] == 0
               and command.get("process_started") is True and command.get("direct_child_reaped") is True
               and command.get("owned_gate_cleanup_complete") is True
               and command.get("timed_out") is False and command.get("native_execution") is False
               and command.get("termination_reason") is None
               and command.get("stop_signal_observed") is None
               and not command.get("output_limit_exceeded") and not command.get("cleanup_error"),
               "Actual canonical command status differs")
        for stream in ("stdout", "stderr"):
            path = worker / ("commands/" + name + "." + stream)
            data = captured.read(path, MAX_METADATA)
            T.need(command[stream]["path"] == str(path)
                   and command[stream]["identity"] == T.pin(data), "Canonical original stream differs")
            del data
    projection_before = captured.json(worker / "baseline/projection-before.json")
    projection_after = captured.json(worker / "baseline/projection-after.json")
    projection = captured.json(worker / "baseline/projection-correspondence.json")
    validate_census(T, projection_before)
    validate_census(T, projection_after)
    support_paths = {"tools/verify.py", "tools/lean_source.py", "tools/registry_fragments.py"}
    wanted = set(base_inputs) | support_paths
    T.need(projection_before == projection_after
           and set(projection_before["files"]) == wanted
           and math_map(projection_before) == base_inputs
           and all(projection_before["files"][path] == before["files"][path] for path in wanted)
           and projection.get("schema") == "p196.native-packaging.exact-baseline-projection.v1"
           and projection.get("classification") == "IDENTITY_PROJECTION_NOT_NEW_NATIVE_VERIFICATION"
           and projection.get("root") ==
               str(Path(binding["paths"]["private_runtime_root"]) / "baseline-input-projection")
           and projection.get("original_source_commit") == BASE_COMMIT
           and projection.get("original_source_tree") == BASE_TREE
           and projection.get("original_source_binding") == T.triple(full["source_binding"])
           and projection.get("complete_projection_tuples") == projection_before["files"]
           and projection.get("mathematical_input_count") == FULL_INPUTS
           and projection.get("read_only_identity_support") ==
               {path: projection_before["files"][path] for path in sorted(support_paths)}
           and projection.get("omitted_original_mathematical_inputs") == []
           and projection.get("extra_current_mathematical_inputs_excluded") == [
               {"path": path, **before["files"][path]}
               for path in sorted(set(current_inputs) - set(base_inputs))]
           and projection.get("extra_input_acceptance_from_projection") is False
           and projection.get("original_checkout_reconstruction_claimed") is False
           and projection.get("projected_tools_executed") is False
           and projection.get("git_metadata_copied") is False
           and projection.get("native_execution") is False,
           "Complete exact read-only baseline projection custody differs")
    expected_coverage = {
        "active_modules": FULL_MODULES, "mathematical_inputs": FULL_INPUTS,
        "registered_projects": FULL_PROJECTS, "endpoint_entries": FULL_ENDPOINTS,
        "unchanged_baseline_modules": FULL_MODULES, "new_modules": [],
        "extension_overlap_modules": [], "changed_registry_projects": [],
        "checked_extension_modules": 0, "extension_audited_projects": 0,
        "extension_audited_endpoint_entries": 0, "baseline_only_projects": FULL_PROJECTS,
        "baseline_only_endpoint_entries": FULL_ENDPOINTS}
    for name, inputs in (("baseline-full", base_inputs), ("compose", current_inputs)):
        value = captured.json(worker / ("commands/" + name + ".stdout"))
        pin = captured.used[str(worker / ("commands/" + name + ".stdout"))]["identity"]
        coverage, cohorts, mode = expected_coverage, [], "full-evidence"
        if name == "compose" and extension is not None:
            coverage = {
                "active_modules": THREE_SOURCE_COUNTS["modules"],
                "mathematical_inputs": THREE_SOURCE_COUNTS["mathematical_inputs"],
                "registered_projects": THREE_SOURCE_COUNTS["projects"],
                "endpoint_entries": THREE_SOURCE_COUNTS["endpoints"],
                "unchanged_baseline_modules": FULL_MODULES, "new_modules": THREE_MODULES,
                "extension_overlap_modules": [], "changed_registry_projects": THREE_PROJECTS,
                "checked_extension_modules": 3, "extension_audited_projects": 3,
                "extension_audited_endpoint_entries": 9, "baseline_only_projects": FULL_PROJECTS,
                "baseline_only_endpoint_entries": FULL_ENDPOINTS}
            cohorts = [{
                "source_commit": THREE_CANDIDATE["commit"], "base": BASE_COMMIT,
                "mode": "changed", "report_path": EXTENSION_PATH,
                "report_sha256": extension["request"]["report"]["sha256"],
                "selected_modules": 3, "audited_projects": 3, "endpoint_entries": 9,
                "accepted_unchanged_replay_keys": 0, "fresh_replays": 3,
                "new_modules": THREE_MODULES, "overlap_modules": [],
                "new_or_changed_contracts": THREE_PROJECTS,
                "source_tree_sha256": extension["report"]["source_tree_sha256"],
                "registry_sha256": extension["report"]["registry_sha256"],
                "base_context": {"kind": "exact-previous-source",
                                 "source_commit": BASE_COMMIT, "base_commit": BASE_COMMIT}}]
            mode = "composed"
            T.need(value.get("extension") == cohorts[0],
                   "Canonical singular extension alias differs")
        T.need(value.get("schema") == 2 and value.get("status") == "passed"
               and value.get("mode") == mode and value.get("errors") == []
               and value.get("extensions") == cohorts
               and value.get("input_git_blob_sha1") == inputs
               and value.get("coverage") == coverage
               and value["baseline"]["source_commit"] == BASE_COMMIT
               and value["baseline"]["audited_commit"] == BASE_COMMIT
               and value["baseline"]["ci"] == full["ci"]
               and value["baseline"]["archive_sha256"] == expected[BASELINE_TAR]["sha256"]
               and value["baseline"]["report_sha256"] == full["report"]["sha256"]
               and "postprocessing_recovery" not in value["baseline"],
               "Whole canonical full-evidence scope/provenance differs")
        if name == "baseline-full":
            T.need(terminal.get("baseline_projection_result") == pin
                   and terminal.get("baseline_projection_later_input_acceptance") is False,
                   "Projection canonical stdout identity/scope differs")
        else:
            T.need(pin == T.triple(expected["docs/audit/current_composition_validation.json"])
                   and value["coverage"] == terminal["coverage"]
                   and value["identity"] == terminal["identity"],
                   "Current validation is not the complete original canonical stdout")
    return expected


def check_payload(T, captured, item):
    raw = captured.read(item["payload"], MAX_BODY)
    T.need(T.pin(raw) == T.triple(item)
           and captured.used[item["payload"]]["filesystem_mode"] == 0o600,
           "Complete captured payload differs from its canonical output tuple")
    op = item["operation"]
    if item["path"] in CURRENT:
        old = captured.read(op["complete_original"]["path"], MAX_BODY)
        T.need(T.pin(old) == CURRENT[item["path"]]
               and captured.used[op["complete_original"]["path"]]["filesystem_mode"] == 0o600,
               "Captured complete replacement preimage differs")
        old_text, text = old.decode("utf-8"), raw.decode("utf-8")
        T.need(op["content_edits"] == [{"offset": 0, "old": old_text, "new": text}]
               and op["inverse_content_edits"] == [{"offset": 0, "old": text, "new": old_text}],
               "Complete current-record forward and inverse correspondence differs")
    return raw


def run(T, binding, request_raw, outcome, token, captured_entries, capsule_pin):
    """Return export eligibility separately from existing capsule custody and child status."""
    started = time.monotonic()
    deadline = min(started + MAX_SECONDS, T.START + 1200 - 180)
    attempts, exported = [], []
    expected = {}
    captured = None
    applied_limit = False
    old_limit = actual_limit = None
    status = "NOT_APPLICABLE_WITHOUT_ACTUAL_SUCCESS"
    failure = None
    terminal_pin = None
    try:
        T.need(time.monotonic() < deadline, "No optional export time remains after reserving custody")
        captured = Captured(T, captured_entries, deadline)
        worker = Path(binding["paths"]["output"])
        terminal_path = worker / "execution-receipt.json"
        if str(terminal_path) not in captured.entries:
            return {"schema": SCHEMA, "status": status, "capsule": capsule_pin,
                    "actual_worker_terminal": None, "actual_outer_returncode": outcome.get("returncode"),
                    "actual_child_returncode": outcome.get("actual_child_returncode"),
                    "candidate_adoption_allowed": False, "files": [], "attempts": [],
                    "native_or_publication_acceptance_inferred": False}
        terminal_raw = captured.read(terminal_path)
        terminal = T.parse(terminal_raw)
        terminal_pin = T.pin(terminal_raw)
        if not eligible(T, binding, outcome, terminal):
            return {"schema": SCHEMA, "status": status, "capsule": capsule_pin,
                    "actual_worker_terminal": terminal_pin,
                    "actual_outer_returncode": outcome.get("returncode"),
                    "actual_child_returncode": outcome.get("actual_child_returncode"),
                    "candidate_adoption_allowed": False, "files": [], "attempts": [],
                    "native_or_publication_acceptance_inferred": False}
        status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
        old_limit = resource.getrlimit(resource.RLIMIT_AS)
        soft, hard = old_limit
        target = ADDRESS_SPACE_LIMIT
        if soft != resource.RLIM_INFINITY:
            target = min(target, soft)
        if hard != resource.RLIM_INFINITY:
            target = min(target, hard)
        T.need(target > 0, "Actual address-space bound is unavailable")
        resource.setrlimit(resource.RLIMIT_AS, (target, hard))
        actual_limit = target
        applied_limit = True
        expected = validate_evidence(T, binding, request_raw, outcome, terminal, captured)
        for name in [path for path in OUTPUTS if path in expected]:
            captured.clock()
            item = expected[name]
            raw = check_payload(T, captured, item)
            result = upload(T, raw, token, item, deadline, attempts)
            T.need(T.stamp(Path(item["payload"]).lstat()) == captured.used[item["payload"]]["stamp"],
                   "Retained output changed during complete server readback")
            result["retained_payload"] = {"path": item["payload"], **T.pin(raw), "filesystem_mode": 0o600}
            result["repository_mode"] = item["mode"]
            exported.append(result)
            del raw
        captured.recheck()
        T.need(len(exported) == len(attempts) == len(expected)
               and len(expected) in (7, 8)
               and {item["path"] for item in exported} == set(expected)
               and all(item["full_remote_readback"] for item in attempts),
               "All required complete reusable server objects are required")
        T.need(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024 <= ADDRESS_SPACE_LIMIT,
               "Observed complete-output peak RSS exceeded the reviewed bound")
        captured.clock()
        status = "COMPLETE_REQUIRED_SERVER_OBJECTS_NOT_ADOPTED"
    except BaseException as error:
        status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
        failure = {"type": type(error).__name__, "message": str(error)}
    finally:
        if applied_limit:
            try:
                resource.setrlimit(resource.RLIMIT_AS, old_limit)
            except BaseException as error:
                status = "FAILED_SUCCESSFUL_OUTPUT_EXPORT_CUSTODY_REMAINS_VALID"
                failure = {"type": type(error).__name__, "message": str(error),
                           "phase": "restore_address_space_limit", "prior_failure": failure}
    return {
        "schema": SCHEMA, "status": status, "capsule": capsule_pin,
        "request": T.pin(request_raw), "candidate": binding["candidate"],
        "native_request": T.triple(binding["native_request"]),
        "actual_worker_terminal": terminal_pin,
        "actual_input_evidence": captured.pins() if captured is not None else {},
        "actual_outer_returncode": outcome.get("returncode"),
        "actual_child_returncode": outcome.get("actual_child_returncode"),
        "files": exported, "attempts": attempts, "failure": failure,
        "required_output_paths": [path for path in OUTPUTS if path in expected],
        "candidate_adoption_allowed": status == "COMPLETE_REQUIRED_SERVER_OBJECTS_NOT_ADOPTED",
        "independent_root_adoption_still_required": True,
        "maximum_one_body_bytes": MAX_BODY, "maximum_response_bytes": MAX_RESPONSE,
        "maximum_total_output_bytes": MAX_TOTAL_OUTPUTS,
        "reserved_remaining_custody_seconds": 180,
        "one_inflight_http_read_seconds": HTTP_SECONDS,
        "address_space_limit_bytes": ADDRESS_SPACE_LIMIT,
        "actual_applied_address_space_limit_bytes": actual_limit,
        "observed_peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "elapsed_seconds": time.monotonic() - started,
        "source_invariance_scope": "Exact captured before/after source censuses, mathematical inputs and Git controls",
        "candidate_checkout_read_by_helper": False,
        "binary_baseline_tar_rebuilt": False,
        "new_reference_created_by_helper": False, "candidate_writes": 0,
        "native_or_publication_acceptance_inferred": False}
