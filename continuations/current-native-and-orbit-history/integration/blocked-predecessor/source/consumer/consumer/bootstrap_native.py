#!/usr/bin/env python3
"""Materialize admitted Git objects and invoke one isolated evidence packager.

Root binds the complete original full evidence before any execution. This
controller does not acquire provider artifacts, rerun Lean, or publish a candidate.
"""
from pathlib import Path
import argparse, ast, datetime, hashlib, json, os, re, stat, sys, time, types

TRANSPORT_SHA256 = 'c6f06567830dc0d9c8d9480bdc0116abb39387996ccce20b0cf7477b9ab7c4b5'
HELPER = {"bytes": 214416, "sha256": "d71d8f375f15a3a9474f6f2c169f5dd2925fdabe87804eefdd26a53bcdb0f811", "git_blob": "bf484d798dc5ac67dac27e5292a0b9a94ca8d46f"}
BASE_COMMIT = "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"  # Final repaired source requires a separately reviewed literal binding.
BASE_TREE = "cf93856c95ce7cdbc468fee77003b0610adbdadd"
FULL_MODULES = 7492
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
FULL_ORIGINAL_ROLES = set(['job-started.json', 'compiler-policy-tests-phase.json', 'compiler-policy-tests-phase.log', 'compiler-policy-tests.json', 'cache-preflight.json', 'cache-preflight.log', 'cache-source-check.json', 'literal-audits-before.json', 'runtime-setup.json', 'runtime-setup.log', 'runtime/runtime-preparation.json', 'source-before-phase.json', 'source-before-phase.log', 'source-before.json', 'canonical-verification.json', 'canonical-verification.log', 'native-build-capture.json', 'native-build.stdout', 'native-build.stderr', 'fresh-incoming-full-type-audit.json', 'fresh-incoming-full-type-audit.log', 'fresh-twelve-full-type-audit.json', 'fresh-twelve-full-type-audit.log', 'fresh-fourteen-full-type-audit.json', 'fresh-fourteen-full-type-audit.log', 'one-low-full-type-audit.json', 'one-low-full-type-audit.log', 'full22-full-type-audit.json', 'full22-full-type-audit.log', 'final-report-binding.json', 'final-report-binding.log', 'final-full-gate.json', 'cache-save-phase.json', 'cache-save-phase.log', 'cache-save-guard.json', 'job-outcomes.json', 'literal-audit-originals/prior-source-after.json', 'literal-audit-originals/one-low-contract.json', 'literal-audit-originals/incoming-phase.json', 'literal-audit-originals/incoming.log', 'literal-audit-originals/twelve-phase.json', 'literal-audit-originals/twelve.log', 'literal-audit-originals/fourteen-phase.json', 'literal-audit-originals/fourteen.log', 'literal-audit-originals/independent-acceptance.json', 'literal-audit-originals/root-acceptance.json', 'provider-run', 'provider-job', 'original-zip', 'member-manifest', 'cache-metadata-request.json', 'cache-metadata-response.body', 'cache-metadata-preflight.json', 'cache-metadata-phase.json', 'cache-metadata-phase.log', 'progress-restored-cache-marker.json', 'progress-restored-census.json', 'progress-restored-p196-runtime-binding.json', 'donor/member-inventory.json', 'donor/cache-save-guard.json', 'donor/cache-source-check.json', 'donor/source-before.json', 'donor/runtime-preparation.json', 'donor/final-verification.json', 'donor/canonical-verification.json', 'donor/cache-save-phase.json', 'donor/job-outcomes.json', 'donor/final-binding.json'])
FULL_OPTIONAL_ORIGINAL_ROLE = "progress-restored-kernel-replay-ok.json"
FULL_PROGRESS_DONOR = {"attempt": 1, "cache_availability": None, "cache_key": "p196-final-j1-progress-5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb-52441574576-1", "candidate": {"commit": "00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1", "tree": "cf93856c95ce7cdbc468fee77003b0610adbdadd"}, "completed_build_count": None, "controller_commit": "bae9e5842ea58076f1ebaaca102e8846daa67429", "files": {"cache-save-guard.json": {"identity": {"bytes": 259, "git_blob": "8e407dd2ce4514fe9df0475b37e1bccf9754dba3", "sha256": "c3adbb07bb6d0c43aebdd096753535b8c7618d7804933d7dc458674141d1bbab"}, "original_member": "cache-save-guard.json"}, "cache-save-phase.json": {"identity": {"bytes": 2192, "git_blob": "f40fb712dee3ff8b85e350759257b7eb03cdff24", "sha256": "f6e9c852bd886a7e5a369346da962e2cc872d7dbe00c69dc4c2d5cc1f9174af3"}, "original_member": "cache-save-phase.json"}, "cache-source-check.json": {"identity": {"bytes": 12475, "git_blob": "69786d83986633044608948446825597988804b1", "sha256": "ace52551ebfab20b48d58641ec4f52b511e4b33e72bd888038178e693f4ebba5"}, "original_member": "cache-source-check.json"}, "canonical-verification.json": {"identity": {"bytes": 1890, "git_blob": "260552e388f2aa9b15d252b9ab7fa0c8465b68a5", "sha256": "cbc1adaf9870e820e2bcca19bbdab4970b73e27398debe6299bf7bd86599d12a"}, "original_member": "canonical-verification.json"}, "final-binding.json": {"identity": {"bytes": 13501130, "git_blob": "741fefc214d940e85ecf3bd9eea53390009b47c9", "sha256": "5fb7b206a2033d6fc0c65d3278c8d94cb9bb55129435682dd02811dc13424fdb"}, "original_member": None}, "final-verification.json": {"identity": {"bytes": 1017676, "git_blob": "6d08ca673c7c26e1820f9def638bcd099b9fbf8d", "sha256": "14c7851a6e7eeaeea4dcafb481e4bd98e27caf696555d1d186716c4231aca41a"}, "original_member": "final-verification.json"}, "job-outcomes.json": {"identity": {"bytes": 2636, "git_blob": "dd20cdefdb5af345adfd996a1bdd71ebd405f25a", "sha256": "3786bb65034ba48383e3f7fcfccce270784336257fa36887a1626da2a8fdae01"}, "original_member": "job-outcomes.json"}, "member-inventory.json": {"identity": {"bytes": 61896, "git_blob": "bd0602925dc33a2e3d0b3a486ae897f050c7bfb4", "sha256": "7ac1fd39805b59f9737ad09a5a7dcf07d4979d312aca707af1527a712e7b58d4"}, "original_member": None}, "runtime-preparation.json": {"identity": {"bytes": 15573, "git_blob": "27176980b51c4d9e375fb1953fe2222608ace849", "sha256": "60873423b942eaa81d61ccdb732259a3cdc7c60533b92022ded29a7a6deaa99e"}, "original_member": "runtime/runtime-preparation.json"}, "source-before.json": {"identity": {"bytes": 3215, "git_blob": "a6a4140c841c28509adc009ae8102fb934228d8f", "sha256": "ff2de66b710703f6bcb1c11e4b1c8600ed29f89e8d73a4f256c45a69f77565f7"}, "original_member": "source-before.json"}}, "job_id": "162225651832", "marker": {"bytes": 8014721, "sha256": "a7122190e8276317615533401f060b6f71fd2c13735fd93148144a1527512f6b"}, "native_acceptance": False, "original_data_commit": "c25609d39aa4bbeb5cdfdb26e99921c751760eb0", "ref": "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1", "run_id": "52441574576", "runtime_key": {"checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_native": {"bytes": 154840392, "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}, "compiler_policy": {"checker_argv_prefix": [], "competing_thread_options": "rejected-before-native", "compiler_argv_prefix": ["-j1"], "policy_id": "lean419-compiler-explicit-j1-v1", "runtime_preparer_sha256": "9f222bf375eba60a203dafec1dcf8ae27b117c89d60783e952eaa5303b9c2087", "schema_version": 1, "wrapper_template_sha256": "318e6a103bbbd71907e7fd4078fc8c719248b119312f6a020b82d7e4570a4554"}, "lean_commit": "6caaee842e9495688c1567e78c0e68dbb96942aa", "lean_native": {"bytes": 8880, "sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}, "lean_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)", "toolchain": "leanprover/lean4:v4.19.0"}, "schema": "p196.same-policy-full-progress.donor.v1", "source_counts": {"active_modules": 7492, "mathematical_inputs": 8181, "native_inputs": 8185, "registered_endpoints": 13362, "registered_projects": 685, "registry_fragments": 685, "tracked_files": 36503}}
THREE_PRODUCER_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_OUTPUT_CONTRACT = json.loads(r'''{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"}''')
THREE_TARGET_MANIFEST = json.loads(r'''{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"}''')
THREE_SELECTION = json.loads(r'''{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"}''')
THREE_CANDIDATE = json.loads(r'''{"commit":"8df2161cb63749e8891d6b88507b427410fda83d","tree":"e36401a77da24d1c9c29af4f13d60964a42970d7"}''')
THREE_ARTIFACT_ROLES = json.loads(r'''["job-started.json","delta-admission.json","cache-source-check.json","delta-source-before.json","delta-source-after.json","delta-verification.json","runtime/runtime-preparation.json","step-outcomes.json","control-admission.json","control-admission.log","synthetic-delta-policy-tests.json","synthetic-delta-policy-tests.log","source-cache-preflight.json","source-cache-preflight.log","elan-install.json","elan-install.log","runtime-setup.json","runtime-setup.log","source-before.json","source-before.log","canonical-verification.json","canonical-verification.log","nine-corridor-full-type-audit.json","nine-corridor-full-type-audit.log","eight-departure-full-type-audit.json","eight-departure-full-type-audit.log","odd-departure-full-type-audit.json","odd-departure-full-type-audit.log","source-after.json","source-after.log"]''')
THREE_CONTROLLER_ROLES = json.loads(r'''["binding.json","plan.json","selection.json","source-correspondence.json","source-review.json","input-review.json","authority.json","lease-proof.json","component-review-00.json","candidate-review.json","candidate-adoption.json"]''')
MAX_MATERIALIZATION_ROLES = 161
MAX_PART = 4 * 1024 * 1024
MAX_INPUTS = 512 * 1024 * 1024
START = time.monotonic()
DESTINATION = None
T = None


RETAINED_R3 = json.loads(r'''{"mode":"RETAINED_EXACT_R3_LITERAL_AUDITS_WITH_ZERO_NEW_REPLAY_CREDIT","historical":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"source_commit":"8df2161cb63749e8891d6b88507b427410fda83d","source_tree":"e36401a77da24d1c9c29af4f13d60964a42970d7","ci":{"run_id":52027032630,"attempt":1,"job_id":160864306378,"mode":"changed","conclusion":"success","job_conclusion":"success","controller_commit":"0a877361138184acb2a49a4f3993708765e411e8","controller_tree":"e6c9b409cdd4f37d7583459d56657ac32d33585a"}},"files":{"lean/P196/Foundations/LychrelDigitSums.lean":{"mode":"100644","bytes":218869,"sha256":"3f4bc3865bb6137b7ad155fbd8f4ef45351ec594467428643b90a09eec901889","git_blob":"39ff10d576be64ebc72cb5269323f0378b1ada53"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackBoundary.lean":{"mode":"100644","bytes":11946,"sha256":"296eb0bc699a74268615efed62b6e11f384d8645a07e0125d96b5cf4b0ec17fb","git_blob":"139d6701dc53c4101444fd641a96917c2d38aa4b"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackEightDeparture.lean":{"mode":"100644","bytes":25079,"sha256":"3913ae3f49ad2d5d31e038fd174a795fe5526dcec30f0d50434cc1bdbadd33ae","git_blob":"f30d036cd3659f69c5639fa7e060b22f9cf5d6cb"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackNineCorridor.lean":{"mode":"100644","bytes":13658,"sha256":"8daf1cdbbec2bc20a2b6c698a4a7f939d6bf2f5420ffdf7308850575a7f2f897","git_blob":"6ccf2f10ae4d9366cb8b452e9933fe0be50da13c"},"lean/P196/DigitCarry/CarryProfiles/OneLowTwoBackOddDeparture.lean":{"mode":"100644","bytes":25198,"sha256":"f519063905678992870dcd52be6f3f8e9856de48bc8baa44eeda4512d53734b3","git_blob":"53ce6e9cca657c9c763eee2c1bb001c957bcbbc7"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackEightDeparture.json":{"mode":"100644","bytes":2108,"sha256":"475a0ea6ffe671b735c6df3d4cc461cfda6b06b0b1ef85aa60075ef1be5a1ff9","git_blob":"f5e4583ae438aa12ccece4104287bcd7f8db6b7c"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackNineCorridor.json":{"mode":"100644","bytes":1945,"sha256":"83a43a62cb1b9a5bf489a1d7de8c7ca59252eea79bba43d0aa39d90b5149ef91","git_blob":"ecf4052ae247e6796577c2307f5ea358897cc189"},"lean/registry.d/digit-carry/carry-profiles/OneLowTwoBackOddDeparture.json":{"mode":"100644","bytes":2071,"sha256":"abad1313680fe6fdaa00d202d38b5c58fd0fe5aed83d2af0dd86b32e76eb1497","git_blob":"54fb0c3ba34972c04837d90312e28a7b7fce7682"},"reproduction/digit-carry/carry-profiles/one-low-two-back-nine-corridor/ImportedAudit.lean":{"mode":"100644","bytes":6621,"sha256":"847cbf7bcd5b6a7712831b420049971f88b3827a8229c06a48b2c78fa3deb72f","git_blob":"c291494ae21c03a7618f907138bc32a8da5fafd6"},"reproduction/digit-carry/carry-profiles/one-low-two-back-eight-departure/ImportedAudit.lean":{"mode":"100644","bytes":9715,"sha256":"5d9582a74d9a62330a2566d8568d7667a406f0d2c187d73d7324130906007188","git_blob":"26711ac97e3916eb9fcbb8923f7a0098a0afb8f2"},"reproduction/digit-carry/carry-profiles/one-low-two-back-odd-departure/ImportedAudit.lean":{"mode":"100644","bytes":7250,"sha256":"617c0bbf6b2b772074f532a44a0a43a5d289f1fdf564f1e16ed54a09bee7636f","git_blob":"a402986da61df46b060c02594c57b13cfcaf803f"},"lean/lake-manifest.json":{"mode":"100644","bytes":110,"sha256":"93f51e0e533f935c6b2cace71b8de50ba507f5b8608b8373b84c226067ad3331","git_blob":"19485dc48aa0645b1ff30ed261b6d5c4eafdd19e"},"lean/lakefile.toml":{"mode":"100644","bytes":105,"sha256":"e9ea9a8bac505b92328460ea6d2c7dd9faf7266aeeef5768f5afb087c0db1647","git_blob":"c042d94099d3a864983ba27e588b25363f244414"},"lean/lean-toolchain":{"mode":"100644","bytes":25,"sha256":"55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea","git_blob":"7aca1d8a939cc24c413eddd793671cdce7070b74"}},"dependency_imports":{"P196.Foundations.LychrelDigitSums":["Std"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary":["P196.Foundations.LychrelDigitSums"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackEightDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"],"P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture":["P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary"]},"records":{"root-acceptance.json":{"bytes":13006,"sha256":"8355efa2917fd395f1a1062cf8ef1cef0881e9bd3eb5a4e096cda517e44fca49","git_blob":"45631ca295a4ba3a6d74aad1bac34c1267989eea"},"admitted.json":{"bytes":14849,"sha256":"645e20184e0fb72019ccd4abef4f35c4ef60aa5773bcb37325fbe0d3da64d9fa","git_blob":"6f79b9611e05768ea8125eb0d9661d7465c68039"},"independent-acceptance.json":{"bytes":24126,"sha256":"042ed55bcd139836ed513f2c3fe17c2a403feef85d032bee04f87f008412f89e","git_blob":"aa5b0ed3ee0091f2952d7a0af4adc53292ca1536"},"source-binding.json":{"bytes":6156,"sha256":"e711640b72843ab3d3fa26425a05598012b509ceb4d9440b329cddc6bd673d2d","git_blob":"611c4d93b47ebdad9399c6dfa8d33cb4f17e50cb"},"selection.json":{"bytes":18463,"sha256":"fc2c5c2309a184dd0106600b2f00ff7bc03c0a16256ddf60173b579f97039015","git_blob":"95886b448170aa7f33695249331b4f181bdaff05"},"plan.json":{"bytes":23712,"sha256":"235427f9238c687b987644b7b8000f2e2b6b3b7346ff4746a9e5c0b64d27cba9","git_blob":"cf795bb84e0fbf795db3007ca9349be57836ac19"},"output-contract.json":{"bytes":13975,"sha256":"a943c949666a7ebf7fdd383315b771dc8c9b0be6c285dbd7cbd96a74a104dc9d","git_blob":"f7a4f39e58fdb29320f339a5a101d43db456ebda"},"target-manifest.json":{"bytes":9495,"sha256":"ab5386ae93862f06123cf58640915eb58e5b7b8e0d391d4afcb4687f95e4bcf8","git_blob":"daa74adbbdef01d0cb09a3095acbde9a2dc0c658"},"source-equivalence-review.json":{"bytes":10845,"sha256":"82f069d0ae0d79e2446732f241aba5e0eb8a0439bbb115cef8fd3fa11ec13d98","git_blob":"3d8308a432ff5ee83c570236eaaa79d0fe8cd773"},"source-equivalence-evidence.json":{"bytes":715431,"sha256":"08f5df8dc5133d461f171a350390b6c3c53068bcc25aa8b613a52a4c0628965a","git_blob":"9a08d3a48a2bcb70dcb4ae92056fecf92da72e4a"},"runtime.json":{"bytes":15103,"sha256":"e970265c11cd3304b5131705129aa6f14d30104b00e1508a2c94ab737e9464c2","git_blob":"b9b570ecdc52c488b64d1c6b80c6c41f55bd1305"},"nine-corridor-full-type-audit.json":{"bytes":1958,"sha256":"84ca12869da1b28c7d9082cf01ed9a85c9ec0982befe56bc01982611641a35a1","git_blob":"74156369e6b1025a1400247f287bdc48ade36337"},"nine-corridor-full-type-audit.log":{"bytes":392,"sha256":"e6661a3a63cf9efb17c6167af50bb26c85d9f1af4c9be209d6c68cb8f5fc7856","git_blob":"f5b520e899aa458405274c444b08c68893c15536"},"eight-departure-full-type-audit.json":{"bytes":1964,"sha256":"b484e116d0324febc6e4976b25105233ad08fd974fac5ed787b6e651b41e4225","git_blob":"3657346f2937483d9046c14fd99fefded8fcf19c"},"eight-departure-full-type-audit.log":{"bytes":438,"sha256":"2895ae23de278e7d04489ef113635515cca79aa0b2ef8e83844da12ff558d709","git_blob":"32efb9697090fa1a4574b7ea49cd513067ae55af"},"odd-departure-full-type-audit.json":{"bytes":1955,"sha256":"b8f021d9f41b1ba8a3a49f59847d10b13d4687866079d749df8a6ab04dd9e041","git_blob":"9fefd28d573b446b7656e25346109e52f26c7af2"},"odd-departure-full-type-audit.log":{"bytes":439,"sha256":"6d53b1c049489c592da1bb3d417daffb2c196932a0b5db7c37e0db769de44284","git_blob":"625f887fa6e53a3d986a9081547c15eb9c61c1d5"}},"context":{"GITHUB_EVENT_NAME":"push","GITHUB_JOB":"native_delta","GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"52027032630","GITHUB_SHA":"0a877361138184acb2a49a4f3993708765e411e8","GITHUB_WORKFLOW":"Verify three exact OneLow additions with the fixed j1 policy","P196_CANDIDATE_COMMIT":"8df2161cb63749e8891d6b88507b427410fda83d","P196_CANDIDATE_TREE":"e36401a77da24d1c9c29af4f13d60964a42970d7"},"source_root":"/home/runner/work/p196-algorithm/p196-algorithm/repository","argument_counts":[60,74,79],"new_native_executions":0,"inherited_replay_credit":0}''')


def require(value, message):
    if not value:
        raise ValueError(message)


def deadline():
    require(time.monotonic() - START < 480, "Materialization deadline reached")


def literal_write(path, raw, mode=0o600):
    require(path.parent.resolve() == path.parent, "Redirected output parent")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    os.fchmod(fd, mode)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    require(T.read(path, max(len(raw), 1)) == raw, "Literal output readback differs")
    return {"path": str(path), **T.pin(raw)}


def document(name, value):
    return literal_write(DESTINATION / name, T.encoded(value))


def source_module():
    global T
    source = Path(__file__).absolute().parent
    helper = source / "preserve_outputs.py"
    require(source.resolve() == source and not helper.is_symlink(), "Redirected source")
    before = helper.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
            and before.st_size <= 1024 * 1024, "Invalid custody helper")
    with os.fdopen(os.open(helper, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        raw = stream.read(1024 * 1024 + 1)
        after = os.fstat(stream.fileno())
    fields = lambda st: (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_gid,
                         st.st_nlink, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    require(fields(before) == fields(after) == fields(helper.lstat())
            and hashlib.sha256(raw).hexdigest() == TRANSPORT_SHA256,
            "Complete custody helper identity differs")
    ast.parse(raw, filename=str(helper))
    T = types.ModuleType("p196_native_hosted_custody")
    T.__file__ = str(helper)
    exec(compile(raw, str(helper), "exec"), T.__dict__)
    return T.real(source, directory=True)


def authority(binding):
    expires = datetime.datetime.fromisoformat(binding["expires_at"].replace("Z", "+00:00"))
    require(expires.tzinfo is not None and expires > datetime.datetime.now(datetime.timezone.utc),
            "Actual current Root authority is absent or expired")


def descriptor(value):
    require(isinstance(value, dict) and type(value.get("bytes")) is int
            and 0 <= value["bytes"] <= 256 * 1024 * 1024
            and isinstance(value.get("sha256"), str)
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value.get("git_blob"), str)
            and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
            "Complete immutable byte identity required")
    return T.triple(value)


def parts_for(entry, controller):
    descriptor(entry["identity"])
    parts = entry["parts"]
    require(isinstance(parts, list) and 1 <= len(parts) <= 128,
            "Bounded ordered immutable parts required")
    require(sum(descriptor(part)["bytes"] for part in parts) == entry["identity"]["bytes"],
            "Ordered part sizes differ from complete input")
    for part in parts:
        deadline()
        require(part["bytes"] <= MAX_PART, "One immutable part exceeds 4 MiB")
        raw = T.read(controller / "objects" / part["git_blob"], MAX_PART)
        require(T.pin(raw) == T.triple(part), "Actual controller object part differs")
        yield raw


def preview(entry, controller):
    require(entry["identity"]["bytes"] <= 1024 * 1024, "Native request exceeds 1 MiB")
    raw = b"".join(parts_for(entry, controller))
    require(T.pin(raw) == T.triple(entry["identity"]), "Complete native request differs")
    return raw


def materialize(entry, controller, path):
    expected = descriptor(entry["identity"])
    sha = hashlib.sha256()
    gh = hashlib.sha1(b"blob " + str(expected["bytes"]).encode() + b"\0")
    count = 0
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        for raw in parts_for(entry, controller):
            stream.write(raw); sha.update(raw); gh.update(raw); count += len(raw)
        stream.flush(); os.fsync(stream.fileno())
    observed = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": gh.hexdigest()}
    require(observed == expected, "Complete materialized input differs")
    before = path.lstat()
    sha, gh, count = hashlib.sha256(), hashlib.sha1(b"blob " + str(count).encode() + b"\0"), 0
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        require(T.stamp(os.fstat(stream.fileno())) == T.stamp(before), "Input readback opened changed")
        while True:
            deadline()
            block = stream.read(1024 * 1024)
            if not block:
                break
            sha.update(block); gh.update(block); count += len(block)
        require(T.stamp(os.fstat(stream.fileno())) == T.stamp(before), "Input readback changed")
    require(T.stamp(path.lstat()) == T.stamp(before)
            and {"bytes": count, "sha256": sha.hexdigest(), "git_blob": gh.hexdigest()} == expected,
            "Complete independent materialization readback differs")
    return {"role": entry["role"], "path": str(path), **expected,
            "filesystem_mode": 0o600, "ordered_parts": entry["parts"]}

def extension_roles(extension):
    require(isinstance(extension, dict)
            and extension.get("producer_manifest") == THREE_PRODUCER_MANIFEST
            and T.triple(extension["producer_contract"]) == THREE_OUTPUT_CONTRACT
            and T.triple(extension["target_manifest"]) == THREE_TARGET_MANIFEST
            and T.triple(extension["selection"]) == THREE_SELECTION
            and {"commit": extension["source_commit"], "tree": extension["source_tree"]}
                == THREE_CANDIDATE,
            "Exact separately reviewed extension source/target contract required")
    ci = extension["ci"]
    require(type(extension["run_id"]) is int and extension["run_id"] > 0
            and extension["attempt"] == 1 and ci["run_id"] == extension["run_id"]
            and ci["attempt"] == 1 and ci["mode"] == "changed"
            and ci["conclusion"] == ci["job_conclusion"] == "success"
            and type(ci["job_id"]) is int and ci["job_id"] > 0
            and all(isinstance(ci[key], str) and re.fullmatch(r"[0-9a-f]{40}", ci[key])
                    for key in ("controller_commit", "controller_tree")),
            "Completed successful original extension provider binding is absent")
    originals = extension["original_evidence"]
    required = set(THREE_ARTIFACT_ROLES) | {
        "provider-run", "provider-job", "original-zip", "member-manifest"}
    required |= {"controller/" + name for name in THREE_CONTROLLER_ROLES}
    require(isinstance(originals, dict) and required <= set(originals),
            "Complete fixed original extension roles are required")
    logs = set(originals) - required
    require(0 < len(logs) <= 64 and logs == {
        "runtime/runtime-command-" + format(i, "03d") + ".log"
        for i in range(1, len(logs) + 1)},
        "Only the complete bounded original runtime command-log sequence is allowed")
    require(sum(descriptor(value)["bytes"] for value in originals.values())
            <= 256 * 1024 * 1024, "Original extension custody exceeds its finite bound")
    return originals


def extension_acceptance(extension):
    return {
        "run_id": extension["run_id"], "source_commit": THREE_CANDIDATE["commit"],
        "source_tree": THREE_CANDIDATE["tree"], "base": BASE_COMMIT,
        "producer_manifest": THREE_PRODUCER_MANIFEST,
        "producer_contract": THREE_OUTPUT_CONTRACT, "target_manifest": THREE_TARGET_MANIFEST,
        "selection": THREE_SELECTION, "source_binding": T.triple(extension["source_binding"]),
        "report": T.triple(extension["report"]), "ci": extension["ci"],
        "original_evidence": {name: T.triple(value)
                              for name, value in extension["original_evidence"].items()},
        "independent_acceptance": T.triple(extension["independent_acceptance"]),
        "native_evidence_accepted": True, "fresh_official_replays": 3,
        "accepted_unchanged_replays": 0, "audited_projects": 3,
        "audited_endpoints": 9, "literal_full_type_audits": 3,
        "compiler_policy": COMPILER_POLICY, "full_baseline_acceptance_transferred": False}


def role_descriptors(native, binding):
    require(all(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value)
                for value in (BASE_COMMIT, BASE_TREE))
            and type(FULL_MODULES) is int and 0 < FULL_MODULES <= 8192,
            "Final repaired FULL source/count literals remain unbound")
    require(native.get("schema") == "p196.native-evidence-packaging.request.v1"
            and set(native) == {"schema", "binding", "source_review", "input_review"},
            "Exact native packaging request required")
    b = native["binding"]
    require(b["helper_source"] == HELPER
            and b["action"] == "PACKAGE_ADMITTED_FRESH_CANONICAL_FULL"
            and b["scope"] == "FRESH_ISOLATED_CANDIDATE_ONLY",
            "Reviewed helper and finite action differ")
    require(b["candidate_commit"] == binding["candidate"]["commit"]
            and b["candidate_tree"] == binding["candidate"]["tree"]
            and b["repository"] == binding["paths"]["repository"]
            and b["output"] == binding["paths"]["output"]
            and b["private_runtime_root"] == binding["paths"]["private_runtime_root"]
            and b["authority"]["executor"] == binding["owner"]
            and b["authority"]["fence"] == binding["fence"]
            and b["authority"]["expires_at"] == binding["expires_at"],
            "Hosted/native candidate, paths or current authority differ")
    full = b["full"]
    require(full["source_commit"] == BASE_COMMIT and full["source_tree"] == BASE_TREE
            and full["producer_manifest"] == FULL_PRODUCER_MANIFEST
            and full["producer_contract"] == FULL_PRODUCER_CONTRACT,
            "Exact original complete-source full contract required")
    ci = full["ci"]
    require(type(full["run_id"]) is int and full["run_id"] > 0 and full["attempt"] == 1
            and ci["run_id"] == full["run_id"] and ci["attempt"] == full["attempt"]
            and ci["mode"] == "full"
            and ci["conclusion"] == ci["job_conclusion"] == "success"
            and type(ci["job_id"]) is int and ci["job_id"] > 0
            and all(isinstance(ci[key], str) and re.fullmatch(r"[0-9a-f]{40}", ci[key])
                    for key in ("controller_commit", "controller_tree")),
            "Completed successful original full provider binding is absent")
    require(set(full["original_evidence"]) == FULL_ORIGINAL_ROLES |
            ({FULL_OPTIONAL_ORIGINAL_ROLE} if FULL_OPTIONAL_ORIGINAL_ROLE in full["original_evidence"] else set()),
            "Complete finite original full custody roles are required")
    extension = b.get("extension")
    require(extension is None, "Every current module belongs to the one fresh FULL; no historical extension credit")
    extra_originals = None
    result = {
        "native-request": binding["native_request"],
        "helper-source-review": native["source_review"],
        "helper-input-review": native["input_review"],
        "authority": b["authority"]["evidence"],
        "full-report": full["report"], "full-source-binding": full["source_binding"],
        "full-acceptance": full["independent_acceptance"],
    }
    aliases = {"native-request": "native-request.json",
               "helper-source-review": "helper-source-review.json",
               "helper-input-review": "helper-input-review.json", "authority": "authority.json",
               "full-report": "full-report.json", "full-source-binding": "full-source-binding.json",
               "full-acceptance": "full-acceptance.json"}
    for number, role in enumerate(sorted(full["original_evidence"])):
        name = "full-original-" + format(number, "02d")
        result[name] = full["original_evidence"][role]
        aliases[name] = name + ".bin"
    require(len(result) == 75 + int(FULL_OPTIONAL_ORIGINAL_ROLE in full["original_evidence"]),
            "Exact complete full materialization roles are required")
    retained = b.get("retained_literal_audits")
    require(isinstance(retained, dict) and set(retained) == {"mode", "records"}
            and retained["mode"] == RETAINED_R3["mode"]
            and isinstance(retained["records"], dict)
            and set(retained["records"]) == set(RETAINED_R3["records"]),
            "Exact separate retained R3 literal-audit inputs required")
    for name, pin in sorted(RETAINED_R3["records"].items()):
        require(T.triple(retained["records"][name]) == pin,
                "A retained R3 literal-audit identity differs")
        role = "retained-r3-" + name
        result[role] = retained["records"][name]
        aliases[role] = role
    require(len(result) == 92 + int(FULL_OPTIONAL_ORIGINAL_ROLE in full["original_evidence"]),
            "75 current FULL roles plus17 retained R3 roles and only the census-bound optional ledger are mandatory")
    if extension is not None:
        for field in ("selection", "source_binding", "producer_contract",
                      "target_manifest", "independent_acceptance", "report"):
            name = "extension-" + field
            result[name] = extension[field]
            aliases[name] = name + ".json"
        for number, role in enumerate(sorted(extra_originals)):
            name = "extension-original-" + format(number, "03d")
            result[name] = extra_originals[role]
            aliases[name] = name + ".bin"
    require(len(result) <= MAX_MATERIALIZATION_ROLES,
            "Finite exact complete original materialization bound exceeded")
    for role, value in result.items():
        descriptor(value)
        require(value["path"] == str(Path(binding["paths"]["input_root"]) / aliases[role]),
                "Only the exact admitted materialization aliases are allowed")
    return result


def admitted_inputs(native):
    b = native["binding"]
    source = T.parse(T.bound(native["source_review"]))
    require(source.get("status") == "PASS"
            and source.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_SOURCE"
            and source.get("reviewer_task") == "/root"
            and source.get("binding") == {"helper_source": HELPER, "consumers": b["consumers"]},
            "Actual independent helper SOURCE review differs")
    review = T.parse(T.bound(native["input_review"]))
    binding_sha = hashlib.sha256(json.dumps(b, sort_keys=True, separators=(",", ":"),
                                           allow_nan=False).encode()).hexdigest()
    full = b["full"]
    preflight = T.parse(T.bound(full["original_evidence"]["cache-source-check.json"]))
    runtime = T.parse(T.bound(full["original_evidence"]["runtime/runtime-preparation.json"]))
    original_binding = T.parse(T.bound(full["source_binding"]))
    require(original_binding.get("compiler_policy_execution", {}).get("mode") == "same-policy-build-progress"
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
            and original_binding.get("candidate_commit") == BASE_COMMIT
            and original_binding.get("candidate_tree") == BASE_TREE
            and original_binding["source"]["counts"]["active_modules"] == FULL_MODULES
            and preflight.get("policy_binding") == T.triple(full["source_binding"])
            and runtime["compiler_policy_transition"].get("binding") == T.triple(full["source_binding"])
            and runtime["replay_cache"].get("action") == "fresh-ledger-required"
            and runtime["replay_cache"].get("previous_binding_matches") is False
            and runtime["replay_cache"].get("previous_binding_parse_error") is None
            and runtime["replay_cache"].get("retained_previous_binding") is None
            and runtime["replay_cache"].get("canonical_ledger_entries_rewritten") is False
            and "ledger_before" not in runtime["replay_cache"]
            and "retained_ledger" not in runtime["replay_cache"],
            "Complete actual build-only progress with fresh replay source/runtime admission is required")
    accepted = {"run_id": full["run_id"], "source_commit": BASE_COMMIT,
                "source_tree": BASE_TREE, "report": T.triple(full["report"]),
                "source_binding": T.triple(full["source_binding"]), "ci": full["ci"],
                "original_evidence": {key: T.triple(value)
                                      for key, value in full["original_evidence"].items()},
                "independent_acceptance": T.triple(full["independent_acceptance"]),
                "native_evidence_accepted": True, "fresh_official_replays": FULL_MODULES,
                "accepted_unchanged_replays": 0, "compiler_policy": COMPILER_POLICY}
    require(review.get("status") == "PASS"
            and review.get("purpose") == "NATIVE_EVIDENCE_PACKAGING_INPUT"
            and review.get("reviewer_task") == "/root"
            and review.get("binding_sha256") == binding_sha
            and review.get("source_review") == T.triple(native["source_review"])
            and review.get("admitted_full") == accepted,
            "Actual independent complete-source full INPUT approval is absent or mismatched")
    retained = review.get("admitted_retained_literal_audits")
    require(isinstance(retained, dict) and retained.get("mode") == RETAINED_R3["mode"]
            and retained.get("records") == RETAINED_R3["records"]
            and retained.get("source_files") == RETAINED_R3["files"]
            and retained.get("dependency_imports") == RETAINED_R3["dependency_imports"]
            and retained.get("historical") == RETAINED_R3["historical"]
            and retained.get("final_candidate") == {"commit": BASE_COMMIT, "tree": BASE_TREE}
            and retained.get("final_full") == {
                "run_id": full["run_id"], "source_binding": T.triple(full["source_binding"]),
                "fresh_official_replays": FULL_MODULES, "accepted_unchanged_replays": 0}
            and retained.get("new_native_executions") == 0
            and retained.get("inherited_replay_credit") == 0
            and retained.get("final_fresh_full_required") is True
            and retained.get("historical_full_baseline_acceptance_transferred") is False,
            "Root INPUT must separately bind unchanged R3 literal evidence with zero replay credit")
    extension = b.get("extension")
    require(extension is None, "Historical extension cannot contribute to a fresh complete FULL")
    if extension is None:
        require(review.get("admitted_extensions") == [],
                "Unexpected later original evidence acceptance")
    else:
        originals = extension_roles(extension)
        runtime = T.parse(T.bound(originals["runtime/runtime-preparation.json"]))
        commands = runtime.get("commands")
        require(isinstance(commands, list) and 0 < len(commands) <= 64,
                "Original extension runtime command population differs")
        expected_logs = {"runtime/runtime-command-" + format(i, "03d") + ".log"
                         for i in range(1, len(commands) + 1)}
        actual_logs = {name for name in originals if name.startswith("runtime/runtime-command-")}
        require(actual_logs == expected_logs
                and all(command.get("log") == "runtime-command-" + format(i, "03d") + ".log"
                        and command.get("status") == "passed"
                        and type(command.get("returncode")) is int and command["returncode"] == 0
                        and command.get("log_bytes") == originals[
                            "runtime/runtime-command-" + format(i, "03d") + ".log"]["bytes"]
                        and command.get("log_sha256") == originals[
                            "runtime/runtime-command-" + format(i, "03d") + ".log"]["sha256"]
                        for i, command in enumerate(commands, 1)),
                "Complete runtime command/log source correspondence differs")
        require(review.get("admitted_extensions") == [extension_acceptance(extension)],
                "Genuine separate exact extension INPUT approval is absent or mismatched")


def github_outputs(binding):
    target = Path(os.environ["GITHUB_OUTPUT"])
    require(target.is_absolute() and T.real(target) == target, "Invalid output command file")
    before = target.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid(),
            "Unowned output command file")
    values = {"candidate": binding["candidate"]["commit"],
              "candidate_path": binding["candidate_checkout_path"],
              "runtime_path": binding["paths"]["private_runtime_root"],
              "operation_id": binding["operation_id"]}
    for value in values.values():
        require(isinstance(value, str) and "\n" not in value and "\r" not in value,
                "Unsafe workflow output")
    with os.fdopen(os.open(target, os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW), "wb") as stream:
        opened = os.fstat(stream.fileno())
        require((opened.st_dev, opened.st_ino) == (before.st_dev, before.st_ino),
                "Output command file was replaced")
        stream.write("".join(key + "=" + value + "\n" for key, value in values.items()).encode())
        stream.flush(); os.fsync(stream.fileno())

def prepare(seed, seed_raw, binding, source, controller):
    global DESTINATION
    authority(binding)
    for key in ("commit", "tree"):
        require(isinstance(binding["candidate"][key], str)
                and re.fullmatch(r"[0-9a-f]{40}", binding["candidate"][key]),
                "Actual candidate identity is unbound")
    require(type(binding["candidate"]["tracked_files"]) is int
            and 0 < binding["candidate"]["tracked_files"] <= 50000,
            "Actual complete candidate source count is unbound")
    entries = binding["materialization"]
    require(isinstance(entries, list) and len(FULL_ORIGINAL_ROLES) + 7 <= len(entries) <= MAX_MATERIALIZATION_ROLES
            and len({entry["role"] for entry in entries}) == len(entries),
            "Exact bounded complete original immutable input roles are required")
    indexed = {entry["role"]: entry for entry in entries}
    require("native-request" in indexed, "Native request input absent")
    native_raw = preview(indexed["native-request"], controller)
    require(T.pin(native_raw) == T.triple(binding["native_request"]), "Native request pin differs")
    native = T.parse(native_raw)
    expected = role_descriptors(native, binding)
    require(set(indexed) == set(expected), "Materialization roles differ")
    total = 0
    for role, entry in indexed.items():
        require(set(entry) == {"role", "destination", "identity", "parts"}
                and entry["destination"] == expected[role]["path"]
                and T.triple(entry["identity"]) == T.triple(expected[role]),
                "Root-admitted input descriptor differs")
        total += entry["identity"]["bytes"]
    require(total <= MAX_INPUTS, "Finite total input size exceeded")
    workspace = T.real(os.environ["GITHUB_WORKSPACE"], directory=True)
    free = os.statvfs(workspace)
    require(free.f_bavail * free.f_frsize >= total * 3 + 256 * 1024 * 1024,
            "Insufficient space for complete materialization and custody")
    private = Path(binding["paths"]["private_runtime_root"])
    parent = private.parent
    if not parent.exists():
        parent.mkdir(mode=0o700)
    T.real(parent, directory=True)
    require(stat.S_IMODE(parent.stat().st_mode) == 0o700
            and not private.exists() and not private.is_symlink(),
            "A fresh private operation directory is required")
    private.mkdir(mode=0o700)
    for name in ("control", "inputs", "bootstrap"):
        (private / name).mkdir(mode=0o700)
    DESTINATION = private / "bootstrap"
    literal_write(DESTINATION / "seed-original.json", seed_raw)
    github_outputs(binding)
    try:
        manifest_raw = T.read(source / "source-manifest.json")
        manifest = T.parse(manifest_raw)
        for name, expected_source in manifest["files"].items():
            deadline()
            target = private / "control" / T.relative(name)
            target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            body = T.read(source / name)
            require(T.pin(body) == T.triple(expected_source), "Source member changed before copy")
            literal_write(target, body, expected_source["filesystem_mode"])
            if name.endswith(".py"):
                ast.parse(body, filename=name)
        literal_write(private / "control/source-manifest.json", manifest_raw, 0o644)
        records = [materialize(entry, controller, Path(entry["destination"])) for entry in entries]
        admitted_inputs(native)
        authority(binding)
        document("preparation-receipt.json", {
            "schema": "p196.native-evidence-hosted.materialization.v1",
            "status": "MATERIALIZED_EXACT_INPUTS_AND_AST_ONLY",
            "seed": T.pin(seed_raw), "source_manifest": T.triple(binding["source_manifest"]),
            "native_request": T.triple(binding["native_request"]), "inputs": records,
            "candidate": binding["candidate"], "candidate_checkout_not_yet_performed": True,
            "python": str(Path(sys.executable).resolve()), "native_invocations": 0,
            "full_or_composed_acceptance_inferred": False})
        return 0
    except BaseException as error:
        document("preparation-failure.json", {
            "status": "MATERIALIZATION_FAILED_PRESERVE_ALL_PARTIAL_INPUTS",
            "error_type": type(error).__name__, "error": str(error),
            "native_invocations": 0, "no_automatic_retry_or_cleanup": True})
        raise


def main():
    os.umask(0o077)
    require(sys.flags.isolated and sys.dont_write_bytecode and not sys.flags.optimize,
            "Use unoptimized isolated Python with -B")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "run", "retain"))
    parser.add_argument("--request", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    source = source_module()
    controller = T.real(source.parent.parent, directory=True)
    require(T.real(args.request) == source / "seed.json", "Only the reviewed controller seed is allowed")
    seed_raw = T.read(args.request)
    require(hashlib.sha256(seed_raw).hexdigest() == args.request_sha256, "Hosted seed changed")
    seed = T.parse(seed_raw)
    binding = T.validate_sources(seed, source, "bootstrap_native.py")
    require(T.read(source / "workflow.yml.in") ==
            T.read(controller / ".github/workflows/native-evidence-package301.yml"),
            "Activated workflow differs from the reviewed complete workflow")
    if args.mode == "prepare":
        return prepare(seed, seed_raw, binding, source, controller)
    private = T.real(binding["paths"]["private_runtime_root"], directory=True)
    require(stat.S_IMODE(private.stat().st_mode) == 0o700, "Private operation mode differs")
    require(T.read(private / "bootstrap/seed-original.json") == seed_raw, "Actual prepared seed differs")
    if args.mode == "run":
        authority(binding)
        preparation = T.parse(T.read(private / "bootstrap/preparation-receipt.json"))
        require(preparation["status"] == "MATERIALIZED_EXACT_INPUTS_AND_AST_ONLY"
                and preparation["seed"] == T.pin(seed_raw), "Genuine preparation receipt required")
        private_source = T.real(binding["paths"]["source_root"], directory=True)
        T.validate_sources(seed, private_source, "run_native_evidence.py")
        native_raw = T.bound(binding["native_request"])
        native = T.parse(native_raw)
        expected = role_descriptors(native, binding)
        for value in expected.values():
            path = Path(value["path"])
            require(path.is_file() and not path.is_symlink(), "Materialized input absent")
        admitted_inputs(native)
        literal_write(private / "bootstrap/invocation-claim.json", T.encoded({
            "schema": "p196.native-evidence-hosted.single-invocation.v1",
            "seed": T.pin(seed_raw), "native_request": T.triple(binding["native_request"]),
            "automatic_retry": False, "authority_owner": binding["owner"],
            "authority_fence": binding["fence"]}))
        program = private_source / "run_native_evidence.py"
    else:
        program = source / "preserve_outputs.py"
    argv = [sys.executable, "-I", "-B", str(program), "--request",
            str(T.real(args.request)), "--request-sha256", args.request_sha256]
    os.execve(sys.executable, argv, os.environ.copy())


if __name__ == "__main__":
    raise SystemExit(main())
