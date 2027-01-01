#!/usr/bin/env python3
"""Six original K7/C11 sources with357 original copied providers and exact selected joins4<-2,3 and6<-5; all original source bindings remain held.

SOURCE_ONLY_REVIEW_REQUIRED. No repository mutation is performed by this runner.
The prior recurrent-collar HTTP403 cause remains unresolved; its zero-entry sources remain excluded.
No accepted provider is compiled or replayed. Root alone may stage and activate this file.
"""
import base64
import gzip
import datetime
import email.utils
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request
import urllib.parse
import zipfile
import zlib

REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
MANIFEST_PATH = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else Path(__file__).with_name("MANIFEST.json")
M = json.loads(MANIFEST_PATH.read_text())
PREFIX = "research/checkpoints/ffba-left-tail-verified52/root361-original-k7-c11-six-source-repair01-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("ffba-original-k7-c11-six-source-repair01-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8211901373
CLAIM_MARKER = "FFBA_ORIGINAL_K7_C11_SIX_SOURCE_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED"
TARGET_SOURCES = ("23064ec47dc0b7856591de9118648ede71e6604d", "2df149beee07240a6560330d54431436c955aaa8", "6b63990e0abdc233d68b42fd7b3348d1fe71de89", "011f87edc28c86fa01c80d1f1a1b48fbb9fd3564", "1975a13d6ccee5c0686e56fae7a3398c68f4d17a", "c670d860b3a9677d0056b1c82365942252295dc7")
ACTIVATION_PATH = PREFIX + "/ACTIVATE.json"
RUNTIME_ROOT = None
CHECKER_PATH = None
CHECKER_BINARY_ID = None
STANDARD_FILES = []
CREATED_PROCESSES = {}
PINNED_RUNTIME = {
    "version": "4.19.0",
    "asset_url": "https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst",
    "lean_binary_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
}
PINNED_CHECKER = {
    "repository": "https://github.com/leanprover/lean4checker",
    "commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "tag": "v4.19.0",
}
PINNED_LIMITS = {"per_process_seconds": 1200, "address_space_bytes": 8589934592, "threads": 1}
UPLOADER_COMMIT = "ea165f8d65b6e75b540449e92b4886f43607fa02"
PROVIDER_PINS = {}
INITIAL_PROVIDER_MODULES = set()
TARGETS = []
CATALOG = None
PROVIDERS = None
OUTCOMES = {}
SOURCE_BYTES = {}
RECEIPT_CACHE = {}
NATIVE_INLINE_CACHE = {}
ARTIFACT_HISTORY = []
UPLOADER = None
CURRENT_RECORD = None
CURRENT_INDEX = None
NETWORK_BLOCKED = None
API_REQUESTS = 0
ACTIVE_PROCESS = None
STOP_SIGNAL = None
COHORT_STARTED = time.monotonic()
JOB_DEADLINE = 0
ENTRY_CUTOFF = 0
HTTP_METADATA_DEADLINE = None
SUMMARY = {
    "schema": "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1",
    "run_id": RUN, "head": HEAD, "branch": BRANCH,
    "status": "PREPARING", "targets": [], "original_202_reentry": False, "accepted_provider_compiles": 0,
    "accepted_provider_replays": 0, "source_entry_claims_for_blocked_targets": 0,
    "original_layer15": "COLLECTED_ONCE_EXIT0_PASS_SUMMARY_OBJECT_RECEIPT_REVALIDATION_SEPARATE_NOT_REENTERED",
    "original_native61": "NOT_REENTERED",
    "local_refutation_does_not_establish_P196": True, "p196_impossibility_claims": 0,
}

PADDED_MODULE = "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates"
ACCEPTED_CLOSURE_ROOTS = (
    "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates",
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources",
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources",
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete",
)
EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "f03e694cdc1ef8bdead7fbc269234811121f155e", "56d3f757699fd75621676ded94d27dae638fa2af", "335ecf41e3e878bb880b1a086cb21c1fe981e6ba", "702520560a01d11cc12ab06e3b4aa39407252937", "ca050a0c487f8aba9e769ff8916a061c4e26cdac", "828928c7d38133fd718efc4b58142b345d7ecb97", "5104711d5657daec4a197a273858ee833998e3c9", "85a8c96b1240bbf4ddc648621fb330ef07575c2f", "ec7b534094dc33b218f272272f234f505a3528c4", "2cee1fe787c640cd344a5c6a60298acdd9bef0f2", "21f3ee2b15a5970ec31f16de9f2bd4fa84d29070")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0
TARGET_SPECS = [
    {
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFourThreePreimage",
        "source": {
            "bytes": 10608,
            "sha256": "46fd35cd6cb2be3a14dec251e9fa35198716df4a31a751875e2cc842fe61c3c8",
            "git_blob": "23064ec47dc0b7856591de9118648ede71e6604d"
        },
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates"
        ],
        "audits": [
            "UniformCapLeftTailDynamics.PhaseFortySixFourThreePreimage.phase46_four_three_state_ten_preimage"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": "85a8c96b1240bbf4ddc648621fb330ef07575c2f"
    },
    {
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7PositiveFollowing",
        "source": {
            "bytes": 2738,
            "sha256": "ecdeb7f56666cc1e925400502aac2871572bfc807a305d7f6f2d3ad5ccc6ca5a",
            "git_blob": "2df149beee07240a6560330d54431436c955aaa8"
        },
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion"
        ],
        "audits": [
            "UniformCapLeftTailDynamics.PhaseFiftyOneSevenLargeOriginalK7PositiveFollowing.phase51_seven_large_original_k7_positive_following_impossible"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": None
    },
    {
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeZeroFollowingHistory",
        "source": {
            "bytes": 5930,
            "sha256": "6d68ed155aa8f991105b4855814a132c0d520e0e2e3d3fab14152d8a3cd57fa8",
            "git_blob": "6b63990e0abdc233d68b42fd7b3348d1fe71de89"
        },
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveZeroFollowingFourThree"
        ],
        "audits": [
            "UniformCapLeftTailDynamics.PhaseFiftySevenLargeZeroFollowingHistory.phase51_seven_large_actual_phase49_fifteen",
            "UniformCapLeftTailDynamics.PhaseFiftySevenLargeZeroFollowingHistory.phase51_seven_large_zero_following_original_history"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": None
    },
    {
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7CompleteHistory",
        "source": {
            "bytes": 3609,
            "sha256": "f53007d8da4aeedb39c87b19cae74220dfa88a30c24fd1009cd71772a0e98217",
            "git_blob": "011f87edc28c86fa01c80d1f1a1b48fbb9fd3564"
        },
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7PositiveFollowing",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeZeroFollowingHistory"
        ],
        "audits": [
            "UniformCapLeftTailDynamics.PhaseFiftyOneSevenLargeOriginalK7CompleteHistory.phase51_seven_large_original_k7_following_zero",
            "UniformCapLeftTailDynamics.PhaseFiftyOneSevenLargeOriginalK7CompleteHistory.phase51_seven_large_original_k7_complete_history"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": None
    },
    {
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenEarlierResiduals",
        "source": {
            "bytes": 20926,
            "sha256": "5b49f5bac9af34d72b7f7fdf45641d80309194f020b8d18dce455bacacbef5e8",
            "git_blob": "1975a13d6ccee5c0686e56fae7a3398c68f4d17a"
        },
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction"
        ],
        "audits": [
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenElevenEarlierResiduals.phase53_head17_eleven_complete_earlier_residuals"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": None
    },
    {
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenFollowingSix",
        "source": {
            "bytes": 27538,
            "sha256": "6cc830ad3232129c77bb50ab2721a59469c8ab500f1d214c8a27292b81613641",
            "git_blob": "c670d860b3a9677d0056b1c82365942252295dc7"
        },
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenEarlierResiduals"
        ],
        "audits": [
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenElevenFollowingSix.phase53_eleven_complete_following_six",
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenElevenFollowingSix.phase53_head17_eleven_following_six"
        ],
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "predecessor": None
    }
]

C13_MIDDLE_ORIGINAL = {
    "compile_artifact": {
        "artifact_id": 18373932209,
        "artifact_name": "ffba-ready-supplier-and-raw-five-source-artifact-only-53072142368-target001-compile",
        "donor_id": "original-c13-middle-a19644906bf0",
        "head": "d08f6a487437b5fadcc85b12091f1b1d00e8f4b3",
        "inner_archive": {
            "bytes": 220677,
            "git_blob": "00766b6a392176d1f0958fafc8dd80a60f39cebd",
            "sha256": "43bdf125a809428abe11799b5f21f0bbbf24f4a58b1192246e2e737627f3a32f"
        },
        "inner_archive_member_suffix": "target001-compile.tar.gz",
        "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
        "outer_archive": {
            "bytes": 220839,
            "sha256": "66586951f1e261805bf01a05351904968483853dbdd5117f28d8e1a60f9556e7"
        },
        "run": "53072142368"
    },
    "compile_receipt_member": "compile_receipt.json",
    "compile_stderr_member": "compile.stderr.txt",
    "compile_stdout_member": "compile.stdout.txt",
    "donor_id": "original-c13-middle-a19644906bf0",
    "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "exact_ordered_audit_names": [
        "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenMiddlePortObstruction.phase53_head17_middle_extreme_rows_excluded"
    ],
    "exact_ordered_imported_audit_names": [
        "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenMiddlePortObstruction.phase53_head17_middle_extreme_rows_excluded"
    ],
    "imported_audit_source_identity": {
        "bytes": 226,
        "git_blob": "8544fc0a9c52ecb8b8b9f0614c50ea4981bd1a93",
        "sha256": "731636311b480ab7b3604d0d8fbf86d2ebe201eb6b171353ff2c4e0462f99726"
    },
    "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenMiddlePortObstruction.phase53_head17_middle_extreme_rows_excluded\n",
    "imported_type_check_names": [],
    "imports": [
        "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar"
    ],
    "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction",
    "no_recompile": True,
    "no_replay": True,
    "object": {
        "bytes": 624392,
        "git_blob": "16d163994f5f1f373209ba26b3b78f9a704b7b05",
        "sha256": "e158d6f3a375cf171e6c6b938343153e192e89674f5d42a52649e372427110fd"
    },
    "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction.olean",
    "official_checker_claim": True,
    "origin_kind": "FRESH_C13_MIDDLE_V2_ROOT_FILE_ORIGINAL_ENTRY",
    "original_binding_commit": "93a4d3b83b5f295e8302f20c5c3143e71e2349bd",
    "original_binding_identity": {
        "bytes": 6413,
        "git_blob": "2f16551873a181ac8ade18377a12c0b7a38517d4",
        "sha256": "5abeb83d26dcb3d2749877f8d3974a22da665d12e7555e810f706e664b398ad2"
    },
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/a19644906bf08a267956e5a8df2dbac809db615c.json",
    "original_checker_identity": {
        "bytes": 154840392,
        "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d",
        "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
    },
    "original_controller": {
        "bytes": 195836,
        "git_blob": "17d8a4eaaec4108fcb138d3943b5f5be3510a8ba",
        "sha256": "0b3eda278a0b31712ec20440dcb369df58745c6b2e21cf9bbcd3c2511a281c0c"
    },
    "original_head": "d08f6a487437b5fadcc85b12091f1b1d00e8f4b3",
    "original_job_id": 164341873995,
    "original_manifest": {
        "bytes": 88162,
        "git_blob": "51b76eec620589fec8d0d4bce2baa3e177ee168d",
        "sha256": "5c1abecc8c946cf1bb44b7516a68232cdb0c44b6d5195df59ff61d69898b8537"
    },
    "original_owner_response": {
        "bytes": 144461,
        "git_blob": "0c0eaaa7fdc1c0c80166a76ea8ab32aee24fa7fb",
        "sha256": "68649afd799a5cbcb471ac96d19eac30aca2ace291b392b054e341fc17453265"
    },
    "original_run_attempt": 1,
    "original_run_id": "53072142368",
    "original_source_index": 1,
    "original_terminal_metadata": {
        "bytes": 89392,
        "git_blob": "7a8492ef50f2b05dce08fc8e5e8c9b44ed76ee30",
        "sha256": "f45a5718a35f0dc6c119986a704246612c09b4d93bc3e7ebf7a902dc1b908f44"
    },
    "original_workflow_id": 476267405,
    "receipt": {
        "bytes": 40553,
        "git_blob": "f1184cd704e8818cbe59aa925b3e05f5930c7f07",
        "sha256": "1aed1b0d929029e26dc2dbb139a4c4b466148af3fdf2ec2565efba7b573aaa7a"
    },
    "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
    "recorded_audit_reports": [
        {
            "axioms": [
                "propext",
                "Quot.sound"
            ],
            "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenMiddlePortObstruction.phase53_head17_middle_extreme_rows_excluded"
        }
    ],
    "recorded_imported_audit_reports": [
        {
            "axioms": [
                "propext",
                "Quot.sound"
            ],
            "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenMiddlePortObstruction.phase53_head17_middle_extreme_rows_excluded"
        }
    ],
    "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
    "root_creation_custody": {
        "bytes": 337377,
        "git_blob": "895a7d8e4f5239bd30caaa689063d6f4465e08b2",
        "sha256": "775805ab5d5e466ce97a403addccc27fcc7ebe34eac52ab7d863b76077adfd82"
    },
    "root_file_copy_route": {
        "bytes": 19576,
        "git_blob": "4bdeb050e259689847690da27b4f68feeebd1495",
        "sha256": "bc8bcee52f63225e71f6c4593636d0d40270ec7861b5defa1d3515b6c73f20ab"
    },
    "root_native_adoption": {
        "bytes": 50522,
        "git_blob": "cff6b381127b1a85ee4a07ff5a231f012da2a2db",
        "sha256": "5c19955c46791174bf42901de0285e24292e4587a479a283c0155ea44117fed2"
    },
    "runtime_receipt": {
        "bytes": 1539,
        "git_blob": "30d6b7b9bc58437b2f37266aab9cf0ff0a9b66d7",
        "sha256": "b514d949a92ab3eb7dfcd946e35a1964d2767bfce24a01977e53933aeeab9f57"
    },
    "source": {
        "bytes": 16330,
        "git_blob": "a19644906bf08a267956e5a8df2dbac809db615c",
        "sha256": "5f2579d0c3294c6c4d4cb8902c0659e87a6b0a13f48d002b1d461dec870ca20a"
    },
    "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction.lean",
    "verification_scope": "PUBLIC_THEOREM_AUDITS"
}
C13_MIDDLE_ORIGINAL_PROVIDER_CATALOG = {
    "bytes": 400019,
    "git_blob": "a1170b118f3011fde6d15b260193f10e54b37ed1",
    "sha256": "442cb853a533dba12db85ea2edb6b0d662fbc9b9b958cd84558db597e6ef8e47"
}
C13_MIDDLE_ORIGINAL_SOURCE_CATALOG = {
    "bytes": 101855,
    "git_blob": "d1c320c8e9342b8d82e4cdfda2cd03ba36277e30",
    "sha256": "95c11f565d4faaa459f03b3bff62c205b4d16138b83b72f8105963e33e37310b"
}

RECENT350_ORIGINALS = {
    "f03e694cdc1ef8bdead7fbc269234811121f155e": {
        "compile_artifact": {
            "artifact_id": 18394631556,
            "artifact_name": "ffba-original-k7-following-five-source-artifact-only-53121720472-target001-compile",
            "donor_id": "original-five350-f03e694cdc1e",
            "head": "bee1d13a583609d54056575a8ba6d4192790e625",
            "inner_archive": {
                "bytes": 550396,
                "sha256": "00463995f0e084bf6f260b330efb133d42088d25fcdd6e883375f49bcee21727",
                "git_blob": "177dd34c4b4cb0c52b4ce66303d285183fad0812"
            },
            "inner_archive_member_suffix": "target001-compile.tar.gz",
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
            "outer_archive": {
                "bytes": 550558,
                "sha256": "04a1ad459146082b63f6b38ed49b6533ab28a828413292192fe9b854f3b0d882"
            },
            "run": "53121720472"
        },
        "compile_receipt_member": "compile_receipt.json",
        "compile_stderr_member": "compile.stderr.txt",
        "compile_stdout_member": "compile.stdout.txt",
        "donor_id": "original-five350-f03e694cdc1e",
        "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
        "exact_ordered_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_eight_state_six_impossible",
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_eight_impossible",
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_small_state_six_impossible",
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_small_impossible"
        ],
        "exact_ordered_imported_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_eight_state_six_impossible",
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_eight_impossible",
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_small_state_six_impossible",
            "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_small_impossible"
        ],
        "imported_audit_source_identity": {
            "bytes": 651,
            "sha256": "ac2faedcf85ec1f973c42757e2706a9c367e5d49463fcb0c630cb7ebeadd5022",
            "git_blob": "c2aa98cd62ab380dad402221c761f34b7e26d40d"
        },
        "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_eight_state_six_impossible\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_eight_impossible\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_small_state_six_impossible\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_small_impossible\n",
        "imported_type_check_names": [],
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete"
        ],
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion",
        "no_recompile": True,
        "no_replay": True,
        "object": {
            "bytes": 1626656,
            "sha256": "64c974b3fda8e7f7f5cba215075f3c197cd655f037c2dac5b79ef12c069d896d",
            "git_blob": "50f158704e57f6c98236935c271a2fb6cf61b878"
        },
        "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightOriginalK7FifteenEightExclusion.olean",
        "official_checker_claim": True,
        "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
        "original_binding_commit": "1db2ee4007a5403292706dbc4d0cf8955fa93440",
        "original_binding_identity": {
            "bytes": 9792,
            "sha256": "4d28a45fd4bd4cac90260cd2dff522ee23e9b465f112964669485274843ff584",
            "git_blob": "d526cd1005bd22149a3e97f35db3700b7fb073a1"
        },
        "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/f03e694cdc1ef8bdead7fbc269234811121f155e.json",
        "original_checker_identity": {
            "bytes": 154840392,
            "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
        },
        "original_controller": {
            "bytes": 405136,
            "git_blob": "9d74d0f3b884657d26962434fe1aa67af7de40e2",
            "sha256": "880982bfb31bc638b3ca915d63ee2404bf811cde9bbcc10f0b758c720d260f9e"
        },
        "original_head": "bee1d13a583609d54056575a8ba6d4192790e625",
        "original_job_id": 164498270783,
        "original_manifest": {
            "bytes": 91859,
            "sha256": "95ca36e107608b254c566f83d8db9448c400fc7230e1b03366b5678b77899a75",
            "git_blob": "65b4d0f0bd27cf0da81c773078b13a435455ee9e"
        },
        "original_owner_response": {
            "bytes": 18945,
            "sha256": "8e4901c565e21a690fbfa13261effeb455819effbcb2b6489440f3351903d172",
            "git_blob": "e1e889760041dedea477bb0fe0918f5bf67022b4"
        },
        "original_run_attempt": 1,
        "original_run_id": "53121720472",
        "original_source_index": 1,
        "original_terminal_metadata": {
            "bytes": 46968,
            "sha256": "d636580eaf2395f24af3cd1ada076d0da9708902ce9116da9f185959e05f4b3e",
            "git_blob": "e7c6ff3c604f31c19bace1550800ae9874a4b493"
        },
        "original_workflow_id": 476557739,
        "receipt": {
            "bytes": 48094,
            "sha256": "6327bcd98c0591850b6656320270c5f4cb28cbd1882c1fe1ddb664aada164bf3",
            "git_blob": "83f08f84184b45b4db45c70ad63e647469969240"
        },
        "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
        "recorded_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_eight_state_six_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_eight_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_small_state_six_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_small_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_imported_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_eight_state_six_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_eight_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_small_state_six_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_small_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
        "root_creation_custody": {
            "bytes": 430962,
            "sha256": "9a5fc569a18e8a1856dac32f9fda05e226d3d0144b00d724c3f035264244fa16",
            "git_blob": "210179777bbdce7b33564d70f2266d62cd07b8ac"
        },
        "root_native_adoption": {
            "bytes": 106951,
            "sha256": "7f5e027c2e561f9ace9944b509a64f5e6a8883aea17f5082c36cb36428a605be",
            "git_blob": "0b380cc328e4b3813d2ead1c139fd58dfc863bf6"
        },
        "runtime_receipt": {
            "bytes": 1403,
            "sha256": "969bf35a72051dc56a4c8d51e408241e0b77cfaaa59a42ad84044450a28106e9",
            "git_blob": "0d8dfe32a21e0c11e5359d441c99c42c7a2123d3"
        },
        "source": {
            "bytes": 15452,
            "git_blob": "f03e694cdc1ef8bdead7fbc269234811121f155e",
            "sha256": "8c8167b4ced51f66dc2634f23ad156f55572df6e29d49e8a928612dacfaa58f2"
        },
        "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightOriginalK7FifteenEightExclusion.lean",
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "root_file_copy_route": {
            "bytes": 32872,
            "sha256": "ad01a497d916b6ae642363a3497e708712fbed7ac0f96b70884d44b847561602",
            "git_blob": "4cd650999b4e0fd3ff74ed131eebda20aa3efbe8"
        }
    },
    "56d3f757699fd75621676ded94d27dae638fa2af": {
        "compile_artifact": {
            "artifact_id": 18395015678,
            "artifact_name": "ffba-original-k7-following-five-source-artifact-only-53121720472-target002-compile",
            "donor_id": "original-five350-56d3f757699f",
            "head": "bee1d13a583609d54056575a8ba6d4192790e625",
            "inner_archive": {
                "bytes": 343341,
                "sha256": "efa2298a923eafcee9146fed60de24b8571796540146cf07820664ae19d46d4a",
                "git_blob": "8311cb794ee8c52130945e439c87bdfd699fe669"
            },
            "inner_archive_member_suffix": "target002-compile.tar.gz",
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
            "outer_archive": {
                "bytes": 343503,
                "sha256": "9a675dfac0ea3bdd6f41b3f6af62aaad85b4e0329f4647fe93a72a888022797f"
            },
            "run": "53121720472"
        },
        "compile_receipt_member": "compile_receipt.json",
        "compile_stderr_member": "compile.stderr.txt",
        "compile_stdout_member": "compile.stdout.txt",
        "donor_id": "original-five350-56d3f757699f",
        "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
        "exact_ordered_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase50_original_state_seven_large_preimage",
            "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase51_seven_large_second_original_history_impossible"
        ],
        "exact_ordered_imported_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase50_original_state_seven_large_preimage",
            "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase51_seven_large_second_original_history_impossible"
        ],
        "imported_audit_source_identity": {
            "bytes": 351,
            "sha256": "50ca516dd57107382d49429c5852b2040d05445135cb2cbf4a990ef60ccca106",
            "git_blob": "7b9032de87f3971db5d56423b26a379cf757bcf8"
        },
        "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase50_original_state_seven_large_preimage\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase51_seven_large_second_original_history_impossible\n",
        "imported_type_check_names": [],
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion"
        ],
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion",
        "no_recompile": True,
        "no_replay": True,
        "object": {
            "bytes": 988864,
            "sha256": "fc33db16bc6ccbf401a30f0b6b071c033ca693e3b0e89a814210da19e11c737c",
            "git_blob": "370c9232d4ccb10087f78ae2a8d5a176df54da3a"
        },
        "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftySevenLargeOriginalK7Exclusion.olean",
        "official_checker_claim": True,
        "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
        "original_binding_commit": "d262e7c9f497cb4c7466b61a687c29228295fc0c",
        "original_binding_identity": {
            "bytes": 10659,
            "sha256": "44eb0dfd6d061d8e1f63ee1736c9285a9ce914ccb6c25211f77e850610b1bafc",
            "git_blob": "ae23d12589d4e1d9cd0b91e78bb5913a33508add"
        },
        "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/56d3f757699fd75621676ded94d27dae638fa2af.json",
        "original_checker_identity": {
            "bytes": 154840392,
            "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
        },
        "original_controller": {
            "bytes": 405136,
            "git_blob": "9d74d0f3b884657d26962434fe1aa67af7de40e2",
            "sha256": "880982bfb31bc638b3ca915d63ee2404bf811cde9bbcc10f0b758c720d260f9e"
        },
        "original_head": "bee1d13a583609d54056575a8ba6d4192790e625",
        "original_job_id": 164498270783,
        "original_manifest": {
            "bytes": 91859,
            "sha256": "95ca36e107608b254c566f83d8db9448c400fc7230e1b03366b5678b77899a75",
            "git_blob": "65b4d0f0bd27cf0da81c773078b13a435455ee9e"
        },
        "original_owner_response": {
            "bytes": 18945,
            "sha256": "8e4901c565e21a690fbfa13261effeb455819effbcb2b6489440f3351903d172",
            "git_blob": "e1e889760041dedea477bb0fe0918f5bf67022b4"
        },
        "original_run_attempt": 1,
        "original_run_id": "53121720472",
        "original_source_index": 2,
        "original_terminal_metadata": {
            "bytes": 46968,
            "sha256": "d636580eaf2395f24af3cd1ada076d0da9708902ce9116da9f185959e05f4b3e",
            "git_blob": "e7c6ff3c604f31c19bace1550800ae9874a4b493"
        },
        "original_workflow_id": 476557739,
        "receipt": {
            "bytes": 50362,
            "sha256": "b8a44a26748d41bff29758bb485df6598da001ed2f3503baccb48d8d3f86a15c",
            "git_blob": "352a945a1d2423379beed52c5d6f121331d3b364"
        },
        "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
        "recorded_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase50_original_state_seven_large_preimage",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase51_seven_large_second_original_history_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_imported_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase50_original_state_seven_large_preimage",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase51_seven_large_second_original_history_impossible",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
        "root_creation_custody": {
            "bytes": 430962,
            "sha256": "9a5fc569a18e8a1856dac32f9fda05e226d3d0144b00d724c3f035264244fa16",
            "git_blob": "210179777bbdce7b33564d70f2266d62cd07b8ac"
        },
        "root_native_adoption": {
            "bytes": 106951,
            "sha256": "7f5e027c2e561f9ace9944b509a64f5e6a8883aea17f5082c36cb36428a605be",
            "git_blob": "0b380cc328e4b3813d2ead1c139fd58dfc863bf6"
        },
        "runtime_receipt": {
            "bytes": 1403,
            "sha256": "ddc53ab965744c5c2cd68de7aab14ecb3db5be99536a91da0a0b0d3597e8846d",
            "git_blob": "517aee49c97d23450eb8d8674232c07733099398"
        },
        "source": {
            "bytes": 12386,
            "git_blob": "56d3f757699fd75621676ded94d27dae638fa2af",
            "sha256": "44e8bd980386e765ca0d165ca61fff8533ad4db4d490b8d4ab2a21e70c371c2a"
        },
        "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftySevenLargeOriginalK7Exclusion.lean",
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "root_file_copy_route": {
            "bytes": 39074,
            "sha256": "e5177a77fbc3fb76be5e32b37b8d15147e120fa6250b45e82b9fe8c9ce6b69b5",
            "git_blob": "b37a6f761eddbfff96aeb1747cecf9d5a2357c4e"
        }
    },
    "335ecf41e3e878bb880b1a086cb21c1fe981e6ba": {
        "compile_artifact": {
            "artifact_id": 18394174273,
            "artifact_name": "ffba-original-k7-following-five-source-artifact-only-53121720472-target003-compile",
            "donor_id": "original-five350-335ecf41e3e8",
            "head": "bee1d13a583609d54056575a8ba6d4192790e625",
            "inner_archive": {
                "bytes": 55448,
                "sha256": "8c7f916c2eee162262c9482a07defd8c2c56a61da12c85cba5388417ee1527bf",
                "git_blob": "ead4790a5b8f938dc206805363ab468f45bfa1ee"
            },
            "inner_archive_member_suffix": "target003-compile.tar.gz",
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
            "outer_archive": {
                "bytes": 55610,
                "sha256": "47a1c9f3b3b46db07c4ad33fd55b63174e54b6cdb2498a58bff7d876b41791d7"
            },
            "run": "53121720472"
        },
        "compile_receipt_member": "compile_receipt.json",
        "compile_stderr_member": "compile.stderr.txt",
        "compile_stdout_member": "compile.stdout.txt",
        "donor_id": "original-five350-335ecf41e3e8",
        "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
        "exact_ordered_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.phase49_twelve_from_complete_prefix",
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.returning_phase53_seventeen_phase49_twelve"
        ],
        "exact_ordered_imported_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.phase49_twelve_from_complete_prefix",
            "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.returning_phase53_seventeen_phase49_twelve"
        ],
        "imported_audit_source_identity": {
            "bytes": 325,
            "sha256": "a74241a813be0790f1d169ced7ef8938f2db78f8f0332f0a7a3b26402945535a",
            "git_blob": "22b3599a9d01662acc4070a83bde17b0d90eb040"
        },
        "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.phase49_twelve_from_complete_prefix\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.returning_phase53_seventeen_phase49_twelve\n",
        "imported_type_check_names": [],
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage"
        ],
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve",
        "no_recompile": True,
        "no_replay": True,
        "object": {
            "bytes": 133856,
            "sha256": "61f45b673d00cefc71dbe29537c9d13ab037fdf4c2a18a7031f82faeaf731e63",
            "git_blob": "327589a0ae7896a58bff5cafb55fbe6ee3368586"
        },
        "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyThreeSeventeenPhase49Twelve.olean",
        "official_checker_claim": True,
        "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
        "original_binding_commit": "15893e887c70360424592fa21d843098829e36b5",
        "original_binding_identity": {
            "bytes": 9486,
            "sha256": "ee47ee5da9ccdea747416bf2fad9f8fb69ff8bc9578448346af1af131a7732c3",
            "git_blob": "bd6696e8122386bdfa872e002de6c7608acc40c4"
        },
        "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/335ecf41e3e878bb880b1a086cb21c1fe981e6ba.json",
        "original_checker_identity": {
            "bytes": 154840392,
            "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
        },
        "original_controller": {
            "bytes": 405136,
            "git_blob": "9d74d0f3b884657d26962434fe1aa67af7de40e2",
            "sha256": "880982bfb31bc638b3ca915d63ee2404bf811cde9bbcc10f0b758c720d260f9e"
        },
        "original_head": "bee1d13a583609d54056575a8ba6d4192790e625",
        "original_job_id": 164498270783,
        "original_manifest": {
            "bytes": 91859,
            "sha256": "95ca36e107608b254c566f83d8db9448c400fc7230e1b03366b5678b77899a75",
            "git_blob": "65b4d0f0bd27cf0da81c773078b13a435455ee9e"
        },
        "original_owner_response": {
            "bytes": 18945,
            "sha256": "8e4901c565e21a690fbfa13261effeb455819effbcb2b6489440f3351903d172",
            "git_blob": "e1e889760041dedea477bb0fe0918f5bf67022b4"
        },
        "original_run_attempt": 1,
        "original_run_id": "53121720472",
        "original_source_index": 3,
        "original_terminal_metadata": {
            "bytes": 46968,
            "sha256": "d636580eaf2395f24af3cd1ada076d0da9708902ce9116da9f185959e05f4b3e",
            "git_blob": "e7c6ff3c604f31c19bace1550800ae9874a4b493"
        },
        "original_workflow_id": 476557739,
        "receipt": {
            "bytes": 34166,
            "sha256": "f8c944345c3d53d891bcf00f805da43b0114868475ca40f43615315cf884c9d7",
            "git_blob": "2cda71e2cb2cb83e29dcec9b088201681168c913"
        },
        "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
        "recorded_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.phase49_twelve_from_complete_prefix",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.returning_phase53_seventeen_phase49_twelve",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_imported_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.phase49_twelve_from_complete_prefix",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.returning_phase53_seventeen_phase49_twelve",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
        "root_creation_custody": {
            "bytes": 430962,
            "sha256": "9a5fc569a18e8a1856dac32f9fda05e226d3d0144b00d724c3f035264244fa16",
            "git_blob": "210179777bbdce7b33564d70f2266d62cd07b8ac"
        },
        "root_native_adoption": {
            "bytes": 106951,
            "sha256": "7f5e027c2e561f9ace9944b509a64f5e6a8883aea17f5082c36cb36428a605be",
            "git_blob": "0b380cc328e4b3813d2ead1c139fd58dfc863bf6"
        },
        "runtime_receipt": {
            "bytes": 1403,
            "sha256": "2b3e33a10c826db3e50e4dd878641fff9d1b9a4d919db2a9d4939da1fb8ec7d8",
            "git_blob": "2ff6493786f170605df3ec6ad0bc2fc33d45fe6e"
        },
        "source": {
            "bytes": 5108,
            "git_blob": "335ecf41e3e878bb880b1a086cb21c1fe981e6ba",
            "sha256": "045eb3d5b04c2a7b131491a3e65b4b487a6bc55f0e0478e4a8fd754b88fca4f8"
        },
        "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyThreeSeventeenPhase49Twelve.lean",
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "root_file_copy_route": {
            "bytes": 30401,
            "sha256": "1382ef0d4988a394a90977e973d72bf6db01010303c45e40cfad9fc4e6fde1d8",
            "git_blob": "10541f0aaacd9cc2bacafdf6783db85e380ab9ba"
        }
    },
    "2cee1fe787c640cd344a5c6a60298acdd9bef0f2": {
        "compile_artifact": {
            "artifact_id": 18396300494,
            "artifact_name": "ffba-original-history-bridge-four-source-artifact-only-53124953256-target003-compile",
            "donor_id": "original-four350-2cee1fe787c6",
            "head": "32cc04e1f5c53a1ba9274c720b875d64f045f839",
            "inner_archive": {
                "bytes": 248322,
                "sha256": "3a5fd59add0af51ced96bc709af3968ef2d23917fc447c25dcab76face8c71f1",
                "git_blob": "7fc82be4602f002c76b33ac88a26da2c323e1111"
            },
            "inner_archive_member_suffix": "target003-compile.tar.gz",
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
            "outer_archive": {
                "bytes": 248484,
                "sha256": "a2b0f24f4318e7fa1a06a43ffad10d375b0f169f63a7d859c19b0af6e70b2854"
            },
            "run": "53124953256"
        },
        "compile_receipt_member": "compile_receipt.json",
        "compile_stderr_member": "compile.stderr.txt",
        "compile_stdout_member": "compile.stdout.txt",
        "donor_id": "original-four350-2cee1fe787c6",
        "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
        "exact_ordered_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.phase48_three_twelve_positive_following_eight",
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.seven_eight_twelve_positive_following_phase47_eight",
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.returning_phase49_twelve_positive_following_phase47_eight"
        ],
        "exact_ordered_imported_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.phase48_three_twelve_positive_following_eight",
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.seven_eight_twelve_positive_following_phase47_eight",
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.returning_phase49_twelve_positive_following_phase47_eight"
        ],
        "imported_audit_source_identity": {
            "bytes": 506,
            "sha256": "0b645b4ff9265c76018c980437cc0dcf9dbe7a05f2a2e1ec25aa901b4b62ef8f",
            "git_blob": "68afed8a028da508b77d38bc87fbfeaa1cf70515"
        },
        "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.phase48_three_twelve_positive_following_eight\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.seven_eight_twelve_positive_following_phase47_eight\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.returning_phase49_twelve_positive_following_phase47_eight\n",
        "imported_type_check_names": [],
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources"
        ],
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight",
        "no_recompile": True,
        "no_replay": True,
        "object": {
            "bytes": 704192,
            "sha256": "0c0292b1549019d0315fb7d436c9129b53d4c5e0222c36ce96836b99248ec33c",
            "git_blob": "96f14adf53abccafd0994db56941cf133446b18e"
        },
        "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightTwelvePositiveFollowingEight.olean",
        "official_checker_claim": True,
        "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
        "original_binding_commit": "3f8f2c9081a153a1f661d8b9d6743d19dabcd900",
        "original_binding_identity": {
            "bytes": 9458,
            "sha256": "a254d1d1ded8d35bb6e3be6c29752cd8d579bc478f40f6a9a39e4fd83c4b3d36",
            "git_blob": "c5148d337e435db4dff9b612a8b58b369e3d42b9"
        },
        "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/2cee1fe787c640cd344a5c6a60298acdd9bef0f2.json",
        "original_checker_identity": {
            "bytes": 154840392,
            "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
        },
        "original_controller": {
            "bytes": 403642,
            "git_blob": "ebdccab6dc13ffe378ef457b4e457b12d408e513",
            "sha256": "310812b10aa3c61454d4309dee12a8f709038cf3811e82cf35572412e5403962"
        },
        "original_head": "32cc04e1f5c53a1ba9274c720b875d64f045f839",
        "original_job_id": 164508399312,
        "original_manifest": {
            "bytes": 94557,
            "sha256": "9c870544759b21c94d36818caa75429279d597f813f9730400f0b9ba07953f5b",
            "git_blob": "d9b41fc96daa6f8569f7f1403035483a355b489f"
        },
        "original_owner_response": {
            "bytes": 77039,
            "sha256": "94352efa82c59fa0dcbf439a8fb3bcb7c11095064862718f60e19badd82a993e",
            "git_blob": "7f86f1f1a544de0c37f3d1eb4420076354583bb4"
        },
        "original_run_attempt": 1,
        "original_run_id": "53124953256",
        "original_source_index": 3,
        "original_terminal_metadata": {
            "bytes": 94206,
            "sha256": "60d83d91043d43118f1737aad82bd6ada1f466cdf999643f16d4a527d9f18657",
            "git_blob": "bf6b0ed954f6622a02432b2455c5efea9cfe144d"
        },
        "original_workflow_id": 476579736,
        "receipt": {
            "bytes": 38512,
            "sha256": "52cad456db52b50d65b8e2ca4bbd599552327f26941626ca1aaf0c296fa6f641",
            "git_blob": "8b2e06de5ea437a22cda811e43569d8b786b7d19"
        },
        "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
        "recorded_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.phase48_three_twelve_positive_following_eight",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.seven_eight_twelve_positive_following_phase47_eight",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.returning_phase49_twelve_positive_following_phase47_eight",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_imported_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.phase48_three_twelve_positive_following_eight",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.seven_eight_twelve_positive_following_phase47_eight",
                "axioms": [
                    "propext",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.returning_phase49_twelve_positive_following_phase47_eight",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
        "root_creation_custody": {
            "bytes": 298894,
            "sha256": "5f216ea5ec1512848a2023bb2cb31f6f2059f4e1547bdddce7fc953c6022e021",
            "git_blob": "e2f4439e097623bfd9e8155b6efd87349f12a37f"
        },
        "root_native_adoption": {
            "bytes": 65868,
            "sha256": "8e83504c25100406b042694dad609d6b91a1e9f9c58fb93532e04638031a10c7",
            "git_blob": "116e4ee45c9546c1f39339c74e0cf1b717652c48"
        },
        "runtime_receipt": {
            "bytes": 1403,
            "sha256": "1b60e0ab5cf51d7e76b1c6ccc09dc48a8d08a21a63ba4ec7606ae9dba19a375e",
            "git_blob": "789c99c63000b92fb81536b6bc26ac45f54a8aeb"
        },
        "source": {
            "bytes": 8195,
            "git_blob": "2cee1fe787c640cd344a5c6a60298acdd9bef0f2",
            "sha256": "ed44992e00305da3b19b84611acfd4578b0b2ed901f6a05ed8f5199fa066f367"
        },
        "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightTwelvePositiveFollowingEight.lean",
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "root_file_copy_route": {
            "bytes": 30751,
            "sha256": "9ddffc646cb1a7691a7a1c0023495146901a949fc81ad70cbc5320a75f1bb7e5",
            "git_blob": "e62bf0e56ec707b6bbd2ef4327028d1855279e60"
        }
    },
    "21f3ee2b15a5970ec31f16de9f2bd4fa84d29070": {
        "compile_artifact": {
            "artifact_id": 18396451137,
            "artifact_name": "ffba-original-history-bridge-four-source-artifact-only-53124953256-target004-compile",
            "donor_id": "original-four350-21f3ee2b15a5",
            "head": "32cc04e1f5c53a1ba9274c720b875d64f045f839",
            "inner_archive": {
                "bytes": 516187,
                "sha256": "5b1e767ed504dcb53d9d20603317e85e3b55786feb21e8fb97155899d2418517",
                "git_blob": "914ac4b429437d7e0924b81f3598b4c7d571f24f"
            },
            "inner_archive_member_suffix": "target004-compile.tar.gz",
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
            "outer_archive": {
                "bytes": 516349,
                "sha256": "c0b19d312675098857a0be906585e7056b79de69e60d34486720b27c13a9fd5b"
            },
            "run": "53124953256"
        },
        "compile_receipt_member": "compile_receipt.json",
        "compile_stderr_member": "compile.stderr.txt",
        "compile_stdout_member": "compile.stdout.txt",
        "donor_id": "original-four350-21f3ee2b15a5",
        "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
        "exact_ordered_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.phase48_zero_following_twelve_fifteen_preimage",
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.returning_phase49_twelve_fifteen_zero_following_source_four_three"
        ],
        "exact_ordered_imported_audit_names": [
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.phase48_zero_following_twelve_fifteen_preimage",
            "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.returning_phase49_twelve_fifteen_zero_following_source_four_three"
        ],
        "imported_audit_source_identity": {
            "bytes": 377,
            "sha256": "fb5d7ed00471258da34100ae966488ec639ddd3f292c5625f0323f6d73bb5512",
            "git_blob": "769c2405b92a6cbdc8e68d09ab910aeb87992bc6"
        },
        "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveZeroFollowingFourThree\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.phase48_zero_following_twelve_fifteen_preimage\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.returning_phase49_twelve_fifteen_zero_following_source_four_three\n",
        "imported_type_check_names": [],
        "imports": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates",
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete"
        ],
        "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveZeroFollowingFourThree",
        "no_recompile": True,
        "no_replay": True,
        "object": {
            "bytes": 1503088,
            "sha256": "f07e09dfec66d4d22380be6da2e7a3485eb65fb5751d2ec0593b62bc4e0738df",
            "git_blob": "3af10add3ee7adbc81a45499fbbcdffd5fdc25cf"
        },
        "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightTwelveZeroFollowingFourThree.olean",
        "official_checker_claim": True,
        "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
        "original_binding_commit": "199125546e5deb32d62c03decd13d736d83c4098",
        "original_binding_identity": {
            "bytes": 10429,
            "sha256": "1d7c5965be1a18b43bac78049dfb8f9f60f644d88331c3446db5a08de6399cbe",
            "git_blob": "b1ab21add8d2eca8ac3bb2d91bf6f8d42bbc756b"
        },
        "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/21f3ee2b15a5970ec31f16de9f2bd4fa84d29070.json",
        "original_checker_identity": {
            "bytes": 154840392,
            "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
        },
        "original_controller": {
            "bytes": 403642,
            "git_blob": "ebdccab6dc13ffe378ef457b4e457b12d408e513",
            "sha256": "310812b10aa3c61454d4309dee12a8f709038cf3811e82cf35572412e5403962"
        },
        "original_head": "32cc04e1f5c53a1ba9274c720b875d64f045f839",
        "original_job_id": 164508399312,
        "original_manifest": {
            "bytes": 94557,
            "sha256": "9c870544759b21c94d36818caa75429279d597f813f9730400f0b9ba07953f5b",
            "git_blob": "d9b41fc96daa6f8569f7f1403035483a355b489f"
        },
        "original_owner_response": {
            "bytes": 77039,
            "sha256": "94352efa82c59fa0dcbf439a8fb3bcb7c11095064862718f60e19badd82a993e",
            "git_blob": "7f86f1f1a544de0c37f3d1eb4420076354583bb4"
        },
        "original_run_attempt": 1,
        "original_run_id": "53124953256",
        "original_source_index": 4,
        "original_terminal_metadata": {
            "bytes": 94206,
            "sha256": "60d83d91043d43118f1737aad82bd6ada1f466cdf999643f16d4a527d9f18657",
            "git_blob": "bf6b0ed954f6622a02432b2455c5efea9cfe144d"
        },
        "original_workflow_id": 476579736,
        "receipt": {
            "bytes": 44849,
            "sha256": "56d7803ce5213ada19211779ed4d833487ecb0d96945432d95f9c82678b02a54",
            "git_blob": "c22655ca9ee3a2e139f32c6baf81e14e1d8cb8f7"
        },
        "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
        "recorded_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.phase48_zero_following_twelve_fifteen_preimage",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.returning_phase49_twelve_fifteen_zero_following_source_four_three",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_imported_audit_reports": [
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.phase48_zero_following_twelve_fifteen_preimage",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            },
            {
                "name": "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.returning_phase49_twelve_fifteen_zero_following_source_four_three",
                "axioms": [
                    "propext",
                    "Classical.choice",
                    "Quot.sound"
                ]
            }
        ],
        "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
        "root_creation_custody": {
            "bytes": 298894,
            "sha256": "5f216ea5ec1512848a2023bb2cb31f6f2059f4e1547bdddce7fc953c6022e021",
            "git_blob": "e2f4439e097623bfd9e8155b6efd87349f12a37f"
        },
        "root_native_adoption": {
            "bytes": 65868,
            "sha256": "8e83504c25100406b042694dad609d6b91a1e9f9c58fb93532e04638031a10c7",
            "git_blob": "116e4ee45c9546c1f39339c74e0cf1b717652c48"
        },
        "runtime_receipt": {
            "bytes": 1403,
            "sha256": "52448738827e14d93db057743e3d19c36141051aa344a2aad44e6459ab52493d",
            "git_blob": "d15cee04a5a37b91a360bcbdc231f2b69a0d2aa3"
        },
        "source": {
            "bytes": 13365,
            "git_blob": "21f3ee2b15a5970ec31f16de9f2bd4fa84d29070",
            "sha256": "1a3b1e4a7144fa278bac439738d5c0b79dce3ae4c2151b029944401faf3beec1"
        },
        "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightTwelveZeroFollowingFourThree.lean",
        "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "root_file_copy_route": {
            "bytes": 32519,
            "sha256": "2cf44247b23fe0e7af92160872be8436122e4f4e76080431af06d2c3c551c695",
            "git_blob": "7d22f474994b124be2e3250b718ea24f8bb3ddce"
        }
    }
}

RECENT350_ORIGIN_POLICIES = {
    "53121720472": {
        "family": "five",
        "run_id": "53121720472",
        "job_id": 164498270783,
        "workflow_id": 476557739,
        "head": "bee1d13a583609d54056575a8ba6d4192790e625",
        "run_attempt": 1,
        "source_count": 5,
        "source_ids": [
            "f03e694cdc1ef8bdead7fbc269234811121f155e",
            "56d3f757699fd75621676ded94d27dae638fa2af",
            "335ecf41e3e878bb880b1a086cb21c1fe981e6ba",
            "702520560a01d11cc12ab06e3b4aa39407252937",
            "ca050a0c487f8aba9e769ff8916a061c4e26cdac"
        ],
        "selected_edges": [
            {
                "dependency_index": 1,
                "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion",
                "required_status": "REQUIRE_FULL_PASS",
                "source": {
                    "bytes": 15452,
                    "git_blob": "f03e694cdc1ef8bdead7fbc269234811121f155e",
                    "sha256": "8c8167b4ced51f66dc2634f23ad156f55572df6e29d49e8a928612dacfaa58f2"
                },
                "target_index": 2
            }
        ],
        "accepted_indices": [
            1,
            2,
            3
        ],
        "statuses": [
            "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "COMPILE_OR_INLINE_AUDIT_REJECTED",
            "COMPILE_OR_INLINE_AUDIT_REJECTED"
        ],
        "invocations": [
            1,
            1,
            1,
            1,
            1
        ],
        "public_audits": 8,
        "usable_provider_count": 353,
        "original_context_count": 350,
        "original_cache_count": 334,
        "original_compiled_count": 16,
        "original_donor_count": 17,
        "adoption_checks": 99,
        "adoption_schema": "FFBA_FIVE350_ROOT_ORIGINAL_NATIVE_ADOPTION_V1",
        "adoption_status": "THREE_EXACT_PASSES_TWO_PRIVATE_SCALAR_REJECTIONS",
        "terminal_schema": "FFBA_FIVE350_ORIGINAL_TERMINAL_METADATA_V1",
        "creation_schema": "FFBA_FIVE350_ROOT_ORIGINAL_CREATION_CUSTODY_V1",
        "summary_status": "COMPLETE_WITH_REJECTIONS_OR_UNENTERED",
        "creation_custody": {
            "bytes": 430962,
            "sha256": "9a5fc569a18e8a1856dac32f9fda05e226d3d0144b00d724c3f035264244fa16",
            "git_blob": "210179777bbdce7b33564d70f2266d62cd07b8ac"
        },
        "terminal_metadata": {
            "bytes": 46968,
            "sha256": "d636580eaf2395f24af3cd1ada076d0da9708902ce9116da9f185959e05f4b3e",
            "git_blob": "e7c6ff3c604f31c19bace1550800ae9874a4b493"
        },
        "summary": {
            "bytes": 101359,
            "sha256": "207df0fdda064445ca31f9c14635d49f012dfc517b823c559dd31d702afc01ff",
            "git_blob": "4d36b575118c55c701305e99c95e3358fdd77e60"
        },
        "adoption": {
            "bytes": 106951,
            "sha256": "7f5e027c2e561f9ace9944b509a64f5e6a8883aea17f5082c36cb36428a605be",
            "git_blob": "0b380cc328e4b3813d2ead1c139fd58dfc863bf6"
        },
        "owner_response": {
            "bytes": 18945,
            "sha256": "8e4901c565e21a690fbfa13261effeb455819effbcb2b6489440f3351903d172",
            "git_blob": "e1e889760041dedea477bb0fe0918f5bf67022b4"
        },
        "manifest": {
            "bytes": 91859,
            "sha256": "95ca36e107608b254c566f83d8db9448c400fc7230e1b03366b5678b77899a75",
            "git_blob": "65b4d0f0bd27cf0da81c773078b13a435455ee9e"
        },
        "controller": {
            "bytes": 405136,
            "git_blob": "9d74d0f3b884657d26962434fe1aa67af7de40e2",
            "sha256": "880982bfb31bc638b3ca915d63ee2404bf811cde9bbcc10f0b758c720d260f9e"
        },
        "provider_catalog": {
            "bytes": 523923,
            "git_blob": "11210d42e945117a27989e5d5f3fa892887e6198",
            "sha256": "30bb326fea18e52b621debe86c47fd664e323f8bbb8dc4a8762a3f58625ebcd4"
        },
        "source_catalog": {
            "bytes": 93348,
            "git_blob": "a438b27012c5597e6eb4774dbde3d78c32e90476",
            "sha256": "5a484702b1ee99b9869832be4db37197b33ea268507c5a9a29bfa3688e205159"
        },
        "preentry": None,
        "artifact_prefix": "ffba-original-k7-following-five-source-artifact-only"
    },
    "53124953256": {
        "family": "four",
        "run_id": "53124953256",
        "job_id": 164508399312,
        "workflow_id": 476579736,
        "head": "32cc04e1f5c53a1ba9274c720b875d64f045f839",
        "run_attempt": 1,
        "source_count": 4,
        "source_ids": [
            "85a8c96b1240bbf4ddc648621fb330ef07575c2f",
            "ec7b534094dc33b218f272272f234f505a3528c4",
            "2cee1fe787c640cd344a5c6a60298acdd9bef0f2",
            "21f3ee2b15a5970ec31f16de9f2bd4fa84d29070"
        ],
        "selected_edges": [
            {
                "dependency_index": 1,
                "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFourThreePreimage",
                "required_status": "REQUIRE_FULL_PASS",
                "source": {
                    "bytes": 10532,
                    "git_blob": "85a8c96b1240bbf4ddc648621fb330ef07575c2f",
                    "sha256": "3f7e66304136e91c681e3174553670398dbdb9c3cd611ff94bdfd49c4aa5b894"
                },
                "target_index": 2
            }
        ],
        "accepted_indices": [
            3,
            4
        ],
        "statuses": [
            "COMPILE_OR_INLINE_AUDIT_REJECTED",
            "UNENTERED_BLOCKED",
            "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
        ],
        "invocations": [
            1,
            0,
            1,
            1
        ],
        "public_audits": 5,
        "usable_provider_count": 352,
        "original_context_count": 350,
        "original_cache_count": 334,
        "original_compiled_count": 16,
        "original_donor_count": 17,
        "adoption_checks": 68,
        "adoption_schema": "FFBA_FOUR350_ROOT_ORIGINAL_TERMINAL_ADOPTION_V1",
        "adoption_status": "TWO_EXACT_PASSES_ONE_NAME_RESOLUTION_REJECTION_ONE_UNENTERED",
        "terminal_schema": "FFBA_FOUR350_ACTUAL_TERMINAL_METADATA_V1",
        "creation_schema": "FFBA_FOUR350_ORIGINAL_CREATION_CUSTODY_V1",
        "summary_status": "COMPLETE_WITH_REJECTIONS_OR_UNENTERED",
        "creation_custody": {
            "bytes": 298894,
            "sha256": "5f216ea5ec1512848a2023bb2cb31f6f2059f4e1547bdddce7fc953c6022e021",
            "git_blob": "e2f4439e097623bfd9e8155b6efd87349f12a37f"
        },
        "terminal_metadata": {
            "bytes": 94206,
            "sha256": "60d83d91043d43118f1737aad82bd6ada1f466cdf999643f16d4a527d9f18657",
            "git_blob": "bf6b0ed954f6622a02432b2455c5efea9cfe144d"
        },
        "summary": {
            "bytes": 63261,
            "sha256": "9ec463b09b35bea190bb3f56313e80b2fa8323af2efea7c5fdd1460d6452db1f",
            "git_blob": "e22c487d28f386997a19eb9c290454fcb6ce8447"
        },
        "adoption": {
            "bytes": 65868,
            "sha256": "8e83504c25100406b042694dad609d6b91a1e9f9c58fb93532e04638031a10c7",
            "git_blob": "116e4ee45c9546c1f39339c74e0cf1b717652c48"
        },
        "owner_response": {
            "bytes": 77039,
            "sha256": "94352efa82c59fa0dcbf439a8fb3bcb7c11095064862718f60e19badd82a993e",
            "git_blob": "7f86f1f1a544de0c37f3d1eb4420076354583bb4"
        },
        "manifest": {
            "bytes": 94557,
            "sha256": "9c870544759b21c94d36818caa75429279d597f813f9730400f0b9ba07953f5b",
            "git_blob": "d9b41fc96daa6f8569f7f1403035483a355b489f"
        },
        "controller": {
            "bytes": 403642,
            "git_blob": "ebdccab6dc13ffe378ef457b4e457b12d408e513",
            "sha256": "310812b10aa3c61454d4309dee12a8f709038cf3811e82cf35572412e5403962"
        },
        "provider_catalog": {
            "bytes": 523920,
            "git_blob": "3dc54490eb60b4b913901a7c8012243d46f96c7a",
            "sha256": "faa0666918859cacd07112c850cc3d516893c8e1019ef47661677148c9997e97"
        },
        "source_catalog": {
            "bytes": 69638,
            "git_blob": "176d7457821fda114512389f54c0920a721fd3c4",
            "sha256": "b44b6b7d97bec6ee2e932ba8c276c1d43694c87955b23442f086108be5fba138"
        },
        "preentry": {
            "bytes": 106712,
            "sha256": "e4b9b2a10dd1ce30b9d6ad00be198f17db5b86a7ab964ff0b4f45fd76210d3c6",
            "git_blob": "e6d8e95ad2eefeecaa6abd7bcf6da1fd19888e9c"
        },
        "artifact_prefix": "ffba-original-history-bridge-four-source-artifact-only"
    }
}

ORIGINAL_FRONTIER_323_CATALOG = {
    "bytes": 440825,
    "sha256": "71cf63af9ccd8b8b8da97ddc39713b097e5c387c2a09f866430d5d0284587eb5",
    "git_blob": "ab190a5ff1667ad21a2b018a3504b498db1330f7"
}

FRONTIER_ORIGINALS = {
    "98144c761168f883ca7e32da6e266153fd18fa22": {
        "provider": {
            "compile_artifact": {
                "artifact_id": 18381464127,
                "artifact_name": "ffba-head13-x588-c14-five-source-artifact-only-53091175780-target001-compile",
                "donor_id": "original-c9-frontier-98144c761168",
                "head": "855e63789695c9bc34e8dd80eefa3951f763fcc3",
                "inner_archive": {
                    "bytes": 664895,
                    "git_blob": "22f163854862363c182398bf62a1a93308d4bc6d",
                    "sha256": "a1ee3c964aee3912c9edeff4ce015d5eca0a3ab413ba2bbd56404a7e85f62c0b"
                },
                "inner_archive_member_suffix": "target001-compile.tar.gz",
                "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
                "outer_archive": {
                    "bytes": 665057,
                    "sha256": "5f0163693b9284fac7b977e5002385db44272299b3062ba0560d9a7e15d6bfe7"
                },
                "run": "53091175780"
            },
            "compile_receipt_member": "compile_receipt.json",
            "compile_stderr_member": "compile.stderr.txt",
            "compile_stdout_member": "compile.stdout.txt",
            "donor_id": "original-c9-frontier-98144c761168",
            "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
            "exact_ordered_audit_names": [
                "UniformCapLeftTailDynamics.PhaseSixtyOneThirteenEarlierRows.phase61_thirteen_earlier_rows"
            ],
            "exact_ordered_imported_audit_names": [
                "UniformCapLeftTailDynamics.PhaseSixtyOneThirteenEarlierRows.phase61_thirteen_earlier_rows"
            ],
            "imported_audit_source_identity": {
                "bytes": 186,
                "git_blob": "92bface7a10ba3a563588be0632d3495d8447a8c",
                "sha256": "8a1581de001c408fc487733baac887c4a74fecfd61d4274e236603e182d6410e"
            },
            "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenEarlierRows\n\n#print axioms UniformCapLeftTailDynamics.PhaseSixtyOneThirteenEarlierRows.phase61_thirteen_earlier_rows\n",
            "imported_type_check_names": [],
            "imports": [
                "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows"
            ],
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenEarlierRows",
            "no_recompile": True,
            "no_replay": True,
            "object": {
                "bytes": 1960192,
                "git_blob": "f84617b762396c7b96bed9d88fc2eb3bec8ca55e",
                "sha256": "37370c5ec917aedbbf268f766706574dacff5d287950ab02a02d09eeda1fd1da"
            },
            "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseSixtyOneThirteenEarlierRows.olean",
            "official_checker_claim": True,
            "origin_kind": "ORIGINAL_C9_FRONTIER_V2_ROOT_FILE_FIRST_ENTRY",
            "original_binding_commit": "22fb9bf7b844c207c6e98864ef398adf12538f61",
            "original_binding_identity": {
                "bytes": 8588,
                "git_blob": "5fc64104f39f4398b491cb216e3e4951d58e4bb2",
                "sha256": "e965e9c033dc09e2abf9877fa607079ff54cfd2963ae786e838fb9e80c0e25b9"
            },
            "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/98144c761168f883ca7e32da6e266153fd18fa22.json",
            "original_checker_identity": {
                "bytes": 154840392,
                "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d",
                "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
            },
            "original_controller": {
                "bytes": 253991,
                "git_blob": "81a96cc0f93b08f8ab77b9aad0551fe10b53e99b",
                "sha256": "c4c3481d002c79e72b16a18ff24199d731f30fa44acc39840c22138b478399ac"
            },
            "original_head": "855e63789695c9bc34e8dd80eefa3951f763fcc3",
            "original_job_id": 164402835533,
            "original_manifest": {
                "bytes": 110943,
                "git_blob": "aeb5576f63e670e82cf0b646f1ced9f34ef50e1f",
                "sha256": "34724d9e09a65d336ece542087f35beccb5ba0a371602d218ed1357983d9294c"
            },
            "original_owner_response": {
                "bytes": 15130,
                "git_blob": "4037715605a8dad5f1d9722a2c882653ad0f3b10",
                "sha256": "e6b45afeeb8c791e971fa3fc74a1e93a52c487e978e0d4cb2f5c356e6a7f51c0"
            },
            "original_run_attempt": 1,
            "original_run_id": "53091175780",
            "original_source_index": 1,
            "original_terminal_metadata": {
                "bytes": 31340,
                "git_blob": "2a452180f059cad7608eaa879813a90f306b6975",
                "sha256": "ec9ce15d43993224feda9d623ce74de7e48776d59fcd5670836e9c94c0e2b710"
            },
            "original_workflow_id": 476372101,
            "receipt": {
                "bytes": 46994,
                "git_blob": "a7a22574a4fdffd0348f1cc55c395dd84a08c66c",
                "sha256": "bc14e7d0f9e1fe128e02e217e77339d2d4d39369b6277a695b15a67db37daae0"
            },
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "recorded_audit_reports": [
                {
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ],
                    "name": "UniformCapLeftTailDynamics.PhaseSixtyOneThirteenEarlierRows.phase61_thirteen_earlier_rows"
                }
            ],
            "recorded_imported_audit_reports": [
                {
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ],
                    "name": "UniformCapLeftTailDynamics.PhaseSixtyOneThirteenEarlierRows.phase61_thirteen_earlier_rows"
                }
            ],
            "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "root_creation_custody": {
                "bytes": 273889,
                "git_blob": "e4838a0b65f37a76419f60415afad366ec118734",
                "sha256": "cd58036d459e4038602393aa6b008c787e1437441b186599fbac748c9e09422e"
            },
            "root_file_copy_route": {
                "bytes": 23371,
                "git_blob": "57a9809951255382afae125a8f157d86c07456e9",
                "sha256": "6f9c6ce12b00c5fbda8259d07ee98ba0d7474fc3d9f10bc39f9db10a6550c1eb"
            },
            "root_native_adoption": {
                "bytes": 137900,
                "git_blob": "7dd62e7419745b7632eb34bb204033dcfdd7d220",
                "sha256": "4776b67e8a98f2215966f1fc19604e1793c762c253f0189b08f956a90f418f16"
            },
            "runtime_receipt": {
                "bytes": 1539,
                "git_blob": "83e52a2539c967ea8ea40701a2630119f062f0b4",
                "sha256": "0586698fc6a35a48c42d3513505a0f1604c1f027aa07f0d7ebb3ef37d9680b7f"
            },
            "source": {
                "bytes": 19162,
                "git_blob": "98144c761168f883ca7e32da6e266153fd18fa22",
                "sha256": "070d89e0ad0fafd44bc57f0cbaeeaf881e975bc164db8dc491debf9d3171be01"
            },
            "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseSixtyOneThirteenEarlierRows.lean",
            "verification_scope": "PUBLIC_THEOREM_AUDITS"
        },
        "kind": "HEAD13_X588_ORIGINAL",
        "source_order": [
            "98144c761168f883ca7e32da6e266153fd18fa22",
            "ec1fe3f57f184ee91e675a67507b5f4646e52309",
            "62732d4dc2747c7e706d85d4aedfa82963fabb49",
            "39bb799a00da6c113ebffb1054a754d23b058c5d",
            "e26605e4a6c4a81b7fbfea31b56ca80252861ad8"
        ],
        "audit_vector": [
            1,
            1,
            2,
            2,
            1
        ],
        "source_catalog": {
            "bytes": 150584,
            "git_blob": "b6067db7476ae75b7dff2fe06125a3527fd30fbc",
            "sha256": "1624ecf7e776df117a108f32bf476ca87f9474f9032df36c514b75b1f92e66ba"
        },
        "owner_body": {
            "bytes": 11374,
            "sha256": "0a91caf43ff835b2b528493002b953754b2be8cfc8c87b89b47676becf3794ab",
            "git_blob": "e655a8870a57096dd13ec3a0cb419fb2089c9325"
        },
        "custody_schema": "FFBA_ROOT_ORIGINAL_CREATE_ONLY_CUSTODY_V1",
        "terminal_schema": "P196_ORIGINAL_NATIVE_TERMINAL_METADATA_V1",
        "adoption_schema": "P196_ROOT_ORIGINAL_NATIVE_ADOPTION_V1",
        "adoption_status": "CLOSED_ONE_PASS_FOUR_COMPILE_REJECTIONS",
        "adoption_checks": 176,
        "artifact_prefix": "ffba-head13-x588-c14-five-source-artifact-only-",
        "probe_artifact": 18382118628,
        "context_artifact": 18382676237,
        "original_source_index": 1,
        "original_log": {
            "bytes": 1725069,
            "sha256": "148a1a4f97ee798588879d31c89bf23d29dbbbd6e72b91e6b3a1fc3aab85d129",
            "git_blob": "8526649e9f0afe6f004f784ae40f01c399c176ec"
        },
        "original_log_endpoint_reads": 1,
        "adopted_source_count": 1,
        "ordered_public_audits": 1
    },
    "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70": {
        "provider": {
            "compile_artifact": {
                "donor_id": "original-c9-frontier-d507f7a1e13c",
                "artifact_id": 18384331264,
                "artifact_name": "ffba-phase48-c9-c14-raw-five-artifact-only-53095581693-target001-compile",
                "run": "53095581693",
                "head": "5b0902ab5bccce10e4b28717ea6e43fd04d8c9d4",
                "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
                "outer_archive": {
                    "bytes": 41659,
                    "sha256": "33b34d33a42cbc6b6a5bbe4e8a1b482a41fb12acd81b8b395264e9ecd3f94df5"
                },
                "inner_archive": {
                    "bytes": 41497,
                    "sha256": "004981dac6cb3322eaec009477c81968f37ed3b1d701a6c98248123f0d103eda",
                    "git_blob": "307bb46ea0412e58b48303a3bacbdc4c43878cbf"
                },
                "inner_archive_member_suffix": "target001-compile.tar.gz"
            },
            "compile_receipt_member": "compile_receipt.json",
            "compile_stderr_member": "compile.stderr.txt",
            "compile_stdout_member": "compile.stdout.txt",
            "donor_id": "original-c9-frontier-d507f7a1e13c",
            "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
            "exact_ordered_audit_names": [
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_state_two",
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.phase49_seven_four_zero_impossible",
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_seven_four_impossible"
            ],
            "exact_ordered_imported_audit_names": [
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_state_two",
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.phase49_seven_four_zero_impossible",
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_seven_four_impossible"
            ],
            "imported_audit_source_identity": {
                "bytes": 409,
                "sha256": "e7859acadf25d3689adbf3fd69a5578656dba8a9a86f3295303b0436ea75d40c",
                "git_blob": "f30140671f4d93bf3c003d3fb635f2df8149496d"
            },
            "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFortyNineStateTwo\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_state_two\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.phase49_seven_four_zero_impossible\n\n#print axioms UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_seven_four_impossible\n",
            "imported_type_check_names": [],
            "imports": [
                "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete"
            ],
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFortyNineStateTwo",
            "no_recompile": True,
            "no_replay": True,
            "object": {
                "bytes": 98528,
                "sha256": "8f67b37e0b62bffaeb885cd65af3469d0b250a0f679b4bcc703907387b2438d4",
                "git_blob": "9f3adcaceaf97b231a3725ea51c0a6b67e7b0629"
            },
            "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightFortyNineStateTwo.olean",
            "official_checker_claim": True,
            "origin_kind": "ORIGINAL_C9_FRONTIER_V2_ROOT_FILE_FIRST_ENTRY",
            "original_binding_commit": "a5c5040e39c6d91a7f24440eedd367b49400ba60",
            "original_binding_identity": {
                "bytes": 8480,
                "sha256": "c4fa4ff5eee47c2d51d6e1808b3c808f4a5307ea0bd6ddf38d565c8b43139ca0",
                "git_blob": "cf688b07d76acc341bad744c5e270c16d7365462"
            },
            "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/d507f7a1e13c9d7fb59714e99ba0b05ea2999c70.json",
            "original_checker_identity": {
                "bytes": 154840392,
                "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d",
                "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
            },
            "original_controller": {
                "bytes": 255084,
                "git_blob": "ef820f3a7401fdd93f09109c8bbd423ef4b4d0a4",
                "sha256": "8a6ea9f6cf586b315ceaeda74f64a1c0432d386d8293af267ab7b3774ebd35b8"
            },
            "original_head": "5b0902ab5bccce10e4b28717ea6e43fd04d8c9d4",
            "original_job_id": 164416697819,
            "original_manifest": {
                "bytes": 162630,
                "sha256": "e1f4ec4da74a39ae1e98c3520efbaee954b64ecc645d9abe718846970ac98bdc",
                "git_blob": "8a7679775291f151bfc1d5efffbf195f82fb0ad3"
            },
            "original_owner_response": {
                "bytes": 15164,
                "sha256": "bc86f9314efb19a0b1a238f6b8bf9707071b526682a2863fe911deb36052f559",
                "git_blob": "8904743488090233f072252bef3f49a5f891a2e9"
            },
            "original_run_attempt": 1,
            "original_run_id": "53095581693",
            "original_source_index": 1,
            "original_terminal_metadata": {
                "bytes": 31620,
                "sha256": "0c47c0be1860980b2b3380af6111434bc07d5c912dda0eeb05335ae9617efbd4",
                "git_blob": "9f7707b9c31270dac5bff4b47203c2fa49d3808b"
            },
            "original_workflow_id": 476395988,
            "receipt": {
                "bytes": 32368,
                "sha256": "e4533e9c07d3a7de5d7b2955a849ed87a9b7e0c22723d508d599c9577780b34f",
                "git_blob": "a17458412386b1b9fbd804c5142b8112eb118fe6"
            },
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "recorded_audit_reports": [
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_state_two",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.phase49_seven_four_zero_impossible",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_seven_four_impossible",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                }
            ],
            "recorded_imported_audit_reports": [
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_state_two",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.phase49_seven_four_zero_impossible",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_seven_four_impossible",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                }
            ],
            "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "root_creation_custody": {
                "bytes": 296948,
                "sha256": "f34e836a58a00fee8cce641f84c2024b793c80433369e77403ec94571fb2fa5c",
                "git_blob": "6482b21a0f89fe60898cfc0e07cd9e8f3aa4b872"
            },
            "root_file_copy_route": {
                "bytes": 23665,
                "sha256": "7596b77ead844c4456395858765af9e7f8414d095939e943b913876850d225c6",
                "git_blob": "7ae185ee847f23658c06bb272c8919a6896b7218"
            },
            "root_native_adoption": {
                "bytes": 59882,
                "sha256": "c14b46846b7dc287885ddec19f36de5bfcd591b74c073a6bf708b15ce22e5cf0",
                "git_blob": "e28874d373d9c403994ede4416a78d871d027639"
            },
            "runtime_receipt": {
                "bytes": 1656,
                "sha256": "ca8c2f3704154ba7b778090929643858b81e20bc222085cc088c05fc833d306c",
                "git_blob": "ce7466c1c59d1e5e37e098aac5cfd379c2920f48"
            },
            "source": {
                "bytes": 3845,
                "git_blob": "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70",
                "sha256": "03d759d68aa21de078cf97a78223e8f070b4385947cc96f140191174372e2c8a"
            },
            "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyEightFortyNineStateTwo.lean",
            "verification_scope": "PUBLIC_THEOREM_AUDITS"
        },
        "kind": "RAW_PHASE48_C9_C14_ORIGINAL",
        "source_order": [
            "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70",
            "82ec308d5a8e45e74486e22dfa674fcbba7b15e9",
            "4dee19e50d833bfd96ce5d23646a37465c659c4e",
            "d789dc2bdbbac5519006679c2927121971c64155",
            "5e2514f514845c401c01a59118ed5ff14c3d8d89"
        ],
        "audit_vector": [
            3,
            3,
            2,
            2,
            2
        ],
        "source_catalog": {
            "bytes": 126047,
            "git_blob": "0177f4e269e64ce82c91828785688ea939cdcd83",
            "sha256": "ab250db947f7cd736271aba15a49b674ac1a30d71a06030f51b49e2eb8b90df8"
        },
        "owner_body": {
            "bytes": 11407,
            "sha256": "5f3af3917aafd4dd57780392dbfbb2c916d56d0a4f45ed796ddd387c7fa5ee3d",
            "git_blob": "965f3042224f8483d574bfa04e80d3d17803f7bc"
        },
        "custody_schema": "FFBA_ROOT_ORIGINAL_RAW_FIVE_CREATION_CUSTODY_V1",
        "terminal_schema": "FFBA_RAW_FIVE_TERMINAL_METADATA_V1",
        "adoption_schema": "FFBA_ROOT_DISTINCT_NATIVE_ADOPTION_V1",
        "adoption_status": "THREE_ACCEPTED_TWO_REJECTED_NO_P196_RESOLUTION",
        "adoption_checks": 110,
        "artifact_prefix": "ffba-phase48-c9-c14-raw-five-artifact-only-",
        "probe_artifact": 18383727527,
        "context_artifact": 18384396724,
        "original_source_index": 1,
        "original_log": {
            "bytes": 1462664,
            "sha256": "0ec72b284102c13343d29caae3ed57244fab0c9cb16133533699e55e23f98ba5",
            "git_blob": "d8dfe8b7736ccd4d37553ea5b478d8af6c4e2f33"
        },
        "original_log_endpoint_reads": 1,
        "adopted_source_count": 3,
        "ordered_public_audits": 7
    }
}

K3_ORIGINAL_REPAIR6_317_CATALOG = {
    "bytes": 384092,
    "sha256": "2ff211753efd7e62df5a565628e68ad93cf6d464e20a55e155a3c45926be1724",
    "git_blob": "2ca91368ea4c880964e11b9ec665088719ea9989"
}

K3_COPIED_ORIGINALS = {
    "5672a02bac9dea8ea9fe4846911528f4b3a2b061": {
        "provider_fields": {
            "schema": "FFBA_K3_ACTUAL_PHASE49_ORIGINAL_PASS_PROVIDER_V1",
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight",
            "source": {
                "bytes": 3425,
                "git_blob": "5672a02bac9dea8ea9fe4846911528f4b3a2b061",
                "sha256": "1b907a89dfd6cab2d2d1fb165e09bfdb07134bf9f022ef2f08bd0240598e755d"
            },
            "object": {
                "bytes": 197176,
                "sha256": "2bdc9c8fa1be16eb43161c33854135353b7d885c8dd654dc9bcc36db97e608fc",
                "git_blob": "f94c4f4b9654ff2b6cb8cfd5d435831e3b051f6f"
            },
            "imports": [
                "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFortyNineStateTwo"
            ],
            "receipt": {
                "bytes": 30501,
                "sha256": "5ca5f4b9ed2ef4c080fdd2f597fad5faa5e7a8be0d37767af55178258bbd474a",
                "git_blob": "3a82ae29f63b64026d8dc84a592b990da8b7d83e"
            },
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "origin_kind": "ACTUAL2_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
            "original_source_index": 2,
            "original_run_id": "53100918770",
            "original_run_attempt": 1,
            "original_job_id": 164433500223,
            "original_workflow_id": 476427661,
            "original_head": "682d646ac7e979547b02bda33853339c8e7c2eb4",
            "original_manifest": {
                "bytes": 135478,
                "sha256": "af4b9a5fbba47beba476f0b916fcbaa114ec28b3dec1514ce375ffa32d790313",
                "git_blob": "dfbba1aa6acac74ebeb5ac7e131ea1de6fda64e5"
            },
            "original_controller": {
                "bytes": 422116,
                "git_blob": "73d1eb07de01a8a71cc1231f600e23d090b404cf",
                "sha256": "ab9b8d99278b87afbbe63a4e43eca09c03f9fdb4c9734ae8fe27bc20910a9c3a"
            },
            "original_source_catalog": {
                "bytes": 81333,
                "git_blob": "b78f4574c376bc45ab85d045e5aba4bfb75195bc",
                "sha256": "f4f9fa8c778e81e59c3504674277457b8f4087a05fda73634630e5f886ea7746"
            },
            "original_provider_catalog": {
                "bytes": 473342,
                "git_blob": "4e36e87bd32a473e5ffbef9fe575101c05406c23",
                "sha256": "02b5f242d8cfd4c92fc8d99b2cf657dd0957f15a9d1b9b3f090c887a17381e7e"
            },
            "original_binding_identity": {
                "bytes": 8507,
                "sha256": "add11fa9c39c82452962d1c1c0b53cff56be66a44d132efaadb8ec601cdc2d46",
                "git_blob": "07d5ca7d7f25242abfae52838f63d1634d22139a"
            },
            "original_binding_commit": "504f70148be866f9c695a25d53db482a3c4d8659",
            "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/5672a02bac9dea8ea9fe4846911528f4b3a2b061.json",
            "original_checker_identity": {
                "bytes": 154840392,
                "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
                "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
            },
            "root_creation_custody": {
                "bytes": 170998,
                "sha256": "c2c046d0efd422c2ef114f3255cc3f6afa22ced0db499ff1c41d30036d0b82a2",
                "git_blob": "34463ff386f171ee3af0f19fe78da417878d274f"
            },
            "original_owner_response": {
                "bytes": 17221,
                "sha256": "01f503025c065fd7d91a235e225abafad5b384d3600296dccf0a9dd678fd8355",
                "git_blob": "b07e2943229b0737cedf46889f4dadddc6860535"
            },
            "original_owner_body": {
                "bytes": 13621,
                "sha256": "3d9e06060f23d8d9c520ac59fc1677641a9f0b234f5ec691734d15adc11ab6ab",
                "git_blob": "47d65147a8896b2b60c45cc8dbb2ef6d933a94a9"
            },
            "original_terminal_metadata": {
                "bytes": 48989,
                "sha256": "afab6ac1e4ed12486c3b8cea606242d5d23c17c252105c8496fda71610f36b41",
                "git_blob": "8a69b52f7647d1fe4f0d4fa6bc7da0eda47a87d1"
            },
            "root_native_adoption": {
                "bytes": 23487,
                "sha256": "a24b5b6de3caea5852cfe9b2564d3e3e23adb477f0b44cab8dd1c9eb463a73af",
                "git_blob": "2a5f380d0a6ce8406959726fe843e9eaa07e7672"
            },
            "runtime_receipt": {
                "bytes": 1539,
                "sha256": "02f08232b69414c7c0809aa3c914b6b6fe419600a1a4b09262d635235fefc952",
                "git_blob": "bd4612e674e0fda86d436316faf74c9c3829513f"
            },
            "exact_ordered_audit_names": [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Eight.phase51_prefix_forces_phase49_eight"
            ],
            "exact_ordered_imported_audit_names": [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Eight.phase51_prefix_forces_phase49_eight"
            ],
            "recorded_audit_reports": [
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Eight.phase51_prefix_forces_phase49_eight",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                }
            ],
            "recorded_imported_audit_reports": [
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Eight.phase51_prefix_forces_phase49_eight",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                }
            ],
            "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Eight.phase51_prefix_forces_phase49_eight\n",
            "imported_audit_source_identity": {
                "bytes": 200,
                "sha256": "7912561b9a35602e53a94ddeca05b0f138ed7a24505ef8d3d275d0828e26a5ba",
                "git_blob": "c2b3b89ada80599b763870043db97c35316b823f"
            },
            "imported_type_check_names": [],
            "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "official_checker_claim": True,
            "verification_scope": "PUBLIC_THEOREM_AUDITS",
            "no_recompile": True,
            "no_replay": True,
            "donor_id": "original-actual2-5672a02bac9d",
            "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyThreeSeventeenPhase49Eight.lean",
            "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyThreeSeventeenPhase49Eight.olean",
            "compile_receipt_member": "compile_receipt.json",
            "compile_stdout_member": "compile.stdout.txt",
            "compile_stderr_member": "compile.stderr.txt",
            "compile_artifact": {
                "artifact_id": 18385268971,
                "artifact_name": "ffba-c9-actual-fc758-phase49-two-source-artifact-only-53100918770-target002-compile",
                "donor_id": "original-actual2-5672a02bac9d",
                "head": "682d646ac7e979547b02bda33853339c8e7c2eb4",
                "inner_archive": {
                    "bytes": 74791,
                    "sha256": "4c1f5b81c67e2a49e8d9e369f5b6ce028a94fc022ef1a3eb68d7e85556fc9b93",
                    "git_blob": "3eae4309ae14e81fd69171e93f1fe3663aba30b4"
                },
                "inner_archive_member_suffix": "target002-compile.tar.gz",
                "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
                "outer_archive": {
                    "bytes": 74953,
                    "sha256": "0a3979f53481d965d68f1bde897b658fe0bdfafb60f8587d62698a1071837fa4"
                },
                "run": "53100918770"
            },
            "root_file_copy_route": {
                "bytes": 23502,
                "sha256": "00f5c30770d19b01f46158d2860317915338299c08f22d2baaa995f4bd6ed99f",
                "git_blob": "fe40f4548305fcd930433df1de114d2d425a77ce"
            }
        },
        "kind": "ACTUAL2_FRESH_PASS",
        "route_schema": "FFBA_K3_ACTUAL_PHASE49_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "target_count": 2,
        "copied_count": 327,
        "overall_conclusion": "failure",
        "source_order": [
            "fc758e0917bd09ebc663a9e4c98ffd59c744b717",
            "5672a02bac9dea8ea9fe4846911528f4b3a2b061"
        ],
        "probe": 18385823968,
        "context": 18386261517,
        "artifact_prefix": "ffba-c9-actual-fc758-phase49-two-source-artifact-only-"
    },
    "63c62139734f4a57aaf8603ff912e3fc17e3ec13": {
        "provider_fields": {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage",
            "source": {
                "bytes": 13888,
                "git_blob": "63c62139734f4a57aaf8603ff912e3fc17e3ec13",
                "sha256": "da17583e7002988895ffa402d7eada35e784cf7d5c0e4d7d96b4f1b324ab1610"
            },
            "object": {
                "bytes": 1131536,
                "sha256": "d96fd596768f1a0e88e675c84979994d3daa0a199a54b3a8a8f0f27573411779",
                "git_blob": "51e58efc62cf952fde8c598501f84e6726fcf9f9"
            },
            "imports": [
                "P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling"
            ],
            "receipt": {
                "bytes": 89813,
                "sha256": "9321b341aa8c0ed925b8d32a3d5b6b238fcbb98136ca412c37cd65a49abc8218",
                "git_blob": "fff7b2d55a0e4338919e781906e423e5fc8022f7"
            },
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "origin_kind": "RAW6_FIRST_CONTINUATION_V2_ORIGINAL_PASS",
            "entry_kind": "EXACT_ORIGINAL_ZERO_ENTRY_FIRST_COMPILATION",
            "original_source_index": 1,
            "original_run_id": "53106790900",
            "original_run_attempt": 1,
            "original_job_id": 164451653810,
            "original_workflow_id": 476461281,
            "original_head": "65ac740b65abc73a1bebbdef2a9e849ae8f89ca3",
            "original_manifest": {
                "bytes": 174423,
                "sha256": "1faa731fa467db28e77905b7b87592778077db084c1fa01f3250c5215ee6d3d8",
                "git_blob": "3a89c5abd01a83ce2ef7197e35f982b5560899b1"
            },
            "original_controller": {
                "bytes": 339018,
                "git_blob": "46c5b9dc804c21220a7fbc798e153eae1df5a91e",
                "sha256": "be39415e394e976efcbe596774a140b3ac6e1808281a958c61509c65cf05bb10"
            },
            "original_source_catalog": {
                "bytes": 134532,
                "git_blob": "e04d459243bb13cf4c48e66eca0a4575255f8976",
                "sha256": "7954778a13abf4cc94c97247b318e7be0c8b607315ca607746bc1109092ccc15"
            },
            "original_provider_catalog": {
                "bytes": 440825,
                "git_blob": "ab190a5ff1667ad21a2b018a3504b498db1330f7",
                "sha256": "71cf63af9ccd8b8b8da97ddc39713b097e5c387c2a09f866430d5d0284587eb5"
            },
            "original_binding_identity": {
                "bytes": 13095,
                "sha256": "684da00254c28cae59eaabe471c242a8ebfc42d77acb17cb1b0d9e2d47c279a6",
                "git_blob": "58bb9de5d4d11ae3f5536849eb785d764c3bd2c7"
            },
            "original_binding_commit": "034da8ca8aa80b716d8d625aef4afd951426caf3",
            "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/63c62139734f4a57aaf8603ff912e3fc17e3ec13.json",
            "original_checker_identity": {
                "bytes": 154840392,
                "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
                "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
            },
            "root_creation_custody": {
                "bytes": 411288,
                "sha256": "cc80f0888e92da0a8ba284ba30852406a2d1e3ad151e9df10b6def0db619cd1d",
                "git_blob": "8ceed47b4686b877f9c889139194af42d1f43e67"
            },
            "original_owner_response": {
                "bytes": 32671,
                "sha256": "e5679fc71bc7ca1242c9faa29e2b6a9b65d1a3ce284240b7df675b6f8c22d8df",
                "git_blob": "8b6f344adeda90ba437096b990db12a1017ede9c"
            },
            "original_owner_body": {
                "bytes": 28815,
                "sha256": "0c119fc808c8428dc36e9b964d83213c1b5da7cfcc96d6eaf05f33bd0e30b976",
                "git_blob": "aff9cb3274d180541f96dbcb22fe3b4da35bea79"
            },
            "original_terminal_metadata": {
                "bytes": 60575,
                "sha256": "5195b6367d8087502967a4a5b85b91e3dba612c82959c841a8d523d71099880c",
                "git_blob": "554f556b6bd1a53eb01fbf1744f1f122da6efbd8"
            },
            "original_stage_qualification": {
                "bytes": 47771,
                "sha256": "aceba6d53314fc3baaf75d7ddfce79c9bafc81bb479d5290027c05ee986a86da",
                "git_blob": "d412851aced63dab844c6094493ca94a9c8b32fa"
            },
            "original_admission": {
                "bytes": 4664,
                "sha256": "671a3ba5e9f5b5b96ad3943b7d98632d2c59dfce02055876a2b1d065d34a7869",
                "git_blob": "9ab132bd179987fcf48025c4b4e5dab2fde63cc1"
            },
            "root_native_adoption": {
                "bytes": 48527,
                "sha256": "23b4fceb17462a6c17f0f78cf8c7048e391e48107474aa1ce5d8e9945523bb04",
                "git_blob": "3edd4baeafe905927e70375bf5c8c9cb68d7ece8"
            },
            "original_terminal_summary": {
                "bytes": 246644,
                "sha256": "1bbca0f23c84866260ac6834d3ad865871dd4841a55da82bc8d8b64a3b837955",
                "git_blob": "451ff637ced0ab9ccf3a3fc07aa3550e0d2798ae"
            },
            "original_zero_entry_adoption": {
                "bytes": 14429,
                "sha256": "fbbf1b1acfdf8e713d83e63eacf037044189d7dc827416554bab2ade298e654e",
                "git_blob": "d1361aa41f9754e41fd8623a142d613b8f2a540e"
            },
            "runtime_receipt": {
                "bytes": 1539,
                "sha256": "b2ed144c41641ef140b900f4935876fa5fb0930002a55dc1acfdad801d295f7c",
                "git_blob": "c328b48b999e61574ca72e3b262cc12a3c6c55a0"
            },
            "exact_ordered_audit_names": [
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_head_eight_fourteen_thirteen_preimage",
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_first_impossible",
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_large_second_impossible"
            ],
            "exact_ordered_imported_audit_names": [
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_head_eight_fourteen_thirteen_preimage",
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_first_impossible",
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_large_second_impossible"
            ],
            "recorded_audit_reports": [
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_head_eight_fourteen_thirteen_preimage",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_first_impossible",
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_large_second_impossible",
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ]
                }
            ],
            "recorded_imported_audit_reports": [
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_head_eight_fourteen_thirteen_preimage",
                    "axioms": [
                        "propext",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_first_impossible",
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ]
                },
                {
                    "name": "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_large_second_impossible",
                    "axioms": [
                        "propext",
                        "Classical.choice",
                        "Quot.sound"
                    ]
                }
            ],
            "imported_audit_source_utf8": "import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_head_eight_fourteen_thirteen_preimage\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_first_impossible\n\n#print axioms UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_large_second_impossible\n",
            "imported_audit_source_identity": {
                "bytes": 453,
                "sha256": "852b5fe60e2ae875e1c2fda1047fa9b157f81e77dee8dcbe5fae02ff88e443e0",
                "git_blob": "70f3d6c76a35671053ad0d88e6f85493b88f112a"
            },
            "imported_type_check_names": [],
            "recorded_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
            "official_checker_claim": True,
            "verification_scope": "PUBLIC_THEOREM_AUDITS",
            "no_recompile": True,
            "no_replay": True,
            "donor_id": "original-mixed5-63c62139734f",
            "source_member": "source/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyFourteenThirteenPreimage.lean",
            "object_member": "object/P196/UniformCapLeftTailDynamics/RootEightPhaseFiftyFourteenThirteenPreimage.olean",
            "compile_receipt_member": "compile_receipt.json",
            "compile_stdout_member": "compile.stdout.txt",
            "compile_stderr_member": "compile.stderr.txt",
            "compile_artifact": {
                "artifact_id": 18388661367,
                "artifact_name": "ffba-c9-preimage-right-joint-mixed-first-entry-artifact-only-53106790900-target001-compile",
                "donor_id": "original-mixed5-63c62139734f",
                "head": "65ac740b65abc73a1bebbdef2a9e849ae8f89ca3",
                "inner_archive": {
                    "bytes": 393216,
                    "sha256": "bc50f7c0d35cdcb6151f41f8657f2b340dd018d826fc26187cfe87f7903f6512",
                    "git_blob": "9a6ec8a655f153a7d4f1c196e5ec92bbe0de0c68"
                },
                "inner_archive_member_suffix": "target001-compile.tar.gz",
                "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ",
                "outer_archive": {
                    "bytes": 393378,
                    "sha256": "b1369f04c084bf0139293a0c219d63aa7b8e227049c5f333cfc74a9074b6ab3d"
                },
                "run": "53106790900"
            },
            "root_file_copy_route": {
                "bytes": 65307,
                "sha256": "43bca20761c694e311aba618f798898ed68e3fd742be9621101e7c193ef7a839",
                "git_blob": "f23061838a2a2558e376e2cab7edf90e0cbde69e"
            }
        },
        "kind": "RAW6_CONTINUATION_PASS",
        "route_schema": "FFBA_K3_RAW6_CONTINUATION_ORIGINAL_PASS_COPY_ROUTE_V1",
        "target_count": 5,
        "copied_count": 323,
        "overall_conclusion": "success",
        "source_order": [
            "63c62139734f4a57aaf8603ff912e3fc17e3ec13",
            "fef79df9be0408a4ab27ca94cd7c70deb785cfd8",
            "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7",
            "108f198d498187e01db13d67bf91decf2c48dd23",
            "bae048b057b3655f308d70a3a2714025bee2b5f5"
        ],
        "probe": 18387414888,
        "context": 18388323539,
        "artifact_prefix": "ffba-c9-preimage-right-joint-mixed-first-entry-artifact-only-"
    }
}

K3_RAW6_ZERO_PINS = {
    "original_manifest": {
        "bytes": 163086,
        "sha256": "5b2de7006c92f6b55c4629db16a51afdb2cd910ac6591c209118a917c426b4fd",
        "git_blob": "127e669d4ee6a280294e040f8435fa9eef2aee73"
    },
    "original_controller": {
        "bytes": 256864,
        "sha256": "032c87fb45f670810a7a8f3d11a514aebefadebce9efe4d36b7a145d4b2429b0",
        "git_blob": "ed09859e2499b9e7eb7f2790c9cb5755af9aa188"
    },
    "original_source_catalog": {
        "bytes": 122949,
        "sha256": "9ff97ac0f9fda2496c60ff285abb458c776c937858d238b56c316c99ed82f969",
        "git_blob": "3699fdb8360c4315e627c739aeab5dc9c10b9b2e"
    },
    "original_provider_catalog": {
        "bytes": 440825,
        "sha256": "71cf63af9ccd8b8b8da97ddc39713b097e5c387c2a09f866430d5d0284587eb5",
        "git_blob": "ab190a5ff1667ad21a2b018a3504b498db1330f7"
    },
    "adoption": {
        "bytes": 14429,
        "sha256": "fbbf1b1acfdf8e713d83e63eacf037044189d7dc827416554bab2ade298e654e",
        "git_blob": "d1361aa41f9754e41fd8623a142d613b8f2a540e"
    },
    "terminal_summary": {
        "bytes": 18168,
        "sha256": "61eb28b96aa69fbb91f3f040dcc389674dc9304fd392c5bcba888a2902c8405b",
        "git_blob": "9a6c5256f72bace6c3524d8571fe496f261898c9"
    },
    "terminal_metadata": {
        "bytes": 41654,
        "sha256": "e7301bd8fc7464cb7ebfa00f0a3dcd9041d7055962812952b4625892e81a548d",
        "git_blob": "60e0c78ce4c0bea92e89e17e8d16f1e61b0454a1"
    },
    "original_custody": {
        "bytes": 234951,
        "sha256": "de98486a2025b5c8e7608db6e0171f2812af392e2596a76896c807b61014a609",
        "git_blob": "0e4140ff3204911b2b909c3e6e7e6063e2b80039"
    },
    "owner_body": {
        "bytes": 19155,
        "sha256": "e84814048fdef2b77a368e983fb38d96a505163a098fb8ee291b397ae77f522c",
        "git_blob": "002201f885f9985bb65b749b11c5237aa55fb06d"
    },
    "owner_capture": {
        "bytes": 23010,
        "sha256": "bd21d337b1c94111eb09eda9ee47df619c01a7ec1360d683fd8b9eb90bf96293",
        "git_blob": "f7acf2240ea462075d151beb4549611ff6068180"
    },
    "original_admission": {
        "bytes": 5219,
        "sha256": "c9bc4b97e4276bcaf5c2b2e8f2b7d2a67bdec1fc09a5ada43bc787c1d853eaa4",
        "git_blob": "929ce90bb527c7e254ec9e906b842d8516ca54d9"
    },
    "frame_index": {
        "bytes": 8659,
        "sha256": "9892e0c2c605c75268f88e60375704548432025d62379a14c865d7b29f7f0fe0",
        "git_blob": "fcd783d23344abd37f79ab3e33f891e2a40096ae"
    }
}

K3_TEXT_BYTES = {}


def ident(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def checked(data, expected, label):
    actual = ident(data)
    for k in ("bytes", "sha256", "git_blob"):
        if k in expected and actual[k] != expected[k]:
            raise RuntimeError(label + ": identity mismatch " + k)
    return actual


def write_json(name, value):
    path = EVIDENCE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()
    path.write_bytes(data)
    return ident(data)


def blob(sha):
    result = api("/git/blobs/" + sha)
    data = base64.b64decode(result["content"], validate=False)
    checked(data, {"git_blob": sha}, "Git blob")
    return data


def module_path(module, suffix):
    if not re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module):
        raise RuntimeError("Invalid project module path")
    return CONTEXT.joinpath(*module.split(".")).with_suffix(suffix)


def limit_child():
    resource.setrlimit(resource.RLIMIT_AS, (M["limits"]["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def required_run(label, argv, cwd, env, bounded=False):
    global NETWORK_BLOCKED
    r = run_process(label, argv, cwd, env, bounded)
    if r["exit_code"] != 0:
        logs = r["stdout"] + "\n" + r["stderr"]
        if re.search(r"\b(?:HTTP|status|error|response)\b[^\n]*\b(?:401|403|429)\b|rate limit exceeded|secondary rate limit", logs, re.I):
            NETWORK_BLOCKED = {"transport": "public_setup_process", "label": label,
                               "status": "LITERAL_AUTH_OR_RATE_TEXT_OBSERVED_NO_HTTP_CODE_INFERRED",
                               "action": "STOP_ALL_NETWORK_AND_NEW_SOURCE_ENTRIES_NO_RETRY",
                               "observed_at": time.time()}
            write_json("network_backoff.json", NETWORK_BLOCKED)
            print("FFBA_SETUP_TRANSPORT_BLOCK " + json.dumps(NETWORK_BLOCKED), flush=True)
        raise RuntimeError(label + " failed; see exact process receipt")
    return r


def literal_strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for v in value.values():
            yield from literal_strings(v)
    elif isinstance(value, list):
        for v in value:
            yield from literal_strings(v)


def audit_output(result, expected):
    reports = []
    text = result["stdout"] + "\n" + result["stderr"]
    pattern = r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text, re.S):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        reports.append({"name": match.group(1), "axioms": axioms})
    passed = (
        result["exit_code"] == 0 and not result["wall_timeout"]
        and [r["name"] for r in reports] == expected
        and all(set(r["axioms"]) <= set(M["allowed_axioms"]) for r in reports)
    )
    return {"passed": passed, "reports": reports, "expected": expected}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download_public(url, destination, expected=None):
    network_allowed()
    safe_url = urllib.parse.urlsplit(url)
    context = {"method": "GET", "host": safe_url.hostname,
               "path": safe_url.path, "stage": CONTROL_STAGE, "token_forwarded": False}
    try:
        with HttpWallDeadline(300):
            with urllib.request.urlopen(urllib.request.Request(url, headers={
                "User-Agent": "FFBA-Root361-artifact-only-original-check"
            }), timeout=300) as response, destination.open("xb") as output:
                total = 0
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    limit = expected["bytes"] if expected else 1024 * 1024 * 1024
                    if total > limit:
                        raise RuntimeError("Public download exceeds its finite original size bound")
                    output.write(chunk)
    except urllib.error.HTTPError as exc:
        observe_http_failure(exc, context)
        raise
    if expected:
        actual_bytes = destination.stat().st_size
        h = hashlib.sha256()
        with destination.open("rb") as inp:
            for chunk in iter(lambda: inp.read(1024 * 1024), b""):
                h.update(chunk)
        if actual_bytes != expected["bytes"] or h.hexdigest() != expected["sha256"]:
            raise RuntimeError("Downloaded immutable artifact identity mismatch")


def run_process(label, argv, cwd, env, bounded=True):
    global ACTIVE_PROCESS
    start = time.monotonic()
    intent = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd),
        "status": "ABOUT_TO_CREATE_PROCESS", "wall_time": time.time(),
        "limits": M["limits"] if bounded else {"seconds": 1200},
    }
    write_json("intents/" + label + ".json", intent)
    outpath, errpath = EVIDENCE / (label + ".stdout.txt"), EVIDENCE / (label + ".stderr.txt")
    timeout = False
    with outpath.open("xb") as out, errpath.open("xb") as err:
        p = subprocess.Popen([str(x) for x in argv], cwd=cwd, env=env, stdout=out, stderr=err,
            start_new_session=True, preexec_fn=limit_child if bounded else None)
        ACTIVE_PROCESS = p
        CREATED_PROCESSES[label] = {"pid": p.pid, "process_created": True}
        intent.update({"status": "PROCESS_CREATED_RESULT_UNCOLLECTED", "pid": p.pid})
        write_json("intents/" + label + ".json", intent)
        try:
            code = p.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(p.pid, signal.SIGKILL)
            code = p.wait(timeout=30)
    ACTIVE_PROCESS = None
    result = {
        "label": label, "argv": [str(x) for x in argv], "cwd": str(cwd), "pid": p.pid,
        "exit_code": code, "wall_timeout": timeout, "elapsed_seconds": time.monotonic() - start,
        "stdout": outpath.read_text(errors="replace"), "stderr": errpath.read_text(errors="replace"),
        "stdout_identity": ident(outpath.read_bytes()), "stderr_identity": ident(errpath.read_bytes()),
        "status": "COLLECTED", "process_created": True,
    }
    write_json("processes/" + label + ".json", result)
    return result


def assert_runtime_integrity():
    if RUNTIME_ROOT is None or len(STANDARD_FILES) != 1471:
        raise RuntimeError("Runtime identity inventory is unavailable")
    check_file(RUNTIME_ROOT / "bin" / "lean",
               {"sha256": PINNED_RUNTIME["lean_binary_sha256"]}, "Pinned Lean executable")
    seen = set()
    for item in STANDARD_FILES:
        relative = item["path"]
        if not relative.startswith("lib/lean/") or not relative.endswith(".olean") or ".." in relative.split("/") or relative in seen:
            raise RuntimeError("Invalid standard object identity path")
        seen.add(relative)
        check_file(RUNTIME_ROOT / relative, item, "Pinned standard object")
    if CHECKER_BINARY_ID is not None:
        check_file(CHECKER_PATH, CHECKER_BINARY_ID, "SAME official checker executable")
    return {"standard_object_count": len(seen), "standard_catalog": M["standard_object_catalog"],
            "lean_sha256": PINNED_RUNTIME["lean_binary_sha256"],
            "checker_identity": CHECKER_BINARY_ID, "status": "EXACT"}


def setup_runtime():
    global RUNTIME_ROOT, CHECKER_PATH, CHECKER_BINARY_ID
    archive = ROOT / "lean.tar.zst"
    download_public(M["runtime"]["asset_url"], archive)
    env = clean_environment()
    required_run("runtime-extract", ["tar", "--zstd", "-xf", archive, "-C", ROOT], ROOT, env)
    runtime = ROOT / "lean-4.19.0-linux"
    RUNTIME_ROOT = runtime
    assert_runtime_integrity()
    lean = runtime / "bin" / "lean"
    checked(lean.read_bytes(), {"sha256": M["runtime"]["lean_binary_sha256"]}, "Pinned Lean binary")
    env["PATH"] = str(runtime / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(CONTEXT) + os.pathsep + str(runtime / "lib" / "lean")
    version = required_run("runtime-version", [lean, "--version"], CONTEXT, env)
    if "version 4.19.0" not in version["stdout"]:
        raise RuntimeError("Wrong Lean version")
    checker_dir = ROOT / "lean4checker"
    required_run("checker-clone", ["git", "clone", "--quiet", "--depth", "1", "--branch",
        M["checker"]["tag"], M["checker"]["repository"], checker_dir], ROOT, env)
    pin = required_run("checker-pin", ["git", "rev-parse", "HEAD"], checker_dir, env)
    if pin["stdout"].strip() != M["checker"]["commit"]:
        raise RuntimeError("Wrong official checker commit")
    build_env = dict(env)
    build_env.pop("LEAN_PATH", None)
    required_run("checker-build", ["lake", "build", "lean4checker"], checker_dir, build_env)
    checker = checker_dir / ".lake" / "build" / "bin" / "lean4checker"
    if not checker.is_file():
        raise RuntimeError("Official checker binary absent")
    CHECKER_PATH = checker
    CHECKER_BINARY_ID = file_identity(checker)
    write_json("runtime_identity.json", {
        "lean": ident(lean.read_bytes()), "version": version["stdout"],
        "checker": ident(checker.read_bytes()), "checker_commit": M["checker"]["commit"],
        "runtime_archive": {"bytes": archive.stat().st_size},
        "standard_object_catalog": M["standard_object_catalog"],
        "standard_objects": 1471,
    })
    return lean, checker, env



def request_stop(signum, frame):
    global STOP_SIGNAL
    STOP_SIGNAL = signum
    if ACTIVE_PROCESS is not None:
        try:
            os.killpg(ACTIVE_PROCESS.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

def live_claim():
    global LIVE_ANCHOR_BODY
    network_allowed()
    body = api("/issues/comments/" + str(OWNER_ANCHOR))["body"]
    if CLAIM_MARKER not in body or ident(MANIFEST_PATH.read_bytes())["git_blob"] not in body:
        raise RuntimeError("The exact live cohort reservation is no longer active")
    LIVE_ANCHOR_BODY = body


def pinned_json(pin, label):
    if not all(k in pin for k in ("git_blob", "bytes", "sha256")):
        raise RuntimeError(label + ": incomplete immutable pin")
    if pin["git_blob"] not in RECEIPT_CACHE:
        raw = blob(pin["git_blob"])
        checked(raw, pin, label)
        RECEIPT_CACHE[pin["git_blob"]] = (json.loads(raw), raw)
    value, raw = RECEIPT_CACHE[pin["git_blob"]]
    checked(raw, pin, label)
    return value, raw

def file_identity(path):
    count = path.stat().st_size
    sh = hashlib.sha256()
    gh = hashlib.sha1(b"blob " + str(count).encode() + b"\0")
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            sh.update(chunk)
            gh.update(chunk)
    return {"bytes": count, "sha256": sh.hexdigest(), "git_blob": gh.hexdigest()}

def check_file(path, expected, label):
    result = file_identity(path)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and result[key] != expected[key]:
            raise RuntimeError(label + ": file identity mismatch " + key)
    return result

def clean_environment():
    env = dict(os.environ)
    for key in list(env):
        if key == "GITHUB_TOKEN" or key.startswith("ACTIONS_") or key.startswith("INPUT_"):
            env.pop(key, None)
        elif key.startswith("GIT_TRACE") or key in ("GIT_CURL_VERBOSE", "NODE_DEBUG", "RUNNER_DEBUG"):
            env.pop(key, None)
    return env


def install_provider(module, source, obj, source_expected, object_expected, imports, origin):
    si = checked(source, source_expected, module + " source")
    oi = checked(obj, object_expected, module + " object")
    if re.findall(r"^import\s+(\S+)\s*$", source.decode(), re.M) != imports:
        raise RuntimeError("Provider source import mismatch")
    sp, op = module_path(module, ".lean"), module_path(module, ".olean")
    if sp.exists() or op.exists() or module in PROVIDER_PINS:
        raise RuntimeError("Duplicate provider destination")
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(source)
    op.write_bytes(obj)
    PROVIDER_PINS[module] = {"source": si, "object": oi, "imports": imports, "origin": origin}
    INITIAL_PROVIDER_MODULES.add(module)
    return {"module": module, **PROVIDER_PINS[module]}

def assert_provider_integrity():
    for module, pin in PROVIDER_PINS.items():
        check_file(module_path(module, ".lean"), pin["source"], module + " source")
        check_file(module_path(module, ".olean"), pin["object"], module + " object")

def download_exact_donor(donor):
    global API_REQUESTS
    expected = donor["outer_archive"]
    metadata = api("/actions/artifacts/" + str(donor["artifact_id"]))
    if metadata["expired"] or metadata["size_in_bytes"] != expected["bytes"]:
        raise RuntimeError("Original donor unavailable or changed")
    if metadata.get("digest") != "sha256:" + expected["sha256"]:
        raise RuntimeError("Original donor digest mismatch")
    if metadata["workflow_run"]["id"] != donor["run"] or metadata["workflow_run"]["head_sha"] != donor["head"]:
        raise RuntimeError("Original donor run/head mismatch")
    if metadata["name"] != donor["artifact_name"]:
        raise RuntimeError("Original donor name mismatch")
    write_json("donors/" + donor["donor_id"] + ".json", metadata)
    network_allowed()
    if API_REQUESTS >= 750:
        raise RuntimeError("Finite read-only REST budget exhausted")
    API_REQUESTS += 1
    path = "/actions/artifacts/" + str(donor["artifact_id"]) + "/zip"
    context = {"sequence": API_REQUESTS, "method": "GET", "host": "api.github.com",
               "path": path, "stage": CONTROL_STAGE}
    request = urllib.request.Request(API + path, method="GET",
        headers={"Authorization": "Bearer " + TOKEN, "User-Agent": "FFBA-Root361-artifact-only-original-check"})
    location = None
    try:
        with HttpWallDeadline(120):
            urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    except urllib.error.HTTPError as exc:
        if exc.code in (301, 302, 303, 307, 308):
            location = exc.headers.get("Location")
        else:
            observe_http_failure(exc, context)
            raise
    if not location or urllib.parse.urlsplit(location).scheme != "https":
        raise RuntimeError("Missing secure original donor redirect")
    destination = ROOT / ("donor-" + donor["donor_id"] + ".zip")
    download_public(location, destination, expected)
    return destination


def unique_zip_member(archive, suffix, expected, output=None):
    if suffix.startswith("/") or ".." in suffix.split("/"):
        raise RuntimeError("Unsafe immutable archive suffix")
    matches = [i for i in archive.infolist()
               if i.filename == suffix or i.filename.endswith("/" + suffix)]
    if len(matches) != 1:
        raise RuntimeError("Archive member is absent or nonunique: " + suffix)
    item = matches[0]
    mode = (item.external_attr >> 16) & 0o170000
    if item.is_dir() or mode not in (0, 0o100000) or item.file_size != expected["bytes"]:
        raise RuntimeError("Wrong archive member type or size")
    if output is None:
        data = archive.read(item)
        checked(data, expected, "Exact selected archive member")
        return data
    with archive.open(item) as inp, output.open("xb") as out:
        shutil.copyfileobj(inp, out, 1024 * 1024)
    check_file(output, expected, "Exact inner provider archive")
    return output

def identity_fields_match(actual, expected, label):
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected and actual.get(key) != expected[key]:
            raise RuntimeError(label + ": literal identity differs")

def validate_old_audit(reports, names):
    if [r["name"] for r in reports] != names:
        raise RuntimeError("Original receipt ordered audit-name mismatch")
    for report in reports:
        axioms = report.get("axioms", report.get("axioms_in_reported_order"))
        if not isinstance(axioms, list) or not set(axioms) <= set(M["allowed_axioms"]):
            raise RuntimeError("Original receipt audit contains unapproved axioms")

def original_compile_payload(provider, receipt, archive):
    expected_names = {provider["source_member"], provider["object_member"],
                      provider["compile_receipt_member"], provider["compile_stdout_member"],
                      provider["compile_stderr_member"]}
    members = archive.getmembers()
    if len(members) != 5 or {m.name for m in members} != expected_names:
        raise RuntimeError("Original compile package member set differs")
    if any(not m.isfile() or m.name.startswith("/") or ".." in m.name.split("/") for m in members):
        raise RuntimeError("Original compile package contains a nonregular or unsafe member")
    by_name = {m.name: m for m in members}
    def read_member(name, expected=None, maximum=None):
        member = by_name[name]
        if expected is not None and member.size != expected["bytes"]:
            raise RuntimeError("Original compile member size differs: " + name)
        if maximum is not None and member.size > maximum:
            raise RuntimeError("Original compile metadata exceeds its fixed bound")
        handle = archive.extractfile(member)
        if handle is None:
            raise RuntimeError("Original compile member cannot be read")
        with handle:
            data = handle.read(member.size + 1)
        if len(data) != member.size:
            raise RuntimeError("Original compile member length differs")
        if expected is not None:
            checked(data, expected, "Original compile member " + name)
        return data
    source = read_member(provider["source_member"], provider["source"])
    obj = read_member(provider["object_member"], provider["object"])
    captured = json.loads(read_member(provider["compile_receipt_member"], maximum=262144))
    if (captured["schema"] != receipt["schema"] or captured["module"] != provider["module"]
            or captured["status"] != "COMPILE_COLLECTED_AWAITING_CHECKS" or captured["invocations"] != 1
            or captured["source_commit"] != provider["original_head"] or captured["imports"] != provider["imports"]):
        raise RuntimeError("Preserved original compile receipt differs")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(captured[key], expected, "Original compile " + key)
    original = receipt["stages"]["compile"]
    stage = captured["stages"]["compile"]
    for key, value in original.items():
        if stage.get(key) != value:
            raise RuntimeError("Preserved compile-stage field differs: " + key)
    stdout = read_member(provider["compile_stdout_member"], original["stdout_identity"]).decode()
    stderr = read_member(provider["compile_stderr_member"], original["stderr_identity"]).decode()
    if stage.get("stdout") != stdout or stage.get("stderr") != stderr:
        raise RuntimeError("Preserved original compile streams differ")
    audit = audit_output({**original, "stdout": stdout, "stderr": stderr}, provider["exact_ordered_audit_names"])
    if (not audit["passed"] or audit["reports"] != provider["recorded_audit_reports"]
            or captured["inline_axiom_audit"] != audit):
        raise RuntimeError("Preserved original compile audit differs")
    if captured["runtime_integrity_before"] != receipt["runtime_integrity_before"]:
        raise RuntimeError("Preserved original compile runtime differs")
    checked(captured["exact_source_utf8"].encode(), provider["source"], "Original compile source text")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-compile-receipt.json", captured)
    return source, obj


def validate_copied_original_dependency_plan(provider, receipt, original_index):
    accepted = {v["module"]: v for v in PROVIDERS["accepted_pairs"]}
    owned = {v["module"]: (i, v) for i, v in enumerate(PROVIDERS["compiled_proof_providers"], 1)}
    if owned[provider["module"]][0] != original_index:
        raise RuntimeError("Copied original provider ordering differs")
    plan, resolved = [], []
    for module in provider["imports"]:
        if not module.startswith("P196."):
            continue
        if module in accepted:
            dep = accepted[module]
            row = {"kind": "COPIED_EXACT_PROVIDER", "module": module, "source": dep["source"], "object": dep["object"]}
            plan.append(row)
            resolved.append({**row, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
            continue
        index, dep = owned[module]
        if index >= original_index:
            raise RuntimeError("Original selected dependency is not an earlier original PASS")
        previous, _ = pinned_json(dep["receipt"], "Earlier original complete dependency receipt")
        if (previous["status"] != PASS or previous["verification_status"] != PASS
                or previous["invocations"] != 1 or previous["source"] != dep["source"]
                or previous["source_after"] != dep["source"] or previous["object"] != dep["object"]
                or previous["input_manifest"] != provider["original_manifest"]
                or previous["source_commit"] != provider["original_head"]
                or previous["source_catalog_index"] != index - 1
                or previous["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or previous["original_entry"]["commit"] != dep["original_binding_commit"]
                or previous["provider_source_objects_unchanged"] is not True):
            raise RuntimeError("Original selected dependency lacks its exact original same-run PASS")
        row = {"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module, "source": dep["source"],
               "target_index": index, "ordered_audits": dep["exact_ordered_audit_names"],
               "verification_scope": "PUBLIC_THEOREM_AUDITS", "required_status": "REQUIRE_FULL_PASS",
               "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}
        plan.append(row)
        resolved.append({**row, "object": dep["object"],
                         "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                         "original_binding_commit": dep["original_binding_commit"],
                         "final_local_receipt": dep["receipt"], "compile_carrier": previous["compile_carrier"],
                         "final_carrier": previous["final_carrier"]})
    if (receipt["original_entry"]["binding"]["direct_project_dependency_plan"] != plan
            or receipt["original_entry"]["resolved_project_providers_before_entry"] != resolved):
        raise RuntimeError("Original V2 dependency plan/resolved receipt/object/carriers differ")

def validate_copied_continuation_origin(provider, receipt, custody, original_manifest, adopted):
    policy = original_manifest["zero_entry_continuation_policy"]
    entry = receipt["original_entry"]
    binding = entry["binding"]
    old = entry["original_run_authority"]
    if (policy["schema"] != "FFBA_ACTUAL17_FIVE_BLOCKED_FIRST_ENTRY_POLICY_V1"
            or policy["fresh_target_indices"] != [1] or policy["continued_target_indices"] != [2, 3, 4, 5, 6]
            or policy["maximum_continuation_claims_per_source"] != 1 or policy["recursive_continuation"] is not False
            or policy["old_global_file_overwrites"] != 0 or policy["old_run_retry"] is not False
            or receipt["schema"] != "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"
            or receipt["entry_kind"] != "EXACT_ORIGINAL_ZERO_ENTRY_FIRST_COMPILATION"
            or receipt["original_run_id"] != "53040876341" or receipt["original_run_source_native_entries"] != 0
            or receipt["maximum_total_selected_source_native_entries"] != 1 or receipt["recursive_continuation"] is not False
            or entry["schema"] != "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
            or entry["readback_schema"] != "FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_READBACK_V1"
            or entry["original_run_source_invocations"] != 0 or entry["maximum_total_selected_source_native_entries"] != 1
            or entry["recursive_continuation"] is not False or binding["recursive_continuation"] is not False
            or binding["maximum_total_selected_source_native_entries"] != 1):
        raise RuntimeError("Copied continuation-origin provider lost its exact first-entry scope")
    contracts = [v for v in policy["source_contracts"] if v["source"] == provider["source"]]
    if len(contracts) != 1:
        raise RuntimeError("Original continuation source contract is not unique")
    contract = contracts[0]
    evidence = policy["pins"]
    if (old["schema"] != "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1"
            or old["source"] != provider["source"] or old["module"] != provider["module"]
            or old["ordered_audits"] != provider["exact_ordered_audit_names"]
            or old["original_run_id"] != policy["original_run_id"]
            or old["original_job_id"] != policy["original_job_id"] or old["original_head"] != policy["original_head"]
            or old["original_binding_path"] != contract["original_global_path"]
            or old["original_binding_identity"] != contract["original_binding_identity"]
            or old["original_binding_commit"] != contract["original_binding_commit"]
            or old["original_summary_record"] != contract["original_summary_record"]
            or old["original_summary_row"] != contract["original_summary_row"]
            or old["current_dependency_plan"] != contract["current_dependency_plan"]
            or old["current_dependency_plan"] != binding["direct_project_dependency_plan"]
            or old["zero_entry_evidence"] != evidence or custody["original_zero_entry_evidence"] != evidence
            or receipt["original_zero_entry_adoption"] != evidence["adoption"]
            or old["original_native_entries"] != 0 or old["recursive_continuation"] is not False
            or old["original_binding_run_id_preserved_as_string"] is not True
            or old["original_failure_status_preserved"] is not True
            or old["zero_entry_control_flow"] != "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES"):
        raise RuntimeError("Original held zero-entry authority or reviewed literal source contract differs")
    compact = {
        "run_id": policy["original_run_id"], "run_attempt": 1, "head": policy["original_head"],
        "job_id": policy["original_job_id"], "binding_path": old["original_binding_path"],
        "binding_identity": old["original_binding_identity"], "binding_commit": old["original_binding_commit"],
        "binding_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "summary_record": old["original_summary_record"], "evidence": evidence,
        "original_native_entries": 0, "status": "UNENTERED_BLOCKED",
    }
    if (binding["original_run_authority"] != compact
            or adopted["original_run_authority"] != {"binding": old["original_binding_identity"],
                 "commit": old["original_binding_commit"], "run": policy["original_run_id"], "native_entries": 0}
            or binding["original_global_entry_path"] != old["original_binding_path"]
            or binding["continuation_entry_path"] != provider["original_binding_path"]
            or contract["proposed_once_only_continuation_path"] != provider["original_binding_path"]):
        raise RuntimeError("Current copied continuation binding does not retain exact old immutable authority")
    original_binding = old["original_binding"]
    args, response = old["original_create_file_arguments"], old["original_create_file_response"]
    if (set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != "main"
            or args["path"] != old["original_binding_path"]
            or json.loads(args["content"]) != original_binding or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": old["original_binding_commit"]}):
        raise RuntimeError("Preserved old original create-only arguments/result differ")
    checked(args["content"].encode(), old["original_binding_identity"], "Preserved old binding exact bytes")
    old_expected = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": "main", "run_id": policy["original_run_id"], "run_attempt": 1,
        "head": policy["original_head"], "job_id": policy["original_job_id"],
        "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
        "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
        "claim_marker": policy["original_claim_marker"], "module": provider["module"], "source": provider["source"],
        "ordered_audits": provider["exact_ordered_audit_names"], "max_original_compiler_entries": 1,
        "manifest": evidence["original_manifest"], "controller": evidence["original_controller"],
        "source_catalog": evidence["original_source_catalog"], "provider_catalog": evidence["original_provider_catalog"],
        "global_entry_path": old["original_binding_path"], "direct_project_dependency_plan": contract["original_dependency_plan"],
        "root_create_only_file_required": True,
    }
    if (not isinstance(original_binding["run_id"], str)
            or any(original_binding.get(k) != v for k, v in old_expected.items())):
        raise RuntimeError("Preserved old V2 source/run/dependency authority differs")
    commit = old["original_single_added_file_commit"]
    file = commit.get("file", {})
    if (set(commit) != {"sha", "parents", "file"} or commit.get("sha") != old["original_binding_commit"]
            or commit.get("parents") != [contract["original_binding_parent"]]
            or file.get("filename") != old["original_binding_path"]
            or file.get("status") != "added" or file.get("sha") != old["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Preserved old original creation commit differs")
    admission = old["original_owner_admission"]
    matches = [v for v in admission["entries"] if v["source_git_blob"] == provider["source"]["git_blob"]]
    request = {"repository_full_name": REPO, "branch": "main", "path": old["original_binding_path"],
               "content_identity": old["original_binding_identity"], "sha_argument_supplied": False}
    if (admission["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or admission["repository"] != REPO
            or admission["run_id"] != policy["original_run_id"] or admission["run_attempt"] != 1
            or admission["head"] != policy["original_head"] or admission["manifest"] != evidence["original_manifest"]
            or len(matches) != 1 or matches[0]["tool"] != "mcp__codex_apps__github_create_file"
            or matches[0]["request"] != request or matches[0]["response"] != {"commit_sha": old["original_binding_commit"]}
            or matches[0]["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"):
        raise RuntimeError("Preserved old raw Root creation admission differs")
    summary, _ = pinned_json(evidence["terminal_summary"], "Original five zero-entry final summary")
    zero_adoption, _ = pinned_json(evidence["adoption"], "Original zero-entry adoption")
    old_index = contract["original_target_index"] - 1
    row = summary["targets"][old_index]
    if (old["original_summary_record"] != {"container": evidence["terminal_summary"], "json_pointer": "/targets/" + str(old_index),
                                         "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"}
            or row != old["original_summary_row"] or row["source"] != provider["source"] or row["module"] != provider["module"]
            or row["status"] != "UNENTERED_BLOCKED" or row["verification_status"] is not None
            or row["invocations"] != 0 or row["original_entry"] is not None or not row["blocked_by"]
            or any(k in row for k in ("stages", "object", "object_versions", "compile_carrier", "final_carrier"))
            or zero_adoption["all_checks_pass"] is not True):
        raise RuntimeError("Original zero-Popen observation is not the exact complete final-summary row")
    zero_rows = [v for v in zero_adoption["unentered_zero_Popen"] if v["source"] == provider["source"]]
    if (zero_adoption["run"] != int(policy["original_run_id"]) or zero_adoption["job"] != policy["original_job_id"]
            or zero_adoption["attempt"] != 1 or zero_adoption["head"] != policy["original_head"]
            or len(zero_rows) != 1 or zero_rows[0]["module"] != provider["module"]
            or zero_rows[0]["status"] != "UNENTERED_BLOCKED" or zero_rows[0]["compiler_entries"] != 0
            or zero_rows[0]["original_runner_entry"] is not None or zero_rows[0]["blocked_by"] != row["blocked_by"]
            or zero_rows[0]["original_root_binding"] != old["original_binding_identity"]
            or zero_rows[0]["original_creation_commit"] != old["original_binding_commit"]
            or zero_rows[0]["original_global_path"] != old["original_binding_path"]):
        raise RuntimeError("Original zero-entry adoption literal row differs")
    guards = receipt["continuation_authority_revalidations"]
    if set(guards) != {"compile", "official_checker", "imported_audit"}:
        raise RuntimeError("Original continuation lacks all three pre-process authority revalidations")
    for key, guard in guards.items():
        expected = {
            "source": provider["source"], "original_binding": old["original_binding_identity"],
            "original_binding_commit": old["original_binding_commit"], "zero_entry_adoption": evidence["adoption"],
            "continuation_binding": provider["original_binding_identity"], "continuation_commit": provider["original_binding_commit"],
            "runtime": receipt["runtime_integrity_before"], "providers_unchanged": True,
            "local_exclusive_intent_unchanged": True, "current_run_id": provider["original_run_id"],
            "current_head": provider["original_head"], "process_not_created_before_this_guard": True,
        }
        stage_key = "imported_axiom_audit" if key == "imported_audit" else key
        if (any(guard.get(k) != v for k, v in expected.items())
                or guard["native_stage_label"] != receipt["stages"][stage_key]["label"]):
            raise RuntimeError("Original continuation pre-process authority guard differs")

def validate_root_file_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original actual17 copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original six-source Root creation custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original successful terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original distinct Root six-source adoption")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original frozen first-entry manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original current binding bytes")
    entry = receipt["original_entry"]
    continuation = provider["origin_kind"] == "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION"
    if provider["origin_kind"] not in ("FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY", "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION"):
        raise RuntimeError("Unknown copied-provider entry provenance")
    expected_route = {
        "schema": "FFBA_ACTUAL17_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"],
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"],
        "original_entry": entry, "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "root_native_adoption": provider["root_native_adoption"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"], "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False,
    }
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original actual17 source/object/receipt/copy route differs")
    if (original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != "main"
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_selection"]["source_count"] != 6
            or original_manifest["provider_policy"]["total_initial_providers"] != 311):
        raise RuntimeError("Original runtime/controller/copied context differs")
    source_rows = [v for v in original_manifest["source_selection"]["source_order"] if v["source"] == provider["source"]]
    if (len(source_rows) != 1 or source_rows[0]["module"] != provider["module"]
            or source_rows[0]["ordered_audits"] != provider["exact_ordered_audit_names"]
            or source_rows[0]["entry_kind"] != provider["entry_kind"]):
        raise RuntimeError("Original selected source/audit/entry kind differs")
    original_index = source_rows[0]["target_index"]
    path_prefix = ("research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
                   if continuation else GLOBAL_ENTRY_PREFIX)
    path = path_prefix + "/" + provider["source"]["git_blob"] + ".json"
    schema = ("FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1" if continuation
              else "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2")
    expected_binding = {
        "schema": schema, "status": ("ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT" if continuation
                                   else "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"),
        "repository": REPO, "branch": "main", "run_id": provider["original_run_id"],
        "run_attempt": 1, "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": original_manifest["source_catalog"],
        "provider_catalog": original_manifest["provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
    }
    if (binding != entry["binding"] or not isinstance(binding["run_id"], str)
            or any(binding.get(k) != v for k, v in expected_binding.items())
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]):
        raise RuntimeError("Original typed current-run source binding differs")
    if (entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != "main"
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True or receipt["root_current_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != ("ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY" if continuation else "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT")):
        raise RuntimeError("Original local intent or Root-only creation authority differs")
    def captured(result):
        if result.get("isError") is not False:
            raise RuntimeError("Original captured connector operation was not successful")
        value = result["structuredContent"]
        return json.loads(value["content"]) if isinstance(value.get("content"), str) else value
    def completed(result):
        if result.get("status") != "fulfilled":
            raise RuntimeError("Original connector response was not collected")
        return captured(result["value"])
    if (custody["schema"] != "FFBA_ROOT_ACTUAL17_CONTINUATION_ORIGINAL_CREATE_CUSTODY_V1"
            or custody["run"] != int(provider["original_run_id"]) or custody["job"] != provider["original_job_id"]
            or custody["attempt"] != 1 or custody["head"] != provider["original_head"]
            or custody["workflow"] != provider["original_workflow_id"] or custody["manifest"] != provider["original_manifest"]
            or custody["controller"] != provider["original_controller"]
            or custody["all_six_single_added_files_verified"] is not True
            or custody["original_global_files_unmodified"] is not True
            or custody["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original six-source Root custody differs")
    matches = [v for v in custody["original_create_file_records"] if v["source"] == provider["source"]["git_blob"]]
    if len(matches) != 1:
        raise RuntimeError("Original current source creation record is not unique")
    item = matches[0]
    args, response = item["original_create_file_arguments"], item["original_create_file_response"]
    if (item["index"] != original_index or item["path"] != path or item["identity"] != provider["original_binding_identity"]
            or item["creation_commit"] != provider["original_binding_commit"]
            or item["status"] != "ORIGINAL_CREATE_ONLY_CUSTODY_VERIFIED"
            or item["expected_binding"] != binding
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != "main" or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}):
        raise RuntimeError("Original create-only arguments/result/full binding bytes differ")
    readbacks = item["original_readbacks"]
    if len(readbacks) != 2 or completed(readbacks[1]) != binding:
        raise RuntimeError("Original complete binding readback differs")
    commit = completed(readbacks[0])
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original current creation commit is not the sole added immutable binding")
    typed = [v for v in custody["independent_typed_bindings"] if v["identity"] == provider["original_binding_identity"]]
    if (len(typed) != 1 or typed[0]["index"] != original_index or typed[0]["source"] != provider["source"]["git_blob"]
            or typed[0]["path"] != path or typed[0]["data"] != binding or typed[0]["full_text"].encode() != binding_raw):
        raise RuntimeError("Original independently reconstructed typed binding differs")
    block = custody["raw_owner_admission"]
    if (block["schema"] != "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1" or block["repository"] != REPO
            or not isinstance(block["run_id"], str) or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"]
            or block["zero_entry_adoption"] != original_manifest["zero_entry_continuation_policy"]["pins"]["adoption"]):
        raise RuntimeError("Original raw actual17 admission differs")
    admitted = [v for v in block["entries"] if v["source_git_blob"] == provider["source"]["git_blob"]]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": "main", "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (len(admitted) != 1 or admitted[0] != authority["original_connector_record"]
            or admitted[0]["tool"] != "mcp__codex_apps__github_create_file" or admitted[0]["request"] != expected_request
            or admitted[0]["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted[0]["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"] or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_CURRENT_FIRST_ENTRY_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original raw admission does not retain create-only authority")
    owner = captured(custody["owner_readback_response"])
    begin = "<!-- FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"
    body = owner["body"]
    if (owner["id"] != 8211901373 or body != custody["owner_body"]
            or body.count(begin) != 1 or body.count(end) != 1):
        raise RuntimeError("Original raw admission owner readback differs")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original raw admission JSON differs")
    pre_run = captured(custody["raw_stage_responses"][0])
    pre_jobs = captured(custody["raw_stage_responses"][1])["jobs"]
    pre_artifacts = captured(custody["raw_stage_responses"][2])["artifacts"]
    gate = custody["qualified_metadata_stage_gate"]
    if (pre_run != gate["run"] or len(pre_jobs) != 1 or pre_jobs[0] != gate["job"]
            or pre_run["id"] != int(provider["original_run_id"]) or pre_run["run_attempt"] != 1
            or pre_run["head_sha"] != provider["original_head"] or pre_run["status"] != "in_progress"
            or pre_run["workflow_id"] != provider["original_workflow_id"] or pre_run["path"] != binding["workflow_path"]
            or pre_jobs[0]["id"] != provider["original_job_id"] or pre_jobs[0]["name"] != binding["job_name"]
            or pre_jobs[0]["status"] != "in_progress" or gate["full_typed_equal"] is not True):
        raise RuntimeError("Original pre-entry run/job metadata differs")
    if terminal["schema"] != "FFBA_ORIGINAL_TERMINAL_METADATA_V1" or terminal["run"] != int(provider["original_run_id"]):
        raise RuntimeError("Original terminal metadata schema or run differs")
    run = completed(terminal["raw"][0])
    jobs_doc = completed(terminal["raw"][1])
    artifacts_doc = completed(terminal["raw"][2])
    if terminal["parsed"] != {"run": run, "jobs": jobs_doc, "artifacts": artifacts_doc}:
        raise RuntimeError("Original terminal parsed metadata differs from its original responses")
    jobs, artifacts = jobs_doc["jobs"], artifacts_doc["artifacts"]
    if (run["id"] != int(provider["original_run_id"]) or run["head_sha"] != provider["original_head"]
            or run["run_attempt"] != 1 or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != "main" or run["status"] != "completed" or run["conclusion"] != "success"
            or len(jobs) != 1 or jobs[0]["id"] != provider["original_job_id"]
            or jobs[0]["run_id"] != int(provider["original_run_id"]) or jobs[0]["name"] != binding["job_name"]
            or jobs[0]["status"] != "completed" or jobs[0]["conclusion"] != "success"):
        raise RuntimeError("Original successful run/sole job differs")
    for gate_key, binding_key, suffix in (("probe", "probe_artifact", "audit-probe"),
                                           ("context", "initial_context_artifact", "initial-context-metadata")):
        marker = gate[gate_key]
        found_pre = [v for v in pre_artifacts if v["id"] == binding[binding_key]]
        found = [v for v in artifacts if v["id"] == binding[binding_key]]
        if (len(found_pre) != 1 or found_pre[0] != marker or len(found) != 1 or found[0] != marker
                or marker["name"] != "ffba-actual-seventeen-zero-entry-continuation-" + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original probe/context stage witness differs")
    if (adoption["schema"] != "FFBA_ROOT_ACTUAL17_CONTINUATION_ORIGINAL_TERMINAL_ADOPTION_V1"
            or adoption["status"] != "ALL_SIX_ORIGINAL_SOURCES_ACCEPTED_COMPILE_KERNEL_IMPORTED_AXIOMS"
            or adoption["run"] != int(provider["original_run_id"]) or adoption["job"] != provider["original_job_id"]
            or adoption["head"] != provider["original_head"] or adoption["attempt"] != 1
            or adoption["workflow"] != provider["original_workflow_id"] or adoption["all_checks_pass"] is not True
            or adoption["source_entries_each"] != 1 or adoption["original_source_compiler_entries"] != 6
            or adoption["verified_audits"] != 13 or adoption["accepted_provider_replays"] != 0
            or adoption["transport_recovery"]["same_original_log_successful_reads"] != 2
            or adoption["transport_recovery"]["native_replays"] != 0):
        raise RuntimeError("Original six-source adoption or explicit log-recovery qualification differs")
    adopted = [v for v in adoption["accepted_targets"] if v["source"] == provider["source"]]
    if (len(adopted) != 1 or adopted[0]["index"] != original_index
            or adopted[0]["module"] != provider["module"] or adopted[0]["object"] != provider["object"]
            or adopted[0]["receipt"] != provider["receipt"] or adopted[0]["verification_status"] != PASS
            or adopted[0]["ordered_audits"] != provider["exact_ordered_audit_names"]
            or adopted[0]["current_binding"] != provider["original_binding_identity"]
            or adopted[0]["current_binding_commit"] != provider["original_binding_commit"]
            or adopted[0]["current_binding_path"] != path):
        raise RuntimeError("Original adopted source/object/current authority differs")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        matches = [v for v in artifacts if v["id"] == carrier["artifact_id"]]
        if len(matches) != 1:
            raise RuntimeError("Original successful carrier metadata is not unique")
        artifact = matches[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or carrier["run"] != provider["original_run_id"] or carrier["head"] != provider["original_head"]
                or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original successful immutable carrier metadata differs")
    validate_copied_original_dependency_plan(provider, receipt, original_index)
    if continuation:
        validate_copied_continuation_origin(provider, receipt, custody, original_manifest, adopted[0])
    elif (receipt["entry_kind"] != "FRESH_MEASURED_SUCCESSOR_FIRST_COMPILATION"
            or receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))
            or original_index != 1):
        raise RuntimeError("The sole original fresh V2 provider has a different entry provenance")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"] or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"] or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original derived runtime view differs from the exact original receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]

def validate_repair3_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original repair03 copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original repair03 create_file custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original repair03 terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original repair03 three-PASS adoption")
    owner, _ = pinned_json(provider["original_owner_response"], "Original repair03 full owner response")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original repair03 frozen manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original repair03 binding bytes")
    entry = receipt["original_entry"]
    original_index = provider["original_source_index"]
    if (provider["origin_kind"] != "FRESH_REPAIR3_V2_ROOT_FILE_ORIGINAL_ENTRY"
            or original_index != 1 or type(original_index) is not int):
        raise RuntimeError("Only the original repair03 a374 parent1 copy provenance is permitted")
    expected_route = {
        "schema": "FFBA_REPAIR03_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"], "original_source_index": original_index,
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"], "original_entry": entry,
        "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "original_owner_response": provider["original_owner_response"],
        "root_native_adoption": provider["root_native_adoption"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"],
        "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False,
        "original_overall_run_conclusion": "success", "original_log_endpoint_reads": 1}
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original repair03 source/object/receipt/copy route differs")
    if (provider["original_run_id"] != "53063955125" or provider["original_job_id"] != 164315368272
            or provider["original_workflow_id"] != 476224889
            or provider["original_head"] != "77dc6af9403efff54cd6492041c9aa28bb5563c3"
            or original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_selection"]["source_count"] != 3
            or original_manifest["source_selection"]["inline_audit_vector"] != [3, 2, 1]
            or original_manifest["provider_policy"]["total_initial_providers"] != 317
            or original_manifest["provider_catalog"] != {
                "bytes": 384092,
                "sha256": "2ff211753efd7e62df5a565628e68ad93cf6d464e20a55e155a3c45926be1724",
                "git_blob": "2ca91368ea4c880964e11b9ec665088719ea9989"
            }):
        raise RuntimeError("Original repair03 runtime/controller/copied317 context differs")
    rows = original_manifest["source_selection"]["source_order"]
    if (len(rows) != 3 or [v["target_index"] for v in rows] != [1, 2, 3]
            or [v["source"]["git_blob"] for v in rows] != [
                "a374e33c8388147f47f32129a546e54163b4c873",
                "3dbe89ab07367ea3c55847ff4ea8734701437a5d",
                "80fbbf89fed554fe03c393066c3ccd897e66b9bf"]
            or original_manifest["source_selection"]["selected_target_dependencies"] != [{
                "consumer_target": 3, "provider_target": 1, "module": rows[0]["module"],
                "source": rows[0]["source"], "required_status": "REQUIRE_FULL_PASS"}]):
        raise RuntimeError("Original repair03 exact selected dependency3<-1 differs")
    selected = rows[original_index - 1]
    if (selected["source"] != provider["source"] or selected["module"] != provider["module"]
            or selected["ordered_audits"] != provider["exact_ordered_audit_names"]
            or selected["imports"] != provider["imports"]
            or selected["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"):
        raise RuntimeError("Original fresh repair03 source/audits/imports/entry kind differs")
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"],
        "run_attempt": 1, "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": original_manifest["source_catalog"],
        "provider_catalog": original_manifest["provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True}
    if (binding != entry["binding"] or type(binding["run_id"]) is not str
            or any(binding.get(k) != v for k, v in expected_binding.items())
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Original repair03 typed binding or first local intent differs")
    if (custody["schema"] != "FFBA_ROOT361_FRESH3_ORIGINAL_CREATE_FILE_CUSTODY_V1"
            or type(custody["original_run"]) is not str or custody["original_run"] != provider["original_run_id"]
            or custody["original_head"] != provider["original_head"]
            or custody["manifest"] != provider["original_manifest"]
            or custody["controller"] != provider["original_controller"]
            or custody["activation"]["commit"] != provider["original_head"]
            or len(custody["original_create_file_successes"]) != 3
            or custody["full_original_owner_response"] != provider["original_owner_response"]):
        raise RuntimeError("Original repair03 complete creation custody differs")
    item = custody["original_create_file_successes"][original_index - 1]
    args, response = item["request"], item["original_response"]
    if (item["index"] != original_index or item["source_git_blob"] != provider["source"]["git_blob"]
            or item["binding_identity"] != provider["original_binding_identity"]
            or item["binding"] != binding or item["binding_raw"].encode() != binding_raw
            or item["full_binding_readback"] is not True
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or item["original_success_commit_sha"] != provider["original_binding_commit"]):
        raise RuntimeError("Original repair03 actual create-only request/success/full bytes differ")
    verified = item["later_immutable_commit_verification"]
    commit = verified["data"]
    if json.loads(verified["raw"]) != commit:
        raise RuntimeError("Later immutable commit capture differs from its full original response")
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original repair03 creation is not the exact sole added source file")
    block = custody["raw_admission"]
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"] or len(block["entries"]) != 3):
        raise RuntimeError("Original repair03 raw string-run admission differs")
    admitted = block["entries"][original_index - 1]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted["source_git_blob"] != provider["source"]["git_blob"]
            or admitted != authority["original_connector_record"]
            or admitted["tool"] != "mcp__codex_apps__github_create_file" or admitted["request"] != expected_request
            or admitted["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original repair03 admission lacks its actual create-only success authority")
    body = owner["body"]
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    if (owner["id"] != 8211901373 or body != custody["full_original_owner_body"]
            or body.count(begin) != 1 or body.count(end) != 1):
        raise RuntimeError("Original repair03 full owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original repair03 owner raw admission JSON differs")
    gate = custody["actual_metadata"]
    pre_run, pre_job = gate["run"], gate["job"]
    if (pre_run["id"] != int(provider["original_run_id"]) or pre_run["run_attempt"] != 1
            or pre_run["head_sha"] != provider["original_head"] or pre_run["status"] != "in_progress"
            or pre_run["workflow_id"] != provider["original_workflow_id"] or pre_run["path"] != binding["workflow_path"]
            or pre_job["id"] != provider["original_job_id"] or pre_job["run_id"] != int(provider["original_run_id"])
            or pre_job["name"] != binding["job_name"] or pre_job["status"] != "in_progress"):
        raise RuntimeError("Original repair03 pre-entry run/job metadata differs")
    if terminal["schema"] != "P196_ROOT_ORIGINAL_NATIVE_TERMINAL_METADATA_V1":
        raise RuntimeError("Original repair03 terminal metadata schema differs")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    if (type(run["id"]) is not int or run["id"] != int(provider["original_run_id"])
            or run["head_sha"] != provider["original_head"] or run["run_attempt"] != 1
            or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != BRANCH or run["status"] != "completed" or run["conclusion"] != "success"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != provider["original_job_id"]
            or jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
            or jobs["jobs"][0]["name"] != binding["job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "success"):
        raise RuntimeError("Original repair03 successful run/sole job qualification differs")
    for gate_key, binding_key, suffix in (("probe", "probe_artifact", "audit-probe"),
                                         ("context", "initial_context_artifact", "initial-context-metadata")):
        marker = gate[gate_key]
        found = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if (len(found) != 1 or found[0] != marker
                or marker["name"] != "ffba-future-ten-three-source-repair03-artifact-only-" + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original repair03 probe/context stage witness differs")
    if (adoption["schema"] != "P196_ROOT_ORIGINAL_NATIVE_ADOPTION_V1"
            or adoption["status"] != "ADOPTED_THREE_COMPILE_KERNEL_IMPORTED_AXIOM_PASSES"
            or type(adoption["original_run"]) is not int or adoption["original_run"] != int(provider["original_run_id"])
            or adoption["original_job"] != provider["original_job_id"] or adoption["attempt"] != 1
            or adoption["original_head"] != provider["original_head"]
            or adoption["frozen_manifest"] != provider["original_manifest"]
            or adoption["controller"] != provider["original_controller"]
            or adoption["original_creation_custody"] != provider["root_creation_custody"]
            or adoption["original_owner_response"] != provider["original_owner_response"]
            or adoption["terminal_metadata"] != provider["original_terminal_metadata"]
            or adoption["verification"]["checks"] != 88 or adoption["verification"]["failures"] != 0
            or len(adoption["verification"]["comparisons"]) != 88
            or not all(c["pass"] is True for c in adoption["verification"]["comparisons"])
            or [v["index"] for v in adoption["accepted"]] != [1, 2, 3]
            or any(v["status"] != PASS or v["invocations"] != 1 for v in adoption["accepted"])):
        raise RuntimeError("Original repair03 exact three-PASS Root adoption differs")
    adopted = adoption["accepted"][original_index - 1]
    if (adopted["module"] != provider["module"] or adopted["source"] != provider["source"]
            or adopted["object"] != provider["object"] or adopted["receipt"] != provider["receipt"]
            or adopted["audited_theorems"] != provider["exact_ordered_audit_names"]
            or adopted["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]
            or adopted["original_entry"] != entry or adopted["compile_carrier"] != receipt["compile_carrier"]
            or adopted["final_carrier"] != receipt["final_carrier"]):
        raise RuntimeError("Original adopted repair03 module/object/current authority differs")
    for name, stage in receipt["stages"].items():
        compact = {k: stage[k] for k in ("argv", "cwd", "pid", "exit_code", "wall_timeout", "elapsed_seconds")}
        compact.update(stdout=stage["stdout_identity"], stderr=stage["stderr_identity"])
        if adopted["stages"][name] != compact:
            raise RuntimeError("Original repair03 adopted complete stage/stream identities differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [v for v in artifacts["artifacts"] if v["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original repair03 module carrier metadata is not unique")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original repair03 immutable carrier metadata differs")
    old_context, _ = pinned_json(original_manifest["provider_catalog"], "Original repair03 copied317 context")
    copied = {p["module"]: p for p in old_context["accepted_pairs"] + old_context["compiled_proof_providers"]}
    if len(copied) != 317:
        raise RuntimeError("Original repair03 copied context cardinality differs")
    plan, resolved = [], []
    for module in provider["imports"]:
        if not module.startswith("P196."):
            continue
        if module in copied:
            dep = copied[module]
            row = {"kind": "COPIED_EXACT_PROVIDER", "module": module, "source": dep["source"], "object": dep["object"]}
            plan.append(row)
            resolved.append({**row, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
            continue
        parents = [p for p in PROVIDERS["compiled_proof_providers"]
                   if p["module"] == module and p["source"] == rows[0]["source"]]
        if original_index != 3 or len(parents) != 1:
            raise RuntimeError("Only original repair03 target3 may resolve original target1")
        dep = parents[0]
        previous, _ = pinned_json(dep["receipt"], "Original repair03 parent1 final complete receipt")
        if (dep["original_source_index"] != 1 or dep["original_run_id"] != provider["original_run_id"]
                or previous["status"] != PASS or previous["verification_status"] != PASS
                or previous["invocations"] != 1 or previous["source"] != dep["source"]
                or previous["source_after"] != dep["source"] or previous["object"] != dep["object"]
                or previous["input_manifest"] != provider["original_manifest"]
                or previous["source_commit"] != provider["original_head"] or previous["source_catalog_index"] != 0
                or previous["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or previous["original_entry"]["commit"] != dep["original_binding_commit"]
                or previous["provider_source_objects_unchanged"] is not True):
            raise RuntimeError("Original repair03 child lacks its original same-run parent FULL PASS")
        row = {"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module, "source": dep["source"],
               "target_index": 1, "ordered_audits": dep["exact_ordered_audit_names"],
               "verification_scope": "PUBLIC_THEOREM_AUDITS", "required_status": "REQUIRE_FULL_PASS",
               "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}
        plan.append(row)
        resolved.append({**row, "object": dep["object"],
                         "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                         "original_binding_commit": dep["original_binding_commit"], "final_local_receipt": dep["receipt"],
                         "compile_carrier": previous["compile_carrier"], "final_carrier": previous["final_carrier"]})
    if (binding["direct_project_dependency_plan"] != plan
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or receipt["source_catalog_index"] != original_index - 1
            or receipt["source_catalog"] != original_manifest["source_catalog"]):
        raise RuntimeError("Original repair03 V2 copied/selected-parent receipt/object resolution differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original repair03 imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"] or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"] or runtime["before"] != adoption["runtime"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original repair03 runtime view differs from its complete original receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_next5_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original NEXT5 copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original NEXT5 create_file custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original NEXT5 terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original NEXT5 four-PASS one-rejection adoption")
    owner, _ = pinned_json(provider["original_owner_response"], "Original NEXT5 full owner response")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original NEXT5 frozen manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original NEXT5 binding bytes")
    entry = receipt["original_entry"]
    original_index = provider["original_source_index"]
    if (provider["origin_kind"] != "FRESH_NEXT5_V2_ROOT_FILE_ORIGINAL_ENTRY"
            or original_index != 1 or type(original_index) is not int):
        raise RuntimeError("Only original NEXT5 target1 f493 copy provenance is permitted")
    expected_route = {
        "schema": "FFBA_NEXT5_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"], "original_source_index": original_index,
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"], "original_entry": entry,
        "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "original_owner_response": provider["original_owner_response"],
        "original_owner_body": provider["original_owner_body"],
        "root_native_adoption": provider["root_native_adoption"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"],
        "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False,
        "original_overall_run_conclusion": "failure", "original_log_endpoint_reads": 1}
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original NEXT5 source/object/receipt/copy route differs")
    if (provider["original_run_id"] != "53075583661" or provider["original_job_id"] != 164353062513
            or provider["original_workflow_id"] != 476284952
            or provider["original_head"] != "0d296f992dea031707268036c49adabc527b2d78"
            or original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_selection"]["source_count"] != 5
            or original_manifest["source_selection"]["inline_audit_vector"] != [2, 2, 1, 2, 1]
            or original_manifest["provider_policy"]["total_initial_providers"] != 318
            or original_manifest["provider_catalog"] != {"bytes": 393691, "git_blob": "611ca8b5bef62653cb1c7efcc20f8d21415b89f6",
                 "sha256": "c1be26b77c55685ff7469195038ac5c65d990b6da9d384bab91a58f00667e147"}):
        raise RuntimeError("Original NEXT5 runtime/controller/copied318 context differs")
    rows = original_manifest["source_selection"]["source_order"]
    if (len(rows) != 5 or [v["target_index"] for v in rows] != [1, 2, 3, 4, 5]
            or [v["source"]["git_blob"] for v in rows] != [
                "f493f640ff10c43a87e3fde5edd769f46df2f35c",
                "896b0be0900cd9a17aa0764c73b23d8c14a330e0",
                "b242d60be936dd26116f250e40fdfb49a1bcb58b",
                "782e258924b989674cfe9332626598c2c1c4a127",
                "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b"]
            or original_manifest["source_selection"]["selected_target_dependencies"] != [{
                "consumer_target": 2, "provider_target": 1, "module": rows[0]["module"],
                "source": rows[0]["source"], "required_status": "REQUIRE_FULL_PASS"}]):
        raise RuntimeError("Original NEXT5 exact selected dependency2<-1 differs")
    selected = rows[original_index - 1]
    if (selected["source"] != provider["source"] or selected["module"] != provider["module"]
            or selected["ordered_audits"] != provider["exact_ordered_audit_names"]
            or selected["imports"] != provider["imports"]
            or selected["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"):
        raise RuntimeError("Original fresh NEXT5 source/audits/imports/entry kind differs")
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"],
        "run_attempt": 1, "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": original_manifest["source_catalog"],
        "provider_catalog": original_manifest["provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True}
    if (binding != entry["binding"] or type(binding["run_id"]) is not str
            or any(binding.get(k) != v for k, v in expected_binding.items())
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Original NEXT5 typed binding or first local intent differs")
    if (custody["schema"] != "P196_FRESH5_ORIGINAL_CREATE_FILE_CUSTODY_V1"
            or custody["activation"]["head"] != provider["original_head"]
            or custody["activation"]["data"]["manifest"] != provider["original_manifest"]
            or custody["activation"]["data"]["controller"] != provider["original_controller"]
            or len(custody["successes"]) != 5 or len(custody["verified_commits"]) != 5
            or custody["original_owner_full_response"] != provider["original_owner_response"]
            or custody["original_owner_full_body"] != provider["original_owner_body"]):
        raise RuntimeError("Original NEXT5 complete creation custody differs")
    item = custody["successes"][original_index - 1]
    args, response = item["request"], item["response"]
    if (item["index"] != original_index or item["source"] != provider["source"]["git_blob"]
            or item["binding_identity"] != provider["original_binding_identity"]
            or item["binding_path"] != path or item["commit"] != provider["original_binding_commit"]
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}):
        raise RuntimeError("Original NEXT5 actual create-only request/success/full bytes differ")
    verified = custody["verified_commits"][original_index - 1]
    commit = verified["data"]
    if (verified["index"] != original_index or verified["response"].get("isError") is not False
            or json.loads(verified["response"]["structuredContent"]["content"]) != commit):
        raise RuntimeError("Original immutable creation commit capture differs from its full response")
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original NEXT5 creation is not the exact sole added source file")
    block = custody["admission"]
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"] or len(block["entries"]) != 5):
        raise RuntimeError("Original NEXT5 raw string-run admission differs")
    admitted = block["entries"][original_index - 1]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted["source_git_blob"] != provider["source"]["git_blob"]
            or admitted != authority["original_connector_record"]
            or admitted["tool"] != "mcp__codex_apps__github_create_file" or admitted["request"] != expected_request
            or admitted["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original NEXT5 admission lacks its actual create-only success authority")
    if owner.get("isError") is not False:
        raise RuntimeError("Original NEXT5 full owner response is an error")
    owner = json.loads(owner["structuredContent"]["content"])
    body = owner["body"]
    checked(body.encode(), provider["original_owner_body"], "Original NEXT5 full owner body")
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    if (owner["id"] != 8211901373 or provider["original_owner_body"] != custody["original_owner_full_body"]
            or body.count(begin) != 1 or body.count(end) != 1):
        raise RuntimeError("Original NEXT5 full owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original NEXT5 owner raw admission JSON differs")
    gate = custody["actual_metadata"]
    if (type(gate["run_id"]) is not str or gate["run_id"] != provider["original_run_id"]
            or gate["head"] != provider["original_head"] or gate["workflow_id"] != provider["original_workflow_id"]
            or gate["job_id"] != provider["original_job_id"]
            or gate["probe_artifact"] != binding["probe_artifact"]
            or gate["initial_context_artifact"] != binding["initial_context_artifact"]):
        raise RuntimeError("Original NEXT5 recorded pre-entry identifiers differ")
    if (terminal["schema"] != "P196_ORIGINAL_TERMINAL_METADATA_V1"
            or terminal["original_log_endpoint_reads"] != 1):
        raise RuntimeError("Original NEXT5 terminal metadata schema or endpoint-read count differs")
    for key in ("run", "jobs", "artifacts"):
        captured = terminal[key]
        if (captured["response"].get("isError") is not False
                or json.loads(captured["response"]["structuredContent"]["content"]) != captured["data"]):
            raise RuntimeError("Original NEXT5 full terminal metadata response differs")
    run, jobs, artifacts = terminal["run"]["data"], terminal["jobs"]["data"], terminal["artifacts"]["data"]
    if (type(run["id"]) is not int or run["id"] != int(provider["original_run_id"])
            or run["head_sha"] != provider["original_head"] or run["run_attempt"] != 1
            or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != BRANCH or run["status"] != "completed" or run["conclusion"] != "failure"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != provider["original_job_id"]
            or jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
            or jobs["jobs"][0]["name"] != binding["job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"):
        raise RuntimeError("Original NEXT5 completed run/sole job qualification differs")
    for binding_key, suffix in (("probe_artifact", "audit-probe"),
                                ("initial_context_artifact", "initial-context-metadata")):
        found = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if len(found) != 1:
            raise RuntimeError("Original NEXT5 stage witness metadata is not unique")
        marker = found[0]
        if (marker["name"] != "ffba-future-rows-nine-image-carry-five-source-artifact-only-" + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original NEXT5 probe/context stage witness differs")
    if (adoption["schema"] != "P196_ROOT_NEXT5_ORIGINAL_NATIVE_ADOPTION_V1"
            or adoption["status"] != "FOUR_ACCEPTED_ONE_MEASURED_REJECTION"
            or type(adoption["run"]) is not str or adoption["run"] != provider["original_run_id"]
            or adoption["job"] != provider["original_job_id"] or adoption["attempt"] != 1
            or adoption["head"] != provider["original_head"] or adoption["workflow"] != provider["original_workflow_id"]
            or adoption["manifest"] != provider["original_manifest"]
            or adoption["creation_custody"] != provider["root_creation_custody"]
            or adoption["original_owner_full_response"] != provider["original_owner_response"]
            or adoption["original_owner_full_body"] != provider["original_owner_body"]
            or adoption["terminal_metadata"] != provider["original_terminal_metadata"]
            or len(adoption["checks"]) != 184 or not all(c["pass"] is True for c in adoption["checks"])
            or adoption["findings"] != [] or adoption["original_log_endpoint_reads"] != 1
            or [v["index"] for v in adoption["accepted_targets"]] != [1, 3, 4, 5]
            or [v["index"] for v in adoption["rejected_targets"]] != [2]
            or any(v["status"] != PASS for v in adoption["accepted_targets"])
            or adoption["rejected_targets"][0]["status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED"):
        raise RuntimeError("Original NEXT5 exact four-PASS one-rejection Root adoption differs")
    adopted = adoption["accepted_targets"][0]
    if (adopted["module"] != provider["module"] or adopted["source"] != provider["source"]
            or adopted["object"] != provider["object"] or adopted["receipt"] != provider["receipt"]
            or adopted["ordered_audits"] != provider["exact_ordered_audit_names"]
            or adopted["original_binding"] != provider["original_binding_identity"]
            or adopted["original_creation_commit"] != provider["original_binding_commit"]
            or adopted["compile_carrier"] != receipt["compile_carrier"]
            or adopted["final_carrier"] != receipt["final_carrier"]):
        raise RuntimeError("Original adopted NEXT5 module/object/current authority differs")
    for name, stage in receipt["stages"].items():
        compact = {k: stage[k] for k in ("exit_code", "wall_timeout", "elapsed_seconds")}
        compact.update(stdout=stage["stdout_identity"], stderr=stage["stderr_identity"])
        if adopted["stages"][name] != compact:
            raise RuntimeError("Original NEXT5 adopted complete stage/stream identities differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [v for v in artifacts["artifacts"] if v["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original NEXT5 module carrier metadata is not unique")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original NEXT5 immutable carrier metadata differs")
    old_context, _ = pinned_json(original_manifest["provider_catalog"], "Original NEXT5 copied318 context")
    copied = {p["module"]: p for p in old_context["accepted_pairs"] + old_context["compiled_proof_providers"]}
    if (len(copied) != 318 or provider["imports"] != [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyNineSeventyFiveCollar"]):
        raise RuntimeError("Original NEXT5 copied context cardinality or sole direct parent differs")
    plan, resolved = [], []
    for module in provider["imports"]:
        if module not in copied:
            raise RuntimeError("Original NEXT5 f493 requires an already-copied exact original parent")
        dep = copied[module]
        current = [p for p in PROVIDERS["compiled_proof_providers"] if p["module"] == module]
        if (len(current) != 1 or current[0] != dep
                or dep["source"]["git_blob"] != "a374e33c8388147f47f32129a546e54163b4c873"
                or dep["object"]["git_blob"] != "1f17022dc01b9f52af5ae2defe51a34e691aa91c"):
            raise RuntimeError("Original NEXT5 copied a374 source/object authority differs")
        row = {"kind": "COPIED_EXACT_PROVIDER", "module": module, "source": dep["source"], "object": dep["object"]}
        plan.append(row)
        resolved.append({**row, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
    if (binding["direct_project_dependency_plan"] != plan
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or receipt["source_catalog_index"] != 0
            or receipt["source_catalog"] != original_manifest["source_catalog"]):
        raise RuntimeError("Original NEXT5 V2 exact copied-parent receipt/object resolution differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original NEXT5 imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"] or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original NEXT5 runtime view differs from its complete original receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_nine_eleven_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original NINE_ELEVEN copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original NINE_ELEVEN create_file custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original NINE_ELEVEN terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original NINE_ELEVEN four-PASS one-rejection adoption")
    owner, _ = pinned_json(provider["original_owner_response"], "Original NINE_ELEVEN full owner response")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original NINE_ELEVEN frozen manifest")
    original_catalog, _ = pinned_json(original_manifest["source_catalog"], "Original nine-eleven complete source catalog")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original NINE_ELEVEN binding bytes")
    entry = receipt["original_entry"]
    original_index = provider["original_source_index"]
    if (provider["origin_kind"] != "FRESH_NINE_ELEVEN_V2_ROOT_FILE_ORIGINAL_ENTRY"
            or type(original_index) is not int or original_index not in (2, 3, 4, 5)):
        raise RuntimeError("Only original nine-eleven targets2..5 complete PASS copy provenance is permitted")
    expected_route = {
        "schema": "FFBA_NINE_ELEVEN_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"], "original_source_index": original_index,
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"], "original_entry": entry,
        "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "original_owner_response": provider["original_owner_response"],
        "original_owner_body": provider["original_owner_body"],
        "root_native_adoption": provider["root_native_adoption"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"],
        "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False,
        "original_overall_run_conclusion": "failure", "original_log_endpoint_reads": 1}
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original NINE_ELEVEN source/object/receipt/copy route differs")
    if (provider["original_run_id"] != "53087329826" or provider["original_job_id"] != 164390634093
            or provider["original_workflow_id"] != 476350080
            or provider["original_head"] != "62d4e2375c244df3f9273709504044228ab376fb"
            or original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_selection"]["source_count"] != 5
            or original_manifest["source_selection"]["inline_audit_vector"] != [1, 1, 1, 3, 2]
            or original_manifest["provider_policy"]["total_initial_providers"] != 319
            or original_manifest["provider_catalog"] != {"bytes": 403925, "git_blob": "430bfa6ad75de562b41964aac3a75e6d82836af6",
                 "sha256": "590e82ee3445c82ed25971a28c2e7f1a91154a85eaaf7a9aafbd74e2b1aebb68"}):
        raise RuntimeError("Original NINE_ELEVEN runtime/controller/copied319 context differs")
    rows = original_catalog["sources"]
    if (original_manifest["source_catalog"] != {
                "bytes": 106515, "git_blob": "2192b010ea0a9c437faa5dad4dcc2c09c6d07cdb",
                "sha256": "0bde813f134eccc4a017488b680297c07057829c3fc3e023f3f0ac335f32ce6c"}
            or original_catalog["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"
            or original_catalog["source_count"] != 5 or original_catalog["audit_vector"] != [1, 1, 1, 3, 2]
            or original_catalog["selected_target_dependencies"] != []
            or len(rows) != 5 or [v["full_topological_sequence"] for v in rows] != [1, 2, 3, 4, 5]
            or original_manifest["source_selection"]["source_order"] != [v["source_identity"] for v in rows]
            or [v["source_identity"]["git_blob"] for v in rows] != [
                "3667aec4de29253410bc98892ee6e2a26e7dd7e7",
                "eb39640d04a0918135fbc1d82389f1fba92dd109",
                "f6f0e25e69a4c00faef20b25cbc2997270bf0a37",
                "89e95cff67fb524738997c174733d2666ea25b79",
                "0eb4271719492802d0a05c5959af91a69dd622fb"]
            or original_manifest["source_selection"]["selected_target_dependencies"] != []):
        raise RuntimeError("Original nine-eleven exact independent five-source selection differs")
    selected = rows[original_index - 1]
    if (selected["source_identity"] != provider["source"] or selected["module"] != provider["module"]
            or selected["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
            or selected["imports"] != provider["imports"]
            or selected["native_entries_at_preparation"] != 0 or selected["original_catalog_sequence"] is not None
            or selected["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or selected["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"):
        raise RuntimeError("Original fresh NINE_ELEVEN source/audits/imports/entry kind differs")
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"],
        "run_attempt": 1, "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": original_manifest["source_catalog"],
        "provider_catalog": original_manifest["provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True}
    if (binding != entry["binding"] or len(binding) != 31 or type(binding["run_id"]) is not str
            or any(binding.get(k) != v for k, v in expected_binding.items())
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Original NINE_ELEVEN typed binding or first local intent differs")
    if (custody["schema"] != "P196_ROOT361_NEXT5_ORIGINAL_CREATION_CUSTODY_V1"
            or custody["repository"] != REPO or custody["manifest"] != provider["original_manifest"]
            or custody["controller"] != provider["original_controller"] or len(custody["entries"]) != 5
            or custody["original_owner_complete_readback"] != provider["original_owner_response"]
            or custody["original_owner_body"] != provider["original_owner_body"]
            or custody["verification"] != {
                "typed_fields": 31, "files": 5, "original_create_file_successes": 5, "sha_arguments": 0,
                "exact_single_added_file_commits": 5, "complete_raw_binding_readbacks": 5,
                "owner_raw_JSON_exact": True}):
        raise RuntimeError("Original nine-eleven complete creation custody differs")
    item = custody["entries"][original_index - 1]
    args, response = item["original_request"], item["original_response"]
    if (item["binding"] != binding or item["raw"].encode() != binding_raw
            or item["identity"] != provider["original_binding_identity"]
            or item["complete_readback"] != {"raw": item["raw"], "identity": item["identity"]}
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}):
        raise RuntimeError("Original nine-eleven actual create-only request/success/full bytes differ")
    commit = item["original_creation_commit"]
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original nine-eleven creation is not the exact sole added source file")
    block = custody["admission"]
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"] or len(block["entries"]) != 5):
        raise RuntimeError("Original NINE_ELEVEN raw string-run admission differs")
    admitted = block["entries"][original_index - 1]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted["source_git_blob"] != provider["source"]["git_blob"]
            or admitted != authority["original_connector_record"]
            or admitted["tool"] != "mcp__codex_apps__github_create_file" or admitted["request"] != expected_request
            or admitted["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original NINE_ELEVEN admission lacks its actual create-only success authority")
    body = owner["body"]
    checked(body.encode(), provider["original_owner_body"], "Original nine-eleven full owner body")
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    if (owner["id"] != 8211901373 or provider["original_owner_body"] != custody["original_owner_body"]
            or body.count(begin) != 1 or body.count(end) != 1):
        raise RuntimeError("Original nine-eleven full parsed owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original nine-eleven owner raw admission JSON differs")
    gate = custody["run"]["metadata"]
    if (type(gate["run_id"]) is not int or gate["run_id"] != int(provider["original_run_id"])
            or gate["head"] != provider["original_head"] or gate["workflow_id"] != provider["original_workflow_id"]
            or gate["job_id"] != provider["original_job_id"]
            or gate["probe_artifact"] != binding["probe_artifact"]
            or gate["initial_context_artifact"] != binding["initial_context_artifact"]
            or custody["run"]["reviewed_controller_dominance"] is not True
            or custody["run"]["probe"]["id"] != gate["probe_artifact"]
            or custody["run"]["context"]["id"] != gate["initial_context_artifact"]
            or custody["run"]["run"]["id"] != gate["run_id"]
            or custody["run"]["run"]["head_sha"] != gate["head"]
            or custody["run"]["job"]["id"] != gate["job_id"]):
        raise RuntimeError("Original nine-eleven recorded pre-entry identifiers differ")
    if (terminal["schema"] != "P196_ORIGINAL_RUN_TERMINAL_METADATA_V1"
            or terminal["job_log_endpoint_reads"] != 1):
        raise RuntimeError("Original nine-eleven parsed terminal metadata schema or endpoint-read count differs")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    if (type(run["id"]) is not int or run["id"] != int(provider["original_run_id"])
            or run["head_sha"] != provider["original_head"] or run["run_attempt"] != 1
            or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != BRANCH or run["status"] != "completed" or run["conclusion"] != "failure"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != provider["original_job_id"]
            or jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
            or jobs["jobs"][0]["name"] != binding["job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"):
        raise RuntimeError("Original NINE_ELEVEN completed run/sole job qualification differs")
    for binding_key, suffix in (("probe_artifact", "audit-probe"),
                                ("initial_context_artifact", "initial-context-metadata")):
        found = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if len(found) != 1:
            raise RuntimeError("Original NINE_ELEVEN stage witness metadata is not unique")
        marker = found[0]
        if (marker["name"] != "ffba-head13-nine-eleven-five-source-repair-artifact-only-" + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original NINE_ELEVEN probe/context stage witness differs")
    if (adoption["schema"] != "P196_ROOT_ORIGINAL_NATIVE_ADOPTION_V1" or adoption["status"] != "CLOSED"
            or adoption["repository"] != REPO or type(adoption["run_id"]) is not int
            or adoption["run_id"] != int(provider["original_run_id"])
            or adoption["job_id"] != provider["original_job_id"] or adoption["run_attempt"] != 1
            or adoption["head"] != provider["original_head"] or adoption["workflow_id"] != provider["original_workflow_id"]
            or adoption["manifest"] != provider["original_manifest"]
            or adoption["controller"] != provider["original_controller"]
            or adoption["creation_custody"] != provider["root_creation_custody"]
            or adoption["original_owner_complete_readback"] != provider["original_owner_response"]
            or adoption["original_owner_body"] != provider["original_owner_body"]
            or adoption["TERMINAL_METADATA"] != provider["original_terminal_metadata"]
            or len(adoption["checks"]) != 206 or adoption["comparison_count"] != 206
            or not all(c["pass"] is True for c in adoption["checks"])
            or adoption["findings"] != [] or adoption["original_log_endpoint_reads"] != 1
            or adoption["native_accepted_sources"] != 4 or adoption["verified_public_audits"] != 7
            or adoption["initial_copied_providers"] != 319 or adoption["usable_providers"] != 323
            or adoption["copied_source_compiles"] != 0 or adoption["copied_source_replays"] != 0
            or adoption["runner_repository_mutations"] != 0 or adoption["frames"] != 111
            or adoption["unique_payloads"] != 60 or adoption["omissions"] != []
            or len(adoption["outcomes"]) != 5
            or [v["source"] for v in adoption["outcomes"]] != [v["source_identity"] for v in rows]
            or [v["status"] for v in adoption["outcomes"]] != [
                "COMPILE_OR_INLINE_AUDIT_REJECTED", PASS, PASS, PASS, PASS]
            or adoption["outcomes"][0]["object"] is not None):
        raise RuntimeError("Original nine-eleven exact four-PASS one-rejection Root adoption differs")
    adopted = adoption["outcomes"][original_index - 1]
    if (adopted["module"] != provider["module"] or adopted["source"] != provider["source"]
            or adopted["object"] != provider["object"] or adopted["receipt"] != provider["receipt"]
            or adopted["verified_public_audits"] != provider["recorded_audit_reports"]
            or adopted["binding"] != provider["original_binding_identity"]
            or adopted["original_creation_commit"] != provider["original_binding_commit"]
            or set(adopted["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}):
        raise RuntimeError("Original adopted nine-eleven module/object/current authority differs")
    for name, stage in receipt["stages"].items():
        compact = {k: stage[k] for k in ("exit_code", "elapsed_seconds")}
        compact.update(stdout=stage["stdout_identity"], stderr=stage["stderr_identity"])
        if adopted["stages"][name] != compact:
            raise RuntimeError("Original nine-eleven adopted complete stage/stream identities differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [v for v in artifacts["artifacts"] if v["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original NINE_ELEVEN module carrier metadata is not unique")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original NINE_ELEVEN immutable carrier metadata differs")
    old_context, _ = pinned_json(original_manifest["provider_catalog"], "Original nine-eleven copied319 context")
    copied_rows = old_context["accepted_pairs"] + old_context["compiled_proof_providers"]
    copied = {p["module"]: p for p in copied_rows}
    current = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]}
    if (old_context["count"] != 319 or len(copied) != 319 or len(copied_rows) != 319
            or any(current.get(p["module"]) != p for p in copied_rows)
            or any(m not in copied for m in provider["imports"])):
        raise RuntimeError("Original nine-eleven full copied319 source/object context was not preserved")
    plan, resolved = [], []
    for module in provider["imports"]:
        dep = copied[module]
        row = {"kind": "COPIED_EXACT_PROVIDER", "module": module, "source": dep["source"], "object": dep["object"]}
        plan.append(row)
        resolved.append({**row, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
    if (binding["direct_project_dependency_plan"] != plan
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or receipt["source_catalog_index"] != original_index - 1
            or receipt["source_catalog"] != original_manifest["source_catalog"]):
        raise RuntimeError("Original nine-eleven V2 exact copied-parent receipt/object resolution differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original NINE_ELEVEN imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"] or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original NINE_ELEVEN runtime view differs from its complete original receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_repair6_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original repair02 copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original repair02 Root creation custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original repair02 terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original repair02 four-PASS adoption")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original frozen first-entry manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original current binding bytes")
    entry = receipt["original_entry"]
    if provider["origin_kind"] != "FRESH_REPAIR6_V2_ROOT_FILE_ORIGINAL_ENTRY":
        raise RuntimeError("Wrong original repair02 fresh entry provenance")
    expected_route = {
        "schema": "FFBA_REPAIR02_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"],
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"],
        "original_entry": entry, "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "root_native_adoption": provider["root_native_adoption"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"], "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False,
    }
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original repair02 source/object/receipt/copy route differs")
    if (provider["original_run_id"] != "53058836297" or provider["original_job_id"] != 164298558709
            or provider["original_workflow_id"] != 476198093
            or provider["original_head"] != "5ed282179b9cc4ea6eea2d10d698903d53d7845b"
            or original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_selection"]["source_count"] != 6
            or original_manifest["source_selection"]["selected_target_dependencies"] != []
            or original_manifest["provider_policy"]["total_initial_providers"] != 317
            or original_manifest["provider_catalog"] != K3_ORIGINAL_REPAIR6_317_CATALOG):
        raise RuntimeError("Original repair02 runtime/controller/copied317 context differs")
    source_rows = [v for v in original_manifest["source_selection"]["source_order"] if v["source"] == provider["source"]]
    if (len(source_rows) != 1 or source_rows[0]["module"] != provider["module"]
            or source_rows[0]["ordered_audits"] != provider["exact_ordered_audit_names"]
            or source_rows[0]["imports"] != provider["imports"]
            or source_rows[0]["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"):
        raise RuntimeError("Original fresh repair02 source/audits/imports/entry kind differs")
    original_index = source_rows[0]["target_index"]
    if original_index not in (1, 3, 5):
        raise RuntimeError("Only the three actual PASS parents needed by the ready-four layer may be copied")
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"],
        "run_attempt": 1, "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": original_manifest["source_catalog"],
        "provider_catalog": original_manifest["provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True}
    if (binding != entry["binding"] or type(binding["run_id"]) is not str
            or any(binding.get(k) != v for k, v in expected_binding.items())
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Original fresh repair02 typed binding or first local intent differs")
    if (custody["schema"] != "FFBA_FRESH_SIX_REPAIR02_ORIGINAL_CREATE_ONLY_CUSTODY_V1"
            or custody["status"] != "SIX_ORIGINAL_SUCCESS_RESPONSES_AND_SINGLE_ADDED_FILE_COMMITS_VERIFIED_NATIVE_PENDING"
            or custody["activation"]["commit"] != provider["original_head"]
            or custody["frozen_manifest"] != provider["original_manifest"]
            or len(custody["bindings"]) != 6 or len(custody["original_create_file_successes"]) != 6
            or len(custody["immutable_creation_commit_verification"]) != 6):
        raise RuntimeError("Original repair02 create-only custody differs")
    item = custody["original_create_file_successes"][original_index - 1]
    typed = custody["bindings"][original_index - 1]
    verified = custody["immutable_creation_commit_verification"][original_index - 1]
    args, response = item["request"], item["original_tool_result"]
    if (item["index"] != original_index or item["source_git_blob"] != provider["source"]["git_blob"]
            or item["path"] != path or item["binding_identity"] != provider["original_binding_identity"]
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or item["response"] != response["structuredContent"]
            or typed["index"] != original_index or typed["identity"] != provider["original_binding_identity"]
            or typed["data"] != binding or typed["raw"].encode() != binding_raw or typed["request"] != args):
        raise RuntimeError("Original repair02 create-only request/result/typed bytes differ")
    commit = verified["complete_commit_response"]
    if (json.loads(verified["complete_commit_response_raw"]) != commit
            or verified["index"] != original_index or verified["source"] != provider["source"]["git_blob"]
            or verified["creation_commit"] != provider["original_binding_commit"]
            or verified["path"] != path or verified["binding"] != provider["original_binding_identity"]
            or verified["full_blob_readback"] is not True):
        raise RuntimeError("Original repair02 full creation commit capture differs")
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"]
            or [p["sha"] for p in commit.get("parents", [])] != [verified["parent"]]
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]
            or verified["single_added_file"] is not True):
        raise RuntimeError("Original repair02 creation is not the exact sole added source file")
    block = custody["admissions"]
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"] or len(block["entries"]) != 6):
        raise RuntimeError("Original repair02 raw string-run admission differs")
    admitted = block["entries"][original_index - 1]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted["source_git_blob"] != provider["source"]["git_blob"]
            or admitted != authority["original_connector_record"]
            or admitted["tool"] != "mcp__codex_apps__github_create_file" or admitted["request"] != expected_request
            or admitted["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original repair02 admission lacks its actual create-only success authority")
    owner = custody["owner_original_full_response"]["data"]
    if json.loads(custody["owner_original_full_response"]["raw"]) != owner:
        raise RuntimeError("Original repair02 owner parsed data differs from its complete response")
    body = owner["body"]
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    if owner["id"] != 8211901373 or body.count(begin) != 1 or body.count(end) != 1:
        raise RuntimeError("Original repair02 owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original repair02 raw admission JSON differs")
    gate = custody["original_stage_metadata"]
    for name in ("run", "jobs", "artifacts"):
        if json.loads(gate[name]["raw"]) != gate[name]["data"]:
            raise RuntimeError("Original repair02 stage metadata parsed value differs from the complete response")
    pre_run, pre_jobs, pre_artifacts = gate["run"]["data"], gate["jobs"]["data"], gate["artifacts"]["data"]
    if (pre_run["id"] != int(provider["original_run_id"]) or pre_run["run_attempt"] != 1
            or pre_run["head_sha"] != provider["original_head"] or pre_run["status"] != "in_progress"
            or pre_run["workflow_id"] != provider["original_workflow_id"] or pre_run["path"] != binding["workflow_path"]
            or pre_jobs["total_count"] != 1 or len(pre_jobs["jobs"]) != 1
            or pre_jobs["jobs"][0]["id"] != provider["original_job_id"]
            or pre_jobs["jobs"][0]["name"] != binding["job_name"]
            or pre_jobs["jobs"][0]["status"] != "in_progress"):
        raise RuntimeError("Original repair02 pre-entry run/job metadata differs")
    if (terminal["schema"] != "FFBA_ROOT361_REPAIR02_TERMINAL_METADATA_V1"
            or terminal["root_bindings_custody"] != provider["root_creation_custody"]):
        raise RuntimeError("Original repair02 terminal metadata schema or custody differs")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    if (type(run["id"]) is not int or run["id"] != int(provider["original_run_id"])
            or run["head_sha"] != provider["original_head"] or run["run_attempt"] != 1
            or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != BRANCH or run["status"] != "completed" or run["conclusion"] != "failure"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != provider["original_job_id"]
            or jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
            or jobs["jobs"][0]["name"] != binding["job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"):
        raise RuntimeError("Original failed overall run/sole job qualification differs")
    for gate_key, binding_key, suffix in (("probe", "probe_artifact", "audit-probe"),
                                           ("context", "initial_context_artifact", "initial-context-metadata")):
        marker = gate[gate_key]
        found_pre = [v for v in pre_artifacts["artifacts"] if v["id"] == binding[binding_key]]
        found = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if (len(found_pre) != 1 or found_pre[0] != marker or len(found) != 1 or found[0] != marker
                or marker["name"] != "ffba-head17-head13-six-source-repair02-artifact-only-" + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original repair02 probe/context stage witness differs")
    if (adoption["schema"] != "FFBA_ROOT361_REPAIR02_ORIGINAL_ADOPTION_V1"
            or adoption["status"] != "FOUR_EXACT_MODULES_ADOPTED_TWO_MEASURED_SOURCE_REPAIRS_REQUIRED"
            or type(adoption["run_id"]) is not int or adoption["run_id"] != int(provider["original_run_id"])
            or adoption["job_id"] != provider["original_job_id"] or adoption["run_attempt"] != 1
            or adoption["head"] != provider["original_head"]
            or adoption["root_creation_custody"] != provider["root_creation_custody"]
            or adoption["terminal_metadata"] != provider["original_terminal_metadata"]
            or adoption["original_log"] != terminal["original_log"]
            or adoption["original_log"]["original_endpoint_reads"] != 1
            or adoption["final_summary"] != terminal["summary"]
            or len(adoption["checks"]) != 101 or not all(c["pass"] is True for c in adoption["checks"])
            or [v["index"] for v in adoption["accepted"]] != [1, 3, 4, 5]
            or len(adoption["outcomes"]) != 6 or [v["invocations"] for v in adoption["outcomes"]] != [1] * 6
            or [v["index"] for v in adoption["rejected"]] != [2, 6]):
        raise RuntimeError("Original repair02 exact four-PASS/two-rejection Root adoption differs")
    adopted = [v for v in adoption["accepted"] if v["source"] == provider["source"]]
    if (len(adopted) != 1 or adopted[0]["index"] != original_index
            or adopted[0]["module"] != provider["module"] or adopted[0]["object"] != provider["object"]
            or adopted[0]["receipt"] != provider["receipt"] or adopted[0]["status"] != PASS
            or adopted[0]["invocations"] != 1
            or adopted[0]["ordered_theorems"] != provider["exact_ordered_audit_names"]
            or adopted[0]["audits"] != provider["recorded_audit_reports"]
            or adopted[0]["binding"] != provider["original_binding_identity"]
            or adopted[0]["original_creation_commit"] != provider["original_binding_commit"]
            or adopted[0]["compile_artifact"] != receipt["compile_carrier"]
            or adopted[0]["result_artifact"] != receipt["final_carrier"]):
        raise RuntimeError("Original adopted repair02 module/object/current authority differs")
    for name, stage in receipt["stages"].items():
        compact = {"exit_code": stage["exit_code"], "wall_timeout": stage["wall_timeout"],
                   "elapsed_seconds": stage["elapsed_seconds"], "process_created": stage["process_created"],
                   "stdout": stage["stdout_identity"], "stderr": stage["stderr_identity"]}
        if adopted[0]["stages"][name] != compact:
            raise RuntimeError("Original adopted stage/stream identities differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [v for v in artifacts["artifacts"] if v["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original repair02 module carrier metadata is not unique")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original repair02 immutable carrier metadata differs")
    old_context, _ = pinned_json(original_manifest["provider_catalog"], "Original repair02 copied317 context")
    copied = {p["module"]: p for p in old_context["accepted_pairs"] + old_context["compiled_proof_providers"]}
    if len(copied) != 317:
        raise RuntimeError("Original repair02 copied context cardinality differs")
    plan = []
    for module in provider["imports"]:
        if not module.startswith("P196."):
            continue
        dep = copied[module]
        plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": module, "source": dep["source"], "object": dep["object"]})
    resolved = [{**p, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"} for p in plan]
    if (binding["direct_project_dependency_plan"] != plan or adopted[0]["dependency_plan"] != plan
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or receipt["source_catalog_index"] != original_index - 1
            or receipt["source_catalog"] != original_manifest["source_catalog"]):
        raise RuntimeError("Original repair02 copied-only direct dependency plan/object resolution differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original repair02 imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"] or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"] or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original repair02 derived runtime view differs from its complete original receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_frontier_owned_entry(provider, receipt, runtime):
    source_pin = provider["source"]["git_blob"]
    origin = FRONTIER_ORIGINALS.get(source_pin)
    if origin is None or provider != origin["provider"]:
        raise RuntimeError("Only the two exact original98144/d507 copied-provider descriptors are permitted")
    if (provider["origin_kind"] != "ORIGINAL_C9_FRONTIER_V2_ROOT_FILE_FIRST_ENTRY"
            or type(provider["original_source_index"]) is not int or provider["original_source_index"] != 1
            or type(provider["original_run_id"]) is not str or provider["original_run_attempt"] != 1):
        raise RuntimeError("Wrong exact original frontier source index or typed run authority")
    route, _ = pinned_json(provider["root_file_copy_route"], "Original frontier exact copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original frontier creation custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original frontier terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original frontier native adoption")
    owner, _ = pinned_json(provider["original_owner_response"], "Original frontier complete owner response")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original frontier frozen manifest")
    original_catalog, _ = pinned_json(origin["source_catalog"], "Original frontier complete source catalog")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original frontier source binding")
    entry = receipt["original_entry"]
    expected_route = {
        "schema": "FFBA_ACTUAL_C9_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"], "original_source_index": 1,
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"], "original_entry": entry,
        "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "original_owner_response": provider["original_owner_response"],
        "root_native_adoption": provider["root_native_adoption"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"],
        "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False,
        "original_overall_run_conclusion": "failure", "original_log_endpoint_reads": 1}
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original frontier source/object/receipt/runtime/carrier copy route differs")
    if (original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_catalog"] != origin["source_catalog"]
            or original_manifest["source_selection"]["source_count"] != 5
            or original_manifest["source_selection"]["inline_audit_vector"] != origin["audit_vector"]
            or original_manifest["source_selection"]["selected_target_dependencies"] != []
            or original_manifest["provider_policy"]["total_initial_providers"] != 323
            or original_manifest["provider_catalog"] != ORIGINAL_FRONTIER_323_CATALOG):
        raise RuntimeError("Original frontier frozen runtime, five-source selection or copied323 context differs")
    rows = original_catalog["sources"]
    if (original_catalog["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"
            or original_catalog["source_count"] != 5 or len(rows) != 5
            or original_catalog["audit_vector"] != origin["audit_vector"]
            or original_catalog["selected_target_dependencies"] != []
            or [v["full_topological_sequence"] for v in rows] != [1, 2, 3, 4, 5]
            or [v["source_identity"]["git_blob"] for v in rows] != origin["source_order"]
            or original_manifest["source_selection"]["source_order"] != [v["source_identity"] for v in rows]):
        raise RuntimeError("Original frontier exact independent source order differs")
    selected = rows[0]
    if (selected["source_identity"] != provider["source"] or selected["module"] != provider["module"]
            or selected["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
            or selected["imports"] != provider["imports"] or selected["native_entries_at_preparation"] != 0
            or selected["original_catalog_sequence"] is not None
            or selected["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or selected["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"):
        raise RuntimeError("Original frontier selected source/public audits/entry kind differs")
    checked(selected["full_source_utf8"].encode(), provider["source"], "Original frontier complete source")
    if selected["full_source_utf8"] != receipt["exact_source_utf8"]:
        raise RuntimeError("Original frontier complete source bytes differ from receipt")
    path = GLOBAL_ENTRY_PREFIX + "/" + source_pin + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"], "run_attempt": 1,
        "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": origin["source_catalog"],
        "provider_catalog": ORIGINAL_FRONTIER_323_CATALOG, "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "probe_artifact": origin["probe_artifact"], "initial_context_artifact": origin["context_artifact"],
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True}
    if (binding != entry["binding"] or len(binding) != 31 or type(binding["run_id"]) is not str
            or any(binding.get(k) != v for k, v in expected_binding.items())
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True
            or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Original frontier typed V2 binding or sole first-entry intent differs")
    if (custody["schema"] != origin["custody_schema"] or custody["repository"] != REPO):
        raise RuntimeError("Wrong exact original frontier creation custody schema")
    if origin["kind"] == "HEAD13_X588_ORIGINAL":
        if (type(custody["run_id"]) is not int or custody["run_id"] != int(provider["original_run_id"])
                or custody["run_attempt"] != 1 or custody["head"] != provider["original_head"]
                or len(custody["sources"]) != 5
                or [v["source"] for v in custody["sources"]] != origin["source_order"]
                or json.loads(custody["owner_original"]["raw"]) != owner
                or custody["owner_original"]["data"] != owner):
            raise RuntimeError("Original98144 complete creation order or preserved owner differs")
        item = custody["sources"][0]
        args, response = item["request"]["arguments"], item["response"]
        commit_capture = item["commit_readback"]
        gate = custody["metadata"]
        if (item["request"]["tool"] != "mcp__codex_apps__github_create_file"
                or item["request"]["sha_argument_supplied"] is not False
                or item["attempted"] is not True or item["success"] is not True
                or item["creation_commit"] != provider["original_binding_commit"]
                or item["binding_readback"]["verified"] is not True
                or commit_capture["verified"] is not True):
            raise RuntimeError("Original98144 actual create-only success qualification differs")
    elif origin["kind"] == "RAW_PHASE48_C9_C14_ORIGINAL":
        entries = custody["original_create_file_requests_responses_and_readbacks"]
        if (custody["manifest"] != provider["original_manifest"]
                or custody["controller"] != provider["original_controller"] or len(entries) != 5
                or [v["source"]["git_blob"] for v in entries] != origin["source_order"]
                or [v["index"] for v in entries] != [1, 2, 3, 4, 5]
                or custody["original_owner_full_GET"] != provider["original_owner_response"]
                or custody["original_owner_full_body"] != origin["owner_body"]):
            raise RuntimeError("Original d507 complete create-file source order differs")
        item = entries[0]
        args, response = item["request"], item["original_response"]
        commit_capture = item["commit_metadata"]
        gate = custody["run"]
        if (item["source"] != provider["source"] or item["module"] != provider["module"]
                or item["tool"] != "mcp__codex_apps__github_create_file"
                or item["sha_argument_supplied"] is not False
                or item["request_saved_before_dispatch"] is not True
                or item["response_collected"] is not True
                or item["commit_sha"] != provider["original_binding_commit"]
                or item["binding_readback"]["complete_exact"] is not True
                or item["original_sole_added_file_verified"] is not True):
            raise RuntimeError("Original d507 actual create-only success qualification differs")
        original_run = custody["original_run_metadata"]
        if (json.loads(original_run["raw"]) != original_run["data"]
                or original_run["data"]["id"] != int(provider["original_run_id"])
                or original_run["data"]["head_sha"] != provider["original_head"]
                or original_run["data"]["workflow_id"] != provider["original_workflow_id"]):
            raise RuntimeError("Original d507 original run metadata response differs")
    else:
        raise RuntimeError("Unplanned frontier custody variant")
    if (item["binding_identity"] != provider["original_binding_identity"]
            or item["binding_readback"]["identity"] != provider["original_binding_identity"]
            or item["binding_readback"]["raw"].encode() != binding_raw
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}):
        raise RuntimeError("Original frontier actual create-only request/success/full binding bytes differ")
    commit = commit_capture["data"]
    files = commit.get("files", [])
    if (json.loads(commit_capture["raw"]) != commit
            or commit.get("sha") != provider["original_binding_commit"]
            or len(commit.get("parents", [])) != 1 or len(files) != 1
            or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original frontier creation is not the exact sole added source file")
    body = owner["body"]
    checked(body.encode(), origin["owner_body"], "Original frontier owner complete body")
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    if owner["id"] != 8211901373 or body.count(begin) != 1 or body.count(end) != 1:
        raise RuntimeError("Original frontier complete owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop:
        raise RuntimeError("Original frontier owner admission delimiter order differs")
    raw_admission = body[start:stop].strip()
    if raw_admission.startswith("```") or raw_admission.endswith("```"):
        raise RuntimeError("Original frontier admission must preserve raw machine JSON")
    block = json.loads(raw_admission)
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"] or len(block["entries"]) != 5
            or [v["source_git_blob"] for v in block["entries"]] != origin["source_order"]):
        raise RuntimeError("Original frontier complete raw string-run admission differs")
    if origin["kind"] == "RAW_PHASE48_C9_C14_ORIGINAL" and custody["original_admission"] != block:
        raise RuntimeError("Original d507 full custody admission and original owner differ")
    admitted = block["entries"][0]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted["source_git_blob"] != source_pin or admitted != authority["original_connector_record"]
            or admitted["tool"] != "mcp__codex_apps__github_create_file" or admitted["request"] != expected_request
            or admitted["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original frontier owner admission lacks actual original creation success")
    if (type(gate["run_id"]) is not int or gate["run_id"] != int(provider["original_run_id"])
            or gate["head"] != provider["original_head"] or gate["workflow_id"] != provider["original_workflow_id"]
            or gate["job_id"] != provider["original_job_id"]
            or gate["probe_artifact"] != binding["probe_artifact"]
            or gate["initial_context_artifact"] != binding["initial_context_artifact"]):
        raise RuntimeError("Original frontier pre-entry stage metadata differs")
    if terminal["schema"] != origin["terminal_schema"] or terminal["original_log"] != origin["original_log"]:
        raise RuntimeError("Original frontier terminal metadata identity differs")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    if (type(run["id"]) is not int or run["id"] != int(provider["original_run_id"])
            or run["head_sha"] != provider["original_head"] or run["run_attempt"] != 1
            or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != BRANCH or run["event"] != "push"
            or run["repository"]["full_name"] != REPO
            or run["status"] != "completed" or run["conclusion"] != "failure"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != provider["original_job_id"]
            or jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
            or jobs["jobs"][0]["name"] != binding["job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"):
        raise RuntimeError("Original frontier completed run and sole job qualification differs")
    for binding_key, suffix in (("probe_artifact", "audit-probe"),
                                ("initial_context_artifact", "initial-context-metadata")):
        found = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if len(found) != 1:
            raise RuntimeError("Original frontier stage witness metadata is missing or ambiguous")
        marker = found[0]
        if (marker["name"] != origin["artifact_prefix"] + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original frontier probe/context stage witness differs")
    if (adoption["schema"] != origin["adoption_schema"] or adoption["status"] != origin["adoption_status"]
            or type(adoption["run_id"]) is not int or adoption["run_id"] != int(provider["original_run_id"])
            or adoption["head"] != provider["original_head"] or adoption["job_id"] != provider["original_job_id"]
            or adoption["manifest"] != provider["original_manifest"]
            or adoption["controller"] != provider["original_controller"]
            or adoption["creation_custody"] != provider["root_creation_custody"]
            or adoption["original_owner_body"] != origin["owner_body"]
            or len(adoption["checks"]) != origin["adoption_checks"]):
        raise RuntimeError("Original frontier exact Root native adoption differs")
    if origin["kind"] == "HEAD13_X588_ORIGINAL":
        if (adoption["repository"] != REPO or adoption["run_attempt"] != 1
                or adoption["workflow_id"] != provider["original_workflow_id"]
                or adoption["original_owner_complete_readback"] != provider["original_owner_response"]
                or adoption["TERMINAL_METADATA"] != provider["original_terminal_metadata"]
                or not all(c["ok"] is True for c in adoption["checks"])
                or adoption["comparison_count"] != 176 or adoption["findings"] != []
                or adoption["original_log_endpoint_reads"] != 1 or terminal["job_log_endpoint_reads"] != 1
                or adoption["native_accepted_sources"] != [provider["source"]]
                or adoption["verified_public_audits"] != 1
                or adoption["initial_copied_providers"] != 323 or adoption["usable_providers"] != 324
                or adoption["copied_source_compiles"] != 0 or adoption["copied_source_replays"] != 0
                or adoption["runner_repository_mutations"] != 0 or adoption["frames"] != 87
                or adoption["unique_payloads"] != 56 or adoption["omissions"] != 0
                or len(adoption["outcomes"]) != 5
                or [v["source"] for v in adoption["outcomes"]] != [v["source_identity"] for v in rows]
                or [v["status"] for v in adoption["outcomes"]] != [
                    PASS, "COMPILE_OR_INLINE_AUDIT_REJECTED", "COMPILE_OR_INLINE_AUDIT_REJECTED",
                    "COMPILE_OR_INLINE_AUDIT_REJECTED", "COMPILE_OR_INLINE_AUDIT_REJECTED"]):
            raise RuntimeError("Original98144 sole-PASS four-rejection adoption boundary differs")
        adopted = adoption["outcomes"][0]
        if (adopted["status"] != PASS or adopted["verification_status"] != PASS or adopted["invocations"] != 1
                or adopted["module"] != provider["module"] or adopted["source"] != provider["source"]
                or adopted["object"] != provider["object"] or adopted["receipt"] != provider["receipt"]
                or adopted["ordered_audits"] != provider["exact_ordered_audit_names"]
                or adopted["compile_carrier"] != receipt["compile_carrier"]
                or adopted["final_carrier"] != receipt["final_carrier"]
                or set(adopted["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}):
            raise RuntimeError("Original98144 adopted exact source/object/audits/carriers differ")
        for name, stage in receipt["stages"].items():
            compact = {k: stage[k] for k in ("exit_code", "elapsed_seconds")}
            compact.update(stdout=stage["stdout_identity"], stderr=stage["stderr_identity"])
            if adopted["stages"][name] != compact:
                raise RuntimeError("Original98144 adopted stage and complete stream identities differ")
    else:
        if (adoption["original_owner_GET"] != provider["original_owner_response"]
                or adoption["terminal"] != provider["original_terminal_metadata"]
                or not all(c["passed"] is True for c in adoption["checks"])
                or len(adoption["accepted"]) != 3 or len(adoption["rejected"]) != 2
                or [v["source"] for v in adoption["accepted"]] != [rows[i]["source_identity"] for i in (0, 3, 4)]
                or [v["source"] for v in adoption["rejected"]] != [rows[i]["source_identity"] for i in (1, 2)]
                or adoption["canonical_new_mathematics_credit"] != 0
                or adoption["verification_scope"] != "EXACT_LISTED_PUBLIC_THEOREMS_ONLY"
                or adoption["qualified_provider_count_in_this_context"] != 326):
            raise RuntimeError("Original d507 three-PASS two-rejection adoption boundary differs")
        adopted = adoption["accepted"][0]
        if (adopted["status"] != "ROOT_ADOPTED_EXACT_ORIGINAL_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
                or adopted["invocations"] != 1 or adopted["module"] != provider["module"]
                or adopted["source"] != provider["source"] or adopted["object"] != provider["object"]
                or adopted["receipt"] != provider["receipt"]
                or adopted["ordered_audits"] != provider["exact_ordered_audit_names"]
                or adopted["compile_stdout"] != receipt["stages"]["compile"]["stdout_identity"]
                or adopted["inline_axiom_reports"] != provider["recorded_audit_reports"]
                or adopted["imported_axiom_reports"] != provider["recorded_imported_audit_reports"]
                or adopted["original_entry"] != {"commit": provider["original_binding_commit"],
                                                  "binding_identity": provider["original_binding_identity"]}
                or adopted["compile_carrier"] != receipt["compile_carrier"]
                or adopted["final_carrier"] != receipt["final_carrier"]):
            raise RuntimeError("Original d507 adopted exact source/object/authority/audits/carriers differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [v for v in artifacts["artifacts"] if v["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original frontier carrier metadata is not unique")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original frontier exact immutable compile/result carrier differs")
    old_context, _ = pinned_json(ORIGINAL_FRONTIER_323_CATALOG, "Original frontier copied323 context")
    copied_rows = old_context["accepted_pairs"] + old_context["compiled_proof_providers"]
    copied = {p["module"]: p for p in copied_rows}
    current = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]}
    if (old_context["count"] != 323 or len(copied) != 323 or len(copied_rows) != 323
            or any(current.get(p["module"]) != p for p in copied_rows)
            or any(m not in copied for m in provider["imports"])):
        raise RuntimeError("Original frontier copied323 complete source/object context was not preserved")
    plan, resolved = [], []
    for module in provider["imports"]:
        dep = copied[module]
        row = {"kind": "COPIED_EXACT_PROVIDER", "module": module, "source": dep["source"], "object": dep["object"]}
        plan.append(row)
        resolved.append({**row, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
    if (binding["direct_project_dependency_plan"] != plan
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or receipt["source_catalog_index"] != 0 or receipt["source_catalog"] != origin["source_catalog"]):
        raise RuntimeError("Original frontier V2 copied-parent plan or receipt index differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original frontier literal imported audit source differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original frontier imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"]
            or runtime["after"] != receipt["runtime_integrity_after"] or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original frontier derived runtime view differs from the complete receipt")
    write_json("owned-original-pass/" + source_pin + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_k3_preserved_zero_origin(provider, receipt, original_manifest):
    authority = receipt["original_entry"]["original_run_authority"]
    pins = K3_RAW6_ZERO_PINS
    if (authority["schema"] != "FFBA_PRESERVED_RAW6_ADMISSION_FAILURE_ZERO_ENTRY_AUTHORITY_V1"
            or authority["zero_entry_evidence"] != pins
            or authority["source"] != provider["source"] or authority["module"] != provider["module"]
            or authority["ordered_audits"] != provider["exact_ordered_audit_names"]
            or authority["original_run_id"] != "53102605931" or authority["original_job_id"] != 164438719026
            or authority["original_head"] != "aced9642985f03ef943fa230e737da6ce193f2cc"
            or authority["original_native_entries"] != 0 or authority["recursive_continuation"] is not False
            or authority["original_outer_admission_status"] != "WRONG_OUTER_KEY_REJECTED_BEFORE_ANY_NATIVE_ENTRY"
            or authority["original_binding_run_id_preserved_as_string"] is not True
            or authority["original_failure_status_preserved"] is not True):
        raise RuntimeError("Original raw63c zero-entry provenance differs")
    values = {}
    for name, pin in pins.items():
        if name in ("original_controller", "owner_body"):
            raw = blob(pin["git_blob"]) if pin["git_blob"] not in K3_TEXT_BYTES else K3_TEXT_BYTES[pin["git_blob"]]
            checked(raw, pin, "Preserved original raw63c zero-entry text " + name)
            K3_TEXT_BYTES[pin["git_blob"]] = raw
            values[name] = raw.decode("utf-8")
        else:
            values[name], _ = pinned_json(pin, "Preserved original raw63c zero-entry " + name)
    original, summary, adoption = values["original_manifest"], values["terminal_summary"], values["adoption"]
    custody, admission = values["original_custody"], values["original_admission"]
    catalog, old_providers = values["original_source_catalog"], values["original_provider_catalog"]
    if (original["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original["controller_identity"] != pins["original_controller"]
            or original["source_catalog"] != pins["original_source_catalog"]
            or original["provider_catalog"] != pins["original_provider_catalog"]
            or original["runtime"] != PINNED_RUNTIME or original["checker"] != PINNED_CHECKER
            or original["limits"] != PINNED_LIMITS
            or original["standard_object_catalog"] != M["standard_object_catalog"]
            or original["source_selection"]["source_count"] != 6
            or original["provider_policy"]["total_initial_providers"] != 323
            or old_providers["count"] != 323 or len(catalog["sources"]) != 6
            or catalog["sources"][0]["source_identity"] != provider["source"]
            or catalog["sources"][0]["module"] != provider["module"]
            or catalog["sources"][0]["imports"] != provider["imports"]
            or catalog["sources"][0]["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]):
        raise RuntimeError("Preserved original raw63c manifest, runtime or selected source differs")
    if (summary["run_id"] != "53102605931" or summary["head"] != authority["original_head"]
            or summary["status"] != "INCOMPLETE" or summary["root_bindings"] != {}
            or summary["exception_stage"] != "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
            or summary["exception"] != {"type": "RuntimeError",
                "message": "Root creation admission belongs to a different original run", "redactions": 0}
            or len(summary["targets"]) != 6 or summary["usable_provider_count"] != 323
            or summary["accepted_provider_compiles"] != 0 or summary["accepted_provider_replays"] != 0):
        raise RuntimeError("Preserved original raw63c zero-entry terminal summary differs")
    for index, row in enumerate(summary["targets"]):
        if (row["source"] != catalog["sources"][index]["source_identity"]
                or row["module"] != catalog["sources"][index]["module"]
                or row["invocations"] != 0 or row["original_entry"] is not None
                or row["verification_status"] is not None
                or row["status"] != ("UNENTERED_BLOCKED" if index == 5 else "UNENTERED_INFRASTRUCTURE_STOP")
                or any(k in row for k in ("stages", "object", "object_versions"))):
            raise RuntimeError("A preserved Raw6 original row is not exactly zero-entry")
    expected_record = {"container": pins["terminal_summary"], "json_pointer": "/targets/0",
                       "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"}
    if (authority["original_summary_record"] != expected_record
            or authority["original_summary_row"] != summary["targets"][0]
            or adoption["schema"] != "FFBA_RAW6_ROOT_ORIGINAL_ZERO_ENTRY_ADOPTION_V1"
            or adoption["status"] != "ALL_SIX_ORIGINAL_SELECTED_SOURCES_UNENTERED"
            or adoption["original_run_id"] != authority["original_run_id"]
            or adoption["original_job_id"] != authority["original_job_id"]
            or adoption["original_head"] != authority["original_head"]
            or adoption["original_run_attempt"] != 1 or adoption["original_endpoint_reads"] != 1
            or adoption["original_manifest"] != pins["original_manifest"]
            or adoption["original_controller"] != pins["original_controller"]
            or adoption["original_final_summary"] != pins["terminal_summary"]
            or adoption["creation_custody"] != pins["original_custody"]
            or adoption["terminal_metadata"] != pins["terminal_metadata"]
            or adoption["original_admission"] != pins["original_admission"]
            or adoption["targets"] != summary["targets"]
            or not adoption["checks"] or not all(c["passed"] is True for c in adoption["checks"])):
        raise RuntimeError("Original raw63c six-row zero-entry adoption differs")
    old_binding, old_bytes = pinned_json(authority["original_binding_identity"], "Original raw63c global binding")
    old_path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    if (old_binding != authority["original_binding"] or type(old_binding["run_id"]) is not str
            or old_binding["run_id"] != authority["original_run_id"]
            or old_binding["head"] != authority["original_head"] or old_binding["job_id"] != authority["original_job_id"]
            or old_binding["source"] != provider["source"] or old_binding["module"] != provider["module"]
            or old_binding["ordered_audits"] != provider["exact_ordered_audit_names"]
            or old_binding["manifest"] != pins["original_manifest"]
            or old_binding["controller"] != pins["original_controller"]
            or old_binding["source_catalog"] != pins["original_source_catalog"]
            or old_binding["provider_catalog"] != pins["original_provider_catalog"]
            or old_binding["global_entry_path"] != old_path or authority["original_binding_path"] != old_path
            or old_binding["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            or old_binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or old_binding["direct_project_dependency_plan"] != authority["current_dependency_plan"]):
        raise RuntimeError("Original raw63c unchanged global binding differs")
    if (len(custody["entries"]) != 6 or type(custody["run_id"]) is not int or custody["run_id"] != int(authority["original_run_id"])
            or custody["head"] != authority["original_head"] or custody["job_id"] != authority["original_job_id"]):
        raise RuntimeError("Original raw63c create-only custody differs")
    item = custody["entries"][0]
    args, response = item["intent"]["request"], item["original_result"]
    if (item["index"] != 1 or item["source"] != provider["source"]["git_blob"]
            or item["commit"] != authority["original_binding_commit"]
            or item["binding"] != authority["original_binding_identity"]
            or item["intent"]["identity"] != authority["original_binding_identity"]
            or args != authority["original_create_file_arguments"]
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != old_path
            or args["content"].encode() != old_bytes or response != authority["original_create_file_response"]
            or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": authority["original_binding_commit"]}):
        raise RuntimeError("Original raw63c actual original create_file success differs")
    verification = json.loads(item["full_creation_verification"]["raw"])
    checked(item["full_creation_verification"]["raw"].encode(), item["full_creation_verification"]["identity"],
            "Original raw63c full immutable creation verification")
    commit = json.loads(verification["creation_commit_full_response"])
    files = commit.get("files", [])
    if ({"sha": commit.get("sha"), "parents": [v["sha"] for v in commit.get("parents", [])],
            "file": {k: files[0].get(k) for k in ("filename", "status", "sha")} if len(files) == 1 else None} != authority["original_single_added_file_commit"]
            or commit.get("sha") != authority["original_binding_commit"]
            or len(commit.get("parents", [])) != 1 or len(files) != 1
            or files[0].get("filename") != old_path or files[0].get("status") != "added"
            or files[0].get("sha") != authority["original_binding_identity"]["git_blob"]
            or verification["binding"] != authority["original_binding_identity"]
            or verification["binding_utf8"].encode() != old_bytes
            or verification["exact_one_added_file"] is not True):
        raise RuntimeError("Original raw63c immutable sole-added global creation differs")
    owner = values["owner_capture"]
    body = values["owner_body"]
    if (owner["id"] != 8211901373 or owner["body"] != body
            or body.count("<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->") != 1
            or body.count("<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->") != 1):
        raise RuntimeError("Original raw63c owner capture differs")
    old_json = body.split("<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", 1)[1].split(
        "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", 1)[0].strip()
    if (json.loads(old_json) != admission
            or set(admission) != {"schema", "repository", "run_id", "run_attempt", "head", "frozen_manifest", "entries"}
            or admission["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or admission["repository"] != REPO
            or type(admission["run_id"]) is not str or admission["run_id"] != authority["original_run_id"]
            or admission["run_attempt"] != 1 or admission["head"] != authority["original_head"]
            or admission["frozen_manifest"] != pins["original_manifest"] or len(admission["entries"]) != 6
            or admission != authority["original_owner_admission"]):
        raise RuntimeError("Original wrong-key admission must remain literally preserved")
    expected_projection = {
        "run_id": authority["original_run_id"], "run_attempt": 1, "head": authority["original_head"],
        "job_id": authority["original_job_id"], "binding_path": old_path,
        "binding_identity": authority["original_binding_identity"],
        "binding_commit": authority["original_binding_commit"], "binding_schema": old_binding["schema"],
        "original_native_entries": 0, "status": summary["targets"][0]["status"],
        "summary_record": expected_record, "evidence": pins}
    if (original_manifest["zero_entry_continuation_policy"]["pins"] != pins
            or original_manifest["zero_entry_continuation_policy"]["recursive_continuation"] is not False):
        raise RuntimeError("Executed raw63c continuation policy differs from the original zero-entry evidence")
    return expected_projection


def validate_k3_owned_entry(provider, receipt, runtime):
    source_pin = provider["source"]["git_blob"]
    origin = K3_COPIED_ORIGINALS.get(source_pin)
    if origin is None or any(provider.get(k) != v for k, v in origin["provider_fields"].items()):
        raise RuntimeError("Only the exact original5672 or original63c copy route is permitted")
    route, _ = pinned_json(provider["root_file_copy_route"], "Exact K3 original copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Exact K3 original Root creation custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Exact K3 original terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Exact K3 original native adoption")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Exact K3 original frozen manifest")
    original_catalog, _ = pinned_json(provider["original_source_catalog"], "Exact K3 original source catalog")
    old_context, _ = pinned_json(provider["original_provider_catalog"], "Exact K3 original copied context")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Exact K3 original source binding")
    owner, _ = pinned_json(provider["original_owner_response"], "Exact K3 original owner response")
    entry = receipt["original_entry"]
    if (route["schema"] != origin["route_schema"]
            or route["status"] != "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY"
            or route["original_entry"] != entry or route["compile_carrier"] != receipt["compile_carrier"]
            or route["result_carrier"] != receipt["final_carrier"]
            or route["runtime_integrity_before"] != receipt["runtime_integrity_before"]
            or route["runtime_integrity_after"] != receipt["runtime_integrity_after"]
            or route["maximum_total_original_compiler_entries"] != 1
            or route["accepted_provider_replays"] != 0 or route["original_log_endpoint_reads"] != 1
            or route["binary_payload_acquired_by_this_lane"] is not False
            or any(route.get(k) != provider[k] for k in (
                "module", "source", "object", "imports", "receipt", "original_run_id", "original_job_id",
                "original_run_attempt", "original_head", "original_workflow_id", "original_source_index",
                "original_manifest", "original_controller", "original_source_catalog", "original_provider_catalog",
                "origin_kind", "entry_kind", "receipt_schema", "root_creation_custody",
                "original_terminal_metadata", "original_owner_response", "original_owner_body",
                "root_native_adoption", "runtime_receipt", "exact_ordered_audit_names",
                "exact_ordered_imported_audit_names", "imported_audit_source_identity"))
            or route["inline_reports"] != provider["recorded_audit_reports"]
            or route["imported_reports"] != provider["recorded_imported_audit_reports"]):
        raise RuntimeError("Original K3 copy route source/object/authority/carrier fields differ")
    if (original_manifest["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1"
            or original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_catalog"] != provider["original_source_catalog"]
            or original_manifest["provider_catalog"] != provider["original_provider_catalog"]
            or original_manifest["source_selection"]["source_count"] != origin["target_count"]
            or original_manifest["provider_policy"]["total_initial_providers"] != origin["copied_count"]
            or old_context["count"] != origin["copied_count"]):
        raise RuntimeError("Original K3 runtime, source count or copied context differs")
    index = provider["original_source_index"]
    rows = original_catalog["sources"]
    if (len(rows) != origin["target_count"]
            or [r["source_identity"]["git_blob"] for r in rows] != origin["source_order"]
            or rows[index - 1]["source_identity"] != provider["source"]
            or rows[index - 1]["module"] != provider["module"]
            or rows[index - 1]["imports"] != provider["imports"]
            or rows[index - 1]["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
            or receipt["source_catalog_index"] != index - 1
            or receipt["source_catalog"] != provider["original_source_catalog"]):
        raise RuntimeError("Original K3 selected source/import/audit/index differs")
    old_rows = old_context["accepted_pairs"] + old_context["compiled_proof_providers"]
    old_by_module = {p["module"]: p for p in old_rows}
    current = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]}
    base, _ = pinned_json(ORIGINAL_FRONTIER_323_CATALOG, "Original preserved323 context")
    base_rows = base["accepted_pairs"] + base["compiled_proof_providers"]
    if (len(old_rows) != origin["copied_count"] or len(old_by_module) != origin["copied_count"]
            or len(base_rows) != 323 or base["count"] != 323
            or any(old_by_module.get(p["module"]) != p or current.get(p["module"]) != p for p in base_rows)):
        raise RuntimeError("Original K3 copied base323 was not preserved exactly")
    plan = []
    for module in provider["imports"]:
        dep = old_by_module.get(module)
        if dep is None or current.get(module) != dep:
            raise RuntimeError("Original K3 direct imported source/object tuple differs")
        plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                     "source": dep["source"], "object": dep["object"]})
    resolved = [{**row, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"} for row in plan]
    continuation = origin["kind"] == "RAW6_CONTINUATION_PASS"
    path_prefix = ("research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
                   if continuation else GLOBAL_ENTRY_PREFIX)
    path = path_prefix + "/" + source_pin + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"], "run_attempt": 1,
        "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": provider["original_source_catalog"],
        "provider_catalog": provider["original_provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "probe_artifact": origin["probe"],
        "initial_context_artifact": origin["context"], "direct_project_dependency_plan": plan,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
        "global_entry_path": path}
    if continuation:
        old_projection = validate_k3_preserved_zero_origin(provider, receipt, original_manifest)
        expected_binding.update(
            schema="FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1",
            status="ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
            continuation_entry_path=path, original_global_entry_path=old_projection["binding_path"],
            original_run_authority=old_projection, maximum_total_selected_source_native_entries=1,
            recursive_continuation=False)
        if (entry["schema"] != "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
                or entry["readback_schema"] != "FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_READBACK_V1"
                or entry["original_run_source_invocations"] != 0
                or entry["maximum_total_selected_source_native_entries"] != 1
                or entry["recursive_continuation"] is not False):
            raise RuntimeError("Original raw63c continuation is not its sole first compiler entry")
    elif any(k in entry for k in ("original_run_authority", "recursive_continuation")):
        raise RuntimeError("Original5672 fresh source must not be relabeled as a continuation")
    if (binding != expected_binding or type(binding["run_id"]) is not str
            or type(binding["run_attempt"]) is not int or binding != entry["binding"]
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN" or entry["source_invocations"] != 0
            or entry["resolved_project_providers_before_entry"] != resolved
            or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True or receipt["root_original_binding_validated"] is not True
            or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != (
                "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY" if continuation
                else "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT")):
        raise RuntimeError("Original K3 exact typed binding or original local intent differs")
    if not continuation:
        if (custody["schema"] != "FFBA_ACTUAL2_ORIGINAL_BINDING_CUSTODY_V1"
                or custody["run_id"] != provider["original_run_id"] or custody["run_attempt"] != 1
                or custody["head"] != provider["original_head"] or custody["job_id"] != provider["original_job_id"]
                or custody["manifest"] != provider["original_manifest"]
                or custody["source_entry_claims_held_after_all_outcomes"] is not True
                or custody["recursive_continuation"] is not False
                or len(custody["original_create_file_calls"]) != 2 or len(custody["bindings"]) != 2
                or len(custody["creation_commit_responses"]) != 2):
            raise RuntimeError("Original5672 actual original two-source custody differs")
        item = custody["original_create_file_calls"][index - 1]
        typed = custody["bindings"][index - 1]
        args, response = item["arguments"], item["original_response"]
        commit_capture = custody["creation_commit_responses"][index - 1]
        commit = json.loads(commit_capture["raw"])
        if (item["index"] != index or item["source_git_blob"] != source_pin
                or item["tool"] != "mcp__codex_apps__github_create_file"
                or item["content_identity"] != provider["original_binding_identity"]
                or typed["identity"] != provider["original_binding_identity"] or typed["data"] != binding
                or typed["raw"].encode() != binding_raw or typed["readback_verified"] is not True
                or commit_capture["data"] != commit
                or custody["original_owner_body"] != provider["original_owner_body"]
                or custody["original_owner_response"] != provider["original_owner_response"]):
            raise RuntimeError("Original5672 exact original calls, file readbacks or commits differ")
        block = custody["admission"]
        gate = custody["stage_witnesses"]
        pre_run, pre_jobs, pre_artifacts = gate["run"], gate["jobs"], gate["artifacts"]
        pre_probe, pre_context = gate["probe"], gate["context"]
    else:
        if (custody["schema"] != "FFBA_MIXED_FIVE_ORIGINAL_CREATE_CUSTODY_V1"
                or len(custody["entries"]) != 5 or custody["original_endpoint_reads"] != 0
                or custody["stage_qualification"] != provider["original_stage_qualification"]
                or custody["admission"] != provider["original_admission"]
                or custody["owner"] != provider["original_owner_body"]
                or custody["owner_get"] != provider["original_owner_response"]):
            raise RuntimeError("Original raw63c mixed-five creation custody differs")
        item = custody["entries"][index - 1]
        args, response = item["request"], item["original_response"]
        capture = json.loads(item["capture"]["raw"])
        verification = json.loads(item["verification"]["raw"])
        checked(item["capture"]["raw"].encode(), item["capture"]["identity"], "Original raw63c call capture")
        checked(item["verification"]["raw"].encode(), item["verification"]["identity"], "Original raw63c readback capture")
        commit = json.loads(verification["commit_response_utf8"])
        file_result = verification["file_response"]
        if (item["index"] != index or item["source"] != source_pin
                or item["identity"] != provider["original_binding_identity"]
                or item["commit"] != provider["original_binding_commit"]
                or capture["request"] != args or capture["original_response"] != response
                or capture["binding_identity"] != provider["original_binding_identity"]
                or verification["original_capture"] != item["capture"]["identity"]
                or verification["binding"] != provider["original_binding_identity"]
                or verification["binding_utf8"].encode() != binding_raw
                or verification["exact_one_added_file"] is not True
                or verification["original_success_response_preserved"] is not True
                or file_result.get("isError") is not False
                or file_result["structuredContent"]["encoding"] != "utf-8"
                or file_result["structuredContent"]["sha"] != provider["original_binding_identity"]["git_blob"]
                or file_result["structuredContent"]["content"].encode() != binding_raw):
            raise RuntimeError("Original raw63c create-only call and exact file readback differ")
        block, _ = pinned_json(provider["original_admission"], "Original raw63c exact admission")
        gate, _ = pinned_json(provider["original_stage_qualification"], "Original raw63c exact pre-entry stage")
        if (gate["frozen_manifest"] != provider["original_manifest"] or gate["controller"] != provider["original_controller"]
                or gate["runtime"] != custody["runtime"] or capture["runtime"] != custody["runtime"]
                or gate["native_claim"] is not False):
            raise RuntimeError("Original raw63c stage qualification differs")
        for name in ("run", "jobs", "artifacts"):
            if json.loads(gate[name]["raw"]) != gate[name]["data"]:
                raise RuntimeError("Original raw63c stage metadata differs from complete captured bytes")
        pre_run, pre_jobs, pre_artifacts = gate["run"]["data"], gate["jobs"]["data"], gate["artifacts"]["data"]
        pre_probe, pre_context = gate["selected_probe"], gate["selected_initial_context"]
    files = commit.get("files", [])
    if (set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original K3 creation is not its exact original success and sole-added commit")
    body = owner["body"]
    checked(body.encode(), provider["original_owner_body"], "Original K3 complete owner body")
    begin, end = "<!-- FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"
    if owner["id"] != 8211901373 or body.count(begin) != 1 or body.count(end) != 1:
        raise RuntimeError("Original K3 owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop:
        raise RuntimeError("Original K3 owner delimiters are reversed")
    if (json.loads(body[start:stop].strip()) != block
            or set(block) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "zero_entry_adoption", "entries"}
            or block["schema"] != "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or type(block["run_attempt"]) is not int or block["run_attempt"] != 1
            or block["head"] != provider["original_head"] or block["manifest"] != provider["original_manifest"]
            or block["zero_entry_adoption"] != original_manifest["zero_entry_continuation_policy"]["pins"]["adoption"]
            or [v["source_git_blob"] for v in block["entries"]] != origin["source_order"]):
        raise RuntimeError("Original K3 typed eight-field manifest admission differs")
    admitted = block["entries"][index - 1]
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted != authority["original_connector_record"]
            or admitted["tool"] != "mcp__codex_apps__github_create_file"
            or admitted["request"] != expected_request or admitted["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_CURRENT_FIRST_ENTRY_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original K3 source admission is not its actual supported create_file authority")
    for name in ("run", "jobs", "artifacts"):
        if json.loads(terminal[name]["raw"]) != terminal[name]["data"]:
            raise RuntimeError("Original K3 terminal metadata differs from captured bytes")
    run, jobs, artifacts = terminal["run"]["data"], terminal["jobs"]["data"], terminal["artifacts"]["data"]
    for recorded_run, recorded_jobs, status in ((pre_run, pre_jobs, "in_progress"), (run, jobs, "completed")):
        if (type(recorded_run["id"]) is not int or recorded_run["id"] != int(provider["original_run_id"])
                or recorded_run["run_attempt"] != 1 or recorded_run["head_sha"] != provider["original_head"]
                or recorded_run["workflow_id"] != provider["original_workflow_id"]
                or recorded_run["path"] != binding["workflow_path"] or recorded_run["head_branch"] != BRANCH
                or recorded_run["repository"]["full_name"] != REPO or recorded_run["event"] != "push"
                or recorded_run["status"] != status or recorded_jobs["total_count"] != 1
                or len(recorded_jobs["jobs"]) != 1 or recorded_jobs["jobs"][0]["id"] != provider["original_job_id"]
                or recorded_jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
                or recorded_jobs["jobs"][0]["name"] != binding["job_name"]
                or recorded_jobs["jobs"][0]["status"] != status):
            raise RuntimeError("Original K3 exact original run and sole job metadata differ")
    if run["conclusion"] != origin["overall_conclusion"] or jobs["jobs"][0]["conclusion"] != origin["overall_conclusion"]:
        raise RuntimeError("Original K3 overall run qualification differs")
    for marker, binding_key, suffix in ((pre_probe, "probe_artifact", "audit-probe"),
                                        (pre_context, "initial_context_artifact", "initial-context-metadata")):
        found_pre = [v for v in pre_artifacts["artifacts"] if v["id"] == binding[binding_key]]
        found_post = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if (len(found_pre) != 1 or len(found_post) != 1 or found_pre[0] != marker or found_post[0] != marker
                or marker["name"] != origin["artifact_prefix"] + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original K3 pre-entry probe/context carrier differs")
    if not continuation:
        if (adoption["schema"] != "FFBA_ACTUAL2_ROOT_NATIVE_ADOPTION_V1"
                or adoption["status"] != "ONE_EXACT_NATIVE_PASS_ONE_STACK_OVERFLOW_REJECTION"
                or adoption["original_run_id"] != int(provider["original_run_id"])
                or adoption["original_job_id"] != provider["original_job_id"] or adoption["run_attempt"] != 1
                or adoption["activation_head"] != provider["original_head"]
                or adoption["manifest"] != provider["original_manifest"] or adoption["controller"] != provider["original_controller"]
                or adoption["source_catalog"] != provider["original_source_catalog"]
                or adoption["creation_custody"] != provider["root_creation_custody"]
                or adoption["terminal_metadata"] != provider["original_terminal_metadata"]
                or adoption["original_endpoint_reads"] != 1 or len(adoption["checks"]) != 48
                or not all(v["passed"] is True for v in adoption["checks"])
                or len(adoption["accepted"]) != 1 or len(adoption["rejected"]) != 1
                or adoption["rejected"][0]["source"]["git_blob"] != origin["source_order"][0]):
            raise RuntimeError("Original5672 adoption must preserve the one-PASS/one-rejection boundary")
        accepted = adoption["accepted"][0]
        if (accepted["module"] != provider["module"] or accepted["source"] != provider["source"]
                or accepted["object"] != provider["object"] or accepted["receipt"] != provider["receipt"]
                or accepted["verification_status"] != PASS or accepted["original_binding"] != provider["original_binding_identity"]
                or accepted["original_binding_commit"] != provider["original_binding_commit"]
                or accepted["source_entry_path"] != path or accepted["entry_kind"] != provider["entry_kind"]
                or accepted["compile_carrier"] != receipt["compile_carrier"]
                or accepted["result_carrier"] != receipt["final_carrier"]
                or accepted["audits"] != provider["recorded_audit_reports"]
                or accepted["source_utf8"] != receipt["exact_source_utf8"]):
            raise RuntimeError("Original5672 complete accepted source/object/current authority differs")
    else:
        if (adoption["schema"] != "FFBA_ROOT_MIXED_FIVE_ORIGINAL_NATIVE_ADOPTION_V1"
                or adoption["status"] != "ADOPT_FIVE_EXACT_COMPILE_KERNEL_IMPORTED_AXIOM_PASSES"
                or adoption["repository"] != REPO or adoption["runtime"] != custody["runtime"]
                or adoption["manifest"] != provider["original_manifest"] or adoption["controller"] != provider["original_controller"]
                or adoption["terminal_metadata"] != provider["original_terminal_metadata"]
                or adoption["terminal_summary"] != provider["original_terminal_summary"]
                or adoption["original_creation_custody"] != provider["root_creation_custody"]
                or adoption["original_admission"] != provider["original_admission"]
                or adoption["original_log_endpoint_reads"] != 1 or len(adoption["checks"]) != 142
                or not all(v["pass"] is True for v in adoption["checks"])
                or len(adoption["selected"]) != 5
                or [v["source"]["git_blob"] for v in adoption["selected"]] != origin["source_order"]
                or any(v["status"] != PASS for v in adoption["selected"])):
            raise RuntimeError("Original raw63c complete mixed-five Root adoption differs")
        accepted = adoption["selected"][index - 1]
        if (accepted["index"] != index or accepted["source"] != provider["source"]
                or accepted["module"] != provider["module"] or accepted["object"] != provider["object"]
                or accepted["receipt"] != provider["receipt"] or accepted["entry_kind"] != provider["entry_kind"]
                or accepted["binding"] != provider["original_binding_identity"]
                or accepted["binding_commit"] != provider["original_binding_commit"]
                or accepted["compile_carrier"] != receipt["compile_carrier"]
                or accepted["final_carrier"] != receipt["final_carrier"]
                or accepted["audits"] != provider["recorded_audit_reports"]):
            raise RuntimeError("Original raw63c exact adopted first-continuation object differs")
        summary, _ = pinned_json(provider["original_terminal_summary"], "Original raw63c final five-PASS summary")
        if (summary["run_id"] != provider["original_run_id"] or summary["head"] != provider["original_head"]
                or len(summary["targets"]) != 5 or summary["usable_provider_count"] != 328
                or summary["accepted_provider_compiles"] != 0 or summary["accepted_provider_replays"] != 0
                or any(v["status"] != PASS or v["verification_status"] != PASS or v["invocations"] != 1
                       for v in summary["targets"])
                or summary["targets"][index - 1]["original_entry"] != entry):
            raise RuntimeError("Original raw63c same-original final summary differs")
        before_each = receipt["continuation_authority_revalidations"]
        if set(before_each) != {"compile", "official_checker", "imported_audit"}:
            raise RuntimeError("Original raw63c before-each-process authority records are incomplete")
        old = entry["original_run_authority"]
        for name, suffix in (("compile", "compile"), ("official_checker", "official-checker"),
                              ("imported_audit", "imported-audit")):
            expected = {
                "source": provider["source"], "original_binding": old["original_binding_identity"],
                "original_binding_commit": old["original_binding_commit"],
                "zero_entry_adoption": provider["original_zero_entry_adoption"],
                "continuation_binding": provider["original_binding_identity"],
                "continuation_commit": provider["original_binding_commit"],
                "runtime": receipt["runtime_integrity_before"], "providers_unchanged": True,
                "local_exclusive_intent_unchanged": True, "current_run_id": provider["original_run_id"],
                "current_head": provider["original_head"], "native_stage_label": "target001-" + suffix,
                "process_not_created_before_this_guard": True}
            if before_each[name] != expected:
                raise RuntimeError("Original raw63c before-process source/authority/runtime guard differs")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [a for a in artifacts["artifacts"] if a["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original K3 carrier metadata is absent or ambiguous")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original K3 exact immutable compile/result carrier differs")
    if (receipt["imported_audit_source_utf8"] != provider["imported_audit_source_utf8"]
            or runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"]
            or runtime["after"] != receipt["runtime_integrity_after"] or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original K3 literal imported audit or derived runtime view differs")
    checked(receipt["imported_audit_source_utf8"].encode(), provider["imported_audit_source_identity"],
            "Original K3 literal imported audit bytes")
    write_json("owned-original-pass/" + source_pin + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_c13_middle_owned_entry(provider, receipt, runtime):
    if provider != C13_MIDDLE_ORIGINAL:
        raise RuntimeError("Only the exact original a196 middle-port copied provider is permitted")
    route, _ = pinned_json(provider["root_file_copy_route"], "Original a196 complete copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original a196 complete creation custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original a196 terminal metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original a196 partial-run adoption")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original a196 frozen manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original a196 exact binding")
    owner_capture, _ = pinned_json(provider["original_owner_response"], "Original a196 full owner response")
    original_context, _ = pinned_json(original_manifest["provider_catalog"], "Original a196 copied319 context")
    entry = receipt["original_entry"]
    expected_route = {
        "schema": "FFBA_C13_MIDDLE_ROOT_BOUND_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "module": provider["module"], "source": provider["source"], "object": provider["object"],
        "imports": provider["imports"], "receipt": provider["receipt"],
        "original_run_id": provider["original_run_id"], "original_job_id": provider["original_job_id"],
        "original_run_attempt": 1, "original_head": provider["original_head"],
        "original_workflow_id": provider["original_workflow_id"],
        "original_manifest": provider["original_manifest"], "original_controller": provider["original_controller"],
        "origin_kind": provider["origin_kind"], "receipt_schema": receipt["schema"],
        "current_entry_schema": binding["schema"], "original_source_index": 1,
        "original_entry": entry, "root_creation_custody": provider["root_creation_custody"],
        "original_terminal_metadata": provider["original_terminal_metadata"],
        "root_native_adoption": provider["root_native_adoption"],
        "original_owner_response": provider["original_owner_response"],
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "runtime_receipt": provider["runtime_receipt"],
        "exact_ordered_audit_names": provider["exact_ordered_audit_names"],
        "exact_ordered_imported_audit_names": provider["exact_ordered_imported_audit_names"],
        "inline_reports": provider["recorded_audit_reports"],
        "imported_reports": provider["recorded_imported_audit_reports"],
        "imported_audit_source_identity": provider["imported_audit_source_identity"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False}
    if any(route.get(k) != v for k, v in expected_route.items()):
        raise RuntimeError("Original a196 source/object/receipt/copy route differs")
    if (original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["provider_catalog"] != C13_MIDDLE_ORIGINAL_PROVIDER_CATALOG
            or original_manifest["source_catalog"] != C13_MIDDLE_ORIGINAL_SOURCE_CATALOG
            or original_manifest["source_selection"]["source_count"] != 5
            or original_manifest["source_selection"]["selected_target_dependencies"] != []
            or original_manifest["provider_policy"]["total_initial_providers"] != 319):
        raise RuntimeError("Original a196 runtime/controller/copied319 context differs")
    rows = original_manifest["source_selection"]["source_order"]
    if (len(rows) != 5 or rows[0]["target_index"] != 1
            or rows[0]["source"] != provider["source"] or rows[0]["module"] != provider["module"]
            or rows[0]["imports"] != provider["imports"]
            or rows[0]["ordered_audits"] != provider["exact_ordered_audit_names"]
            or rows[0]["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"):
        raise RuntimeError("Original a196 source selection differs")
    copied_rows = original_context["accepted_pairs"] + original_context["compiled_proof_providers"]
    copied = {p["module"]: p for p in copied_rows}
    if (len(copied_rows) != 319 or len(copied) != 319
            or len(original_context["accepted_pairs"]) != 311
            or len(original_context["compiled_proof_providers"]) != 8):
        raise RuntimeError("Original a196 copied context cardinality differs")
    plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": module,
             "source": copied[module]["source"], "object": copied[module]["object"]}
            for module in provider["imports"] if module.startswith("P196.")]
    resolved = [{**p, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"} for p in plan]
    current = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]}
    for dep in plan:
        if current[dep["module"]]["source"] != dep["source"] or current[dep["module"]]["object"] != dep["object"]:
            raise RuntimeError("Original a196 direct copied dependency is not the exact current source/object")
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": provider["original_run_id"],
        "run_attempt": 1, "head": provider["original_head"], "workflow_id": provider["original_workflow_id"],
        "workflow_path": original_manifest["workflow_path"], "job_id": provider["original_job_id"],
        "job_name": original_manifest["workflow_job_name"], "owner_anchor": 8211901373,
        "claim_marker": original_manifest["claim_marker"], "manifest": provider["original_manifest"],
        "controller": provider["original_controller"], "source_catalog": original_manifest["source_catalog"],
        "provider_catalog": original_manifest["provider_catalog"], "module": provider["module"],
        "source": provider["source"], "ordered_audits": provider["exact_ordered_audit_names"],
        "verification_scope": "PUBLIC_THEOREM_AUDITS", "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
        "max_original_compiler_entries": 1, "global_entry_path": path,
        "probe_artifact": 18373558557, "initial_context_artifact": 18373678319,
        "direct_project_dependency_plan": plan,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True}
    if (binding != expected_binding or type(binding["run_id"]) is not str or binding != entry["binding"]
            or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != BRANCH
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["source_catalog_index"] != 0 or receipt["source_catalog"] != original_manifest["source_catalog"]
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Original a196 typed binding or first local intent differs")
    activation = custody["activation"]
    if (custody["schema"] != "P196_FRESH5_ORIGINAL_CREATE_FILE_CUSTODY_V1"
            or activation["head"] != provider["original_head"]
            or json.loads(activation["raw"]) != activation["data"]
            or activation["data"]["controller"] != provider["original_controller"]
            or activation["data"]["manifest"] != provider["original_manifest"]
            or activation["data"]["owner_anchor"] != 8211901373
            or activation["data"]["source_git_blobs"] != [v["source"]["git_blob"] for v in rows]
            or activation["data"]["staging_commit"] != activation["parent"]
            or custody["precreation_absence"]["all_absent"] is not True
            or path not in custody["precreation_absence"]["source_paths"]
            or len(custody["attempts"]) != 5 or len(custody["successes"]) != 5
            or len(custody["verified_commits"]) != 5):
        raise RuntimeError("Original a196 activation/precreation/complete creation custody differs")
    checked(activation["raw"].encode(), activation["identity"], "Original a196 activation bytes")
    item, attempt, verified = custody["successes"][0], custody["attempts"][0], custody["verified_commits"][0]
    args, response = item["request"], item["response"]
    if (item["source"] != provider["source"]["git_blob"] or item["index"] != 1
            or item["binding_identity"] != provider["original_binding_identity"] or item["binding_path"] != path
            or item["commit"] != provider["original_binding_commit"]
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or attempt["source"] != item["source"] or attempt["index"] != 1
            or attempt["disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or attempt["request"] != args or attempt["response"] != response
            or verified["source"] != item["source"] or verified["index"] != 1
            or verified["commit"] != provider["original_binding_commit"]
            or verified["single_added_file_verified"] is not True
            or verified["full_commit_response"].get("isError") is not False
            or verified["binding_response"].get("isError") is not False
            or verified["binding_response"]["structuredContent"]["content"].encode() != binding_raw):
        raise RuntimeError("Original a196 create-only request/success/full readback differs")
    commit = json.loads(verified["full_commit_response"]["structuredContent"]["content"])
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"]
            or [p["sha"] for p in commit.get("parents", [])] != ["c79dc335e9d3c50021a873b887f8c4726fa6036b"]
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original a196 creation is not the exact sole added source file")
    block = custody["admission"]
    if (set(block) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            or block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or type(block["run_id"]) is not str or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"] or len(block["entries"]) != 5):
        raise RuntimeError("Original a196 raw seven-field string-run admission differs")
    admitted, authority = block["entries"][0], entry["creation_authority"]
    expected_record = {
        "source_git_blob": provider["source"]["git_blob"], "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                    "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False},
        "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
        "response": {"commit_sha": provider["original_binding_commit"]}}
    if (admitted != expected_record or authority["original_connector_record"] != admitted
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original a196 admission lacks its actual create-only success authority")
    if (owner_capture["schema"] != "P196_ORIGINAL_OWNER_ADMISSION_CUSTODY_V1"
            or owner_capture["request"]["repo_full_name"] != REPO
            or owner_capture["request"]["comment_id"] != 8211901373
            or owner_capture["original_update_response"].get("isError") is not False
            or owner_capture["original_update_response"]["structuredContent"] != {"id": 8211901373}
            or owner_capture["complete_readback_response"].get("isError") is not False):
        raise RuntimeError("Original a196 full owner update/readback authority differs")
    owner = json.loads(owner_capture["complete_readback_response"]["structuredContent"]["content"])
    body = owner["body"]
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    if (owner["id"] != 8211901373 or body != owner_capture["request"]["comment"]
            or body.count(begin) != 1 or body.count(end) != 1):
        raise RuntimeError("Original a196 owner admission is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original a196 raw admission JSON differs")
    gate = custody["actual_metadata"]
    for name in ("original_run_response", "original_job_response", "original_artifact_response"):
        if gate[name].get("isError") is not False:
            raise RuntimeError("Original a196 pre-entry metadata response failed")
    pre_run = json.loads(gate["original_run_response"]["structuredContent"]["content"])
    pre_jobs = json.loads(gate["original_job_response"]["structuredContent"]["content"])
    pre_artifacts = json.loads(gate["original_artifact_response"]["structuredContent"]["content"])
    if (pre_run != gate["run"] or pre_jobs["total_count"] != 1 or pre_jobs["jobs"] != [gate["job"]]
            or type(pre_run["id"]) is not int or pre_run["id"] != int(provider["original_run_id"])
            or pre_run["run_attempt"] != 1 or pre_run["head_sha"] != provider["original_head"]
            or pre_run["status"] != "in_progress" or pre_run["workflow_id"] != provider["original_workflow_id"]
            or pre_run["path"] != binding["workflow_path"]
            or gate["job"]["id"] != provider["original_job_id"]
            or gate["job"]["run_id"] != int(provider["original_run_id"])
            or gate["job"]["name"] != binding["job_name"] or gate["job"]["status"] != "in_progress"
            or gate["metadata"] != {"run_id": provider["original_run_id"], "head": provider["original_head"],
                "workflow_id": provider["original_workflow_id"], "job_id": provider["original_job_id"],
                "probe_artifact": binding["probe_artifact"], "initial_context_artifact": binding["initial_context_artifact"]}):
        raise RuntimeError("Original a196 pre-entry run/job metadata differs")
    if terminal["schema"] != "P196_ORIGINAL_TERMINAL_METADATA_V1" or terminal["original_log_endpoint_reads"] != 1:
        raise RuntimeError("Original a196 terminal metadata qualification differs")
    for name in ("run", "jobs", "artifacts"):
        item = terminal[name]
        if (item["response"].get("isError") is not False
                or json.loads(item["response"]["structuredContent"]["content"]) != item["data"]):
            raise RuntimeError("Original a196 terminal metadata parsed value differs from its complete response")
    run, jobs, artifacts = terminal["run"]["data"], terminal["jobs"]["data"], terminal["artifacts"]["data"]
    if (type(run["id"]) is not int or run["id"] != int(provider["original_run_id"])
            or run["head_sha"] != provider["original_head"] or run["run_attempt"] != 1
            or run["workflow_id"] != binding["workflow_id"] or run["path"] != binding["workflow_path"]
            or run["head_branch"] != BRANCH or run["status"] != "completed" or run["conclusion"] != "failure"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != provider["original_job_id"]
            or jobs["jobs"][0]["run_id"] != int(provider["original_run_id"])
            or jobs["jobs"][0]["name"] != binding["job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"):
        raise RuntimeError("Original a196 failed overall run/sole job qualification differs")
    for gate_key, binding_key, suffix in (("probe", "probe_artifact", "audit-probe"),
                                          ("context", "initial_context_artifact", "initial-context-metadata")):
        marker = gate[gate_key]
        found_pre = [v for v in pre_artifacts["artifacts"] if v["id"] == binding[binding_key]]
        found = [v for v in artifacts["artifacts"] if v["id"] == binding[binding_key]]
        if (len(found_pre) != 1 or found_pre[0] != marker or len(found) != 1 or found[0] != marker
                or marker["name"] != "ffba-ready-supplier-and-raw-five-source-artifact-only-" + provider["original_run_id"] + "-" + suffix
                or marker["expired"] is not False or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original a196 probe/context stage witness differs")
    if (adoption["schema"] != "P196_ROOT_FRESH5_ORIGINAL_TERMINAL_ADOPTION_V1"
            or adoption["status"] != "FOUR_ORIGINAL_SOURCES_ACCEPTED_ONE_ORIGINAL_SOURCE_REJECTED"
            or type(adoption["run"]) is not int or adoption["run"] != int(provider["original_run_id"])
            or adoption["job"] != provider["original_job_id"] or adoption["attempt"] != 1
            or adoption["head"] != provider["original_head"] or adoption["workflow"] != provider["original_workflow_id"]
            or adoption["manifest"] != provider["original_manifest"]
            or adoption["creation_custody"] != provider["root_creation_custody"]
            or adoption["original_owner_full_response"] != provider["original_owner_response"]
            or adoption["original_log_endpoint_reads"] != 1 or adoption["comparisons"] != 125
            or len(adoption["checks"]) != 125 or not all(c["pass"] is True for c in adoption["checks"])
            or adoption["findings"] != [] or [v["index"] for v in adoption["accepted_targets"]] != [1, 2, 3, 4]
            or [v["index"] for v in adoption["rejected_targets"]] != [5]
            or adoption["original_outcome"]["selected_sources"] != [v["source"]["git_blob"] for v in rows]
            or adoption["original_outcome"]["fully_checked_passes"] != 4
            or adoption["original_outcome"]["artifact_verified_passes"] != 4
            or adoption["original_outcome"]["unentered"] != 0):
        raise RuntimeError("Original a196 four-PASS/one-rejection adoption differs")
    adopted = adoption["accepted_targets"][0]
    if (adopted["index"] != 1 or adopted["module"] != provider["module"] or adopted["source"] != provider["source"]
            or adopted["object"] != provider["object"] or adopted["receipt"] != provider["receipt"]
            or adopted["ordered_audits"] != provider["exact_ordered_audit_names"]
            or adopted["binding"] != provider["original_binding_identity"]
            or adopted["binding_commit"] != provider["original_binding_commit"]
            or adopted["compile_carrier"] != receipt["compile_carrier"]
            or adopted["final_carrier"] != receipt["final_carrier"]):
        raise RuntimeError("Original a196 adopted source/object/authority/carriers differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        found = [v for v in artifacts["artifacts"] if v["id"] == carrier["artifact_id"]]
        if len(found) != 1:
            raise RuntimeError("Original a196 carrier metadata is not unique")
        artifact = found[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(provider["original_run_id"])
                or artifact["workflow_run"]["head_sha"] != provider["original_head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != provider["original_run_id"]
                or carrier["head"] != provider["original_head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Original a196 immutable carrier metadata differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original a196 imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original a196 imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"] or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"] or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original a196 runtime view differs from its complete original receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_recent350_owned_entry(provider, receipt, runtime):
    source_id = provider["source"]["git_blob"]
    if provider != RECENT350_ORIGINALS.get(source_id):
        raise RuntimeError("Only five exact original FIVE350/FOUR350 PASS providers are permitted")
    policy = RECENT350_ORIGIN_POLICIES[provider["original_run_id"]]
    route, _ = pinned_json(provider["root_file_copy_route"], "Recent350 complete original copy route")
    custody, _ = pinned_json(policy["creation_custody"], "Recent350 complete original creation custody")
    terminal, _ = pinned_json(policy["terminal_metadata"], "Recent350 original terminal metadata")
    adoption, _ = pinned_json(policy["adoption"], "Recent350 exact partial-run adoption")
    summary, _ = pinned_json(policy["summary"], "Recent350 complete original final summary")
    original_manifest, _ = pinned_json(policy["manifest"], "Recent350 original frozen manifest")
    original_context, _ = pinned_json(policy["provider_catalog"], "Recent350 original copied context")
    original_catalog, _ = pinned_json(policy["source_catalog"], "Recent350 original source catalog")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Recent350 original typed binding")
    owner_capture, _ = pinned_json(policy["owner_response"], "Recent350 actual admitted owner")
    entry = receipt["original_entry"]
    expected_route = {
        "schema": "FFBA_RECENT350_ORIGINAL_PASS_COPY_ROUTE_V1",
        "status": "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY",
        "provider": {k: v for k, v in provider.items() if k != "root_file_copy_route"},
        "original_origin_policy": policy, "original_entry": entry,
        "compile_carrier": receipt["compile_carrier"], "result_carrier": receipt["final_carrier"],
        "runtime_integrity_before": receipt["runtime_integrity_before"],
        "runtime_integrity_after": receipt["runtime_integrity_after"],
        "maximum_total_original_compiler_entries": 1, "accepted_provider_replays": 0,
        "binary_payload_acquired_by_this_lane": False}
    if route != expected_route:
        raise RuntimeError("Recent350 source/object/receipt/original route differs")
    if (original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["repository"] != REPO or original_manifest["branch"] != BRANCH
            or original_manifest["runtime"] != PINNED_RUNTIME or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != policy["controller"]
            or original_manifest["provider_catalog"] != policy["provider_catalog"]
            or original_manifest["source_catalog"] != policy["source_catalog"]
            or original_manifest["source_selection"]["source_count"] != policy["source_count"]
            or original_manifest["source_selection"]["selected_target_dependencies"] != policy["selected_edges"]
            or original_manifest["provider_policy"]["total_initial_providers"] != 350):
        raise RuntimeError("Recent350 original frozen runtime/controller/context differs")
    rows = original_manifest["source_selection"]["source_order"]
    if (len(rows) != policy["source_count"] or [v["source"]["git_blob"] for v in rows] != policy["source_ids"]
            or original_catalog["source_count"] != policy["source_count"]
            or len(original_catalog["sources"]) != policy["source_count"]):
        raise RuntimeError("Recent350 original complete source order differs")
    copied_rows = original_context["accepted_pairs"] + original_context["compiled_proof_providers"]
    copied = {p["module"]: p for p in copied_rows}
    current = {p["module"]: p for p in PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]}
    if (len(copied_rows) != 350 or len(copied) != 350
            or len(original_context["accepted_pairs"]) != 334
            or len(original_context["compiled_proof_providers"]) != 16
            or len(original_context["donors"]) != 17):
        raise RuntimeError("Recent350 original context cardinality differs")
    for old in copied_rows:
        now = current[old["module"]]
        if any(now[k] != old[k] for k in ("source", "object", "imports")):
            raise RuntimeError("Recent350 original copied source/object/import tuple changed")
    index = provider["original_source_index"] - 1
    row, catalog_row = rows[index], original_catalog["sources"][index]
    if (index + 1 not in policy["accepted_indices"] or row["target_index"] != index + 1
            or row["source"] != provider["source"] or row["module"] != provider["module"]
            or row["imports"] != provider["imports"] or row["ordered_audits"] != provider["exact_ordered_audit_names"]
            or row["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
            or provider["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
            or catalog_row["source_identity"] != provider["source"]
            or catalog_row["module"] != provider["module"]
            or catalog_row["full_source_utf8"] != receipt["exact_source_utf8"]
            or catalog_row["imports"] != provider["imports"]
            or catalog_row["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
            or catalog_row["imported_audit_source_utf8"] != receipt["imported_audit_source_utf8"]):
        raise RuntimeError("Recent350 selected original accepted source differs")
    plan, resolved = [], []
    for module in provider["imports"]:
        if not module.startswith("P196."):
            continue
        earlier = [v for v in rows[:index] if v["module"] == module]
        if earlier:
            if len(earlier) != 1:
                raise RuntimeError("Recent350 ambiguous original selected parent")
            parent_row = earlier[0]
            parent = RECENT350_ORIGINALS.get(parent_row["source"]["git_blob"])
            if (parent is None or parent["original_run_id"] != provider["original_run_id"]
                    or parent["original_source_index"] != parent_row["target_index"]
                    or parent["original_source_index"] >= provider["original_source_index"]
                    or current[module] != parent):
                raise RuntimeError("Recent350 selected parent is not the exact current original PASS copy")
            parent_receipt = validate_owned_receipt(parent)
            part = {"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                    "source": parent_row["source"], "target_index": parent_row["target_index"],
                    "ordered_audits": parent_row["ordered_audits"], "verification_scope": "PUBLIC_THEOREM_AUDITS",
                    "required_status": "REQUIRE_FULL_PASS",
                    "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}
            plan.append(part)
            resolved.append({**part, "object": parent["object"],
                "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                "original_binding_commit": parent["original_binding_commit"],
                "final_local_receipt": parent["receipt"],
                "compile_carrier": parent_receipt["compile_carrier"], "final_carrier": parent_receipt["final_carrier"]})
        else:
            old = copied[module]
            if current[module]["source"] != old["source"] or current[module]["object"] != old["object"]:
                raise RuntimeError("Recent350 original direct dependency differs")
            part = {"kind": "COPIED_EXACT_PROVIDER", "module": module,
                    "source": old["source"], "object": old["object"]}
            plan.append(part)
            resolved.append({**part, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
    if policy["family"] == "five":
        if custody["schema"] != "FFBA_FIVE350_ROOT_ORIGINAL_CREATION_CUSTODY_V1":
            raise RuntimeError("Wrong original FIVE350 creation schema")
        successes, admission, owner = custody["original_supported_successes"], custody["rendered_admission"], owner_capture
        pre_run, pre_jobs = custody["original_run"], custody["original_jobs"]
        probe, context = custody["probe"], custody["initial_context"]
        activation = custody["activation"]
        run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
        if (custody["frozen_manifest"] != policy["manifest"]
                or custody["source_absence"]["all_absent"] is not True
                or custody["source_absence"]["paths"] != [GLOBAL_ENTRY_PREFIX + "/" + s + ".json" for s in policy["source_ids"]]):
            raise RuntimeError("Original FIVE350 source absence/frozen manifest differs")
    elif policy["family"] == "four":
        pre, _ = pinned_json(policy["preentry"], "Original FOUR350 preentry metadata")
        if (custody["schema"] != "FFBA_FOUR350_ORIGINAL_CREATION_CUSTODY_V1"
                or type(custody["run"]) is not int or custody["run"] != int(policy["run_id"])
                or custody["job"] != policy["job_id"] or custody["head"] != policy["head"]
                or custody["manifest"] != policy["manifest"] or custody["source_order"] != policy["source_ids"]
                or custody["preentry_metadata"] != policy["preentry"]
                or pre["schema"] != "FFBA_FOUR350_ACTUAL_PREENTRY_METADATA_V1"
                or pre["frozen_manifest"] != policy["manifest"]
                or terminal["actual_owner"] != policy["owner_response"]
                or terminal["actual_admission"] != owner_capture["raw_admission"]):
            raise RuntimeError("Original FOUR350 current run/preentry custody differs")
        for name in ("run", "jobs", "artifacts"):
            item = terminal[name]
            if item["response"].get("isError") is not False or json.loads(item["response"]["structuredContent"]["content"]) != item["data"]:
                raise RuntimeError("Original FOUR350 terminal response/data differs")
        run, jobs, artifacts = terminal["run"]["data"], terminal["jobs"]["data"], terminal["artifacts"]["data"]
        successes, admission, owner = custody["original_successes"], custody["admission"], owner_capture["full_owner"]
        pre_run, pre_jobs, probe, context = pre["run"], pre["jobs"], pre["probe"], pre["context"]
        activation = terminal["activation"]
        if (owner_capture["original_update_response"].get("isError") is not False
                or owner_capture["original_update_response"]["structuredContent"] != {"id": 8211901373}
                or owner_capture["full_readback_response"].get("isError") is not False
                or json.loads(owner_capture["full_readback_response"]["structuredContent"]["content"]) != owner
                or owner_capture["creation_custody"] != policy["creation_custody"]):
            raise RuntimeError("Original FOUR350 full owner update/readback differs")
        checked(custody["raw_admission"].encode(), owner_capture["raw_admission"], "Original FOUR350 admission block")
    else:
        raise RuntimeError("Unknown recent350 original family")
    if (len(successes) != policy["source_count"]
            or [v["source_git_blob"] for v in successes] != policy["source_ids"]):
        raise RuntimeError("Recent350 original create-only success order differs")
    if (type(pre_run["id"]) is not int or pre_run["id"] != int(policy["run_id"])
            or pre_run["run_attempt"] != 1 or pre_run["head_sha"] != policy["head"]
            or pre_run["workflow_id"] != policy["workflow_id"] or pre_run["path"] != original_manifest["workflow_path"]
            or pre_run["status"] != "in_progress" or pre_jobs["total_count"] != 1 or len(pre_jobs["jobs"]) != 1
            or pre_jobs["jobs"][0]["id"] != policy["job_id"]
            or pre_jobs["jobs"][0]["run_id"] != int(policy["run_id"])
            or pre_jobs["jobs"][0]["name"] != original_manifest["workflow_job_name"]
            or pre_jobs["jobs"][0]["status"] != "in_progress"):
        raise RuntimeError("Recent350 original preentry run/job/stage differs")
    checked(activation["raw"].encode(), activation["identity"], "Recent350 original activation bytes")
    if (json.loads(activation["raw"]) != activation["data"] or activation["head"] != policy["head"]
            or activation["data"]["staging_commit"] != activation["parent"]
            or activation["data"]["manifest"] != policy["manifest"]
            or activation["data"]["controller"] != policy["controller"]
            or activation["data"]["source_git_blobs"] != policy["source_ids"]
            or activation["data"]["owner_anchor"] != 8211901373
            or activation["full_commit_response"].get("isError") is not False):
        raise RuntimeError("Recent350 exact original activation differs")
    activated_commit = json.loads(activation["full_commit_response"]["structuredContent"]["content"])
    activated_files = activated_commit.get("files", [])
    if (activated_commit["sha"] != policy["head"]
            or [v["sha"] for v in activated_commit["parents"]] != [activation["parent"]]
            or len(activated_files) != 1 or activated_files[0]["filename"] != activation["path"]
            or activated_files[0]["status"] != "added"
            or activated_files[0]["sha"] != activation["identity"]["git_blob"]):
        raise RuntimeError("Recent350 activation is not the original sole-added child")
    path = GLOBAL_ENTRY_PREFIX + "/" + source_id + ".json"
    expected_binding = {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "repository": REPO, "branch": BRANCH,
        "run_id": policy["run_id"], "run_attempt": 1, "head": policy["head"],
        "workflow_id": policy["workflow_id"], "workflow_path": original_manifest["workflow_path"],
        "job_id": policy["job_id"], "job_name": original_manifest["workflow_job_name"],
        "owner_anchor": 8211901373, "claim_marker": original_manifest["claim_marker"],
        "manifest": policy["manifest"], "controller": policy["controller"],
        "source_catalog": policy["source_catalog"], "provider_catalog": policy["provider_catalog"],
        "module": provider["module"], "source": provider["source"],
        "ordered_audits": provider["exact_ordered_audit_names"], "verification_scope": "PUBLIC_THEOREM_AUDITS",
        "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY", "max_original_compiler_entries": 1,
        "probe_artifact": probe["id"], "initial_context_artifact": context["id"],
        "direct_project_dependency_plan": plan,
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": original_manifest["excluded_prior_source_ids"],
        "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
        "global_entry_path": path}
    if (len(binding) != 31 or binding != expected_binding or type(binding["run_id"]) is not str
            or type(binding["job_id"]) is not int or type(binding["workflow_id"]) is not int
            or binding != entry["binding"] or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or provider["original_binding_path"] != path
            or entry["commit"] != provider["original_binding_commit"] or entry["created_by_this_controller"] is not False
            or entry["repository_write_by_runner"] is not False or entry["readback_complete"] is not True
            or entry["observed_ref"] != BRANCH or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or entry["resolved_project_providers_before_entry"] != resolved
            or receipt["source_catalog_index"] != index or receipt["source_catalog"] != policy["source_catalog"]
            or receipt["root_original_binding_exists"] is not True or receipt["root_original_binding_validated"] is not True
            or receipt["local_exclusive_intent_created"] is not True or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            or any(k in entry for k in ("original_run_authority", "recursive_continuation"))):
        raise RuntimeError("Recent350 original typed binding/exclusive first entry differs")
    item = successes[index]
    args, response, commit = item["arguments"], item["original_response"], item["full_creation_commit"]
    if (item["tool"] != "mcp__codex_apps__github_create_file" or item["source_git_blob"] != source_id
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != BRANCH or args["path"] != path
            or args["content"].encode() != binding_raw or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or item["full_creation_commit_response"].get("isError") is not False
            or json.loads(item["full_creation_commit_response"]["structuredContent"]["content"]) != commit
            or item["file_readback"].get("isError") is not False
            or item["file_readback"]["structuredContent"]["content"].encode() != binding_raw):
        raise RuntimeError("Recent350 original supported create-file success/readback differs")
    files = commit.get("files", [])
    if (commit["sha"] != provider["original_binding_commit"] or len(commit["parents"]) != 1
            or len(files) != 1 or files[0]["filename"] != path or files[0]["status"] != "added"
            or files[0]["sha"] != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Recent350 original create is not an exact sole-added source file")
    if policy["family"] == "four" and item["absence_head"] != commit["parents"][0]["sha"]:
        raise RuntimeError("Original FOUR350 accepted source precreation parent differs")
    if (set(admission) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            or admission["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or admission["repository"] != REPO
            or type(admission["run_id"]) is not str or admission["run_id"] != policy["run_id"]
            or admission["run_attempt"] != 1 or admission["head"] != policy["head"]
            or admission["manifest"] != policy["manifest"] or len(admission["entries"]) != policy["source_count"]):
        raise RuntimeError("Recent350 original typed seven-field admission differs")
    admitted = {
        "source_git_blob": source_id, "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                    "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False},
        "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
        "response": {"commit_sha": provider["original_binding_commit"]}}
    authority = entry["creation_authority"]
    if (admission["entries"][index] != admitted or authority["original_connector_record"] != admitted
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Recent350 original supported creation admission differs")
    begin, end = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->", "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    body = owner["body"]
    if owner["id"] != 8211901373 or body.count(begin) != 1 or body.count(end) != 1:
        raise RuntimeError("Recent350 actual admitted owner block is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != admission:
        raise RuntimeError("Recent350 actual owner admission object differs")
    if policy["family"] == "four":
        raw_block = custody["raw_admission"]
        if (raw_block.count(begin) != 1 or raw_block.count(end) != 1
                or json.loads(raw_block[raw_block.index(begin) + len(begin):raw_block.index(end)].strip()) != admission):
            raise RuntimeError("Original FOUR350 preserved raw admission differs")
    if (terminal["schema"] != policy["terminal_schema"]
            or (policy["family"] == "five" and terminal["original_log_endpoint_reads"] != 1)
            or type(run["id"]) is not int or run["id"] != int(policy["run_id"])
            or run["head_sha"] != policy["head"] or run["head_branch"] != BRANCH or run["run_attempt"] != 1
            or run["workflow_id"] != policy["workflow_id"] or run["path"] != original_manifest["workflow_path"]
            or run["status"] != "completed" or run["conclusion"] != "failure"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != policy["job_id"] or jobs["jobs"][0]["run_id"] != int(policy["run_id"])
            or jobs["jobs"][0]["name"] != original_manifest["workflow_job_name"]
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"):
        raise RuntimeError("Recent350 original completed partial-success run/job differs")
    for marker, suffix in ((probe, "audit-probe"), (context, "initial-context-metadata")):
        matches = [a for a in artifacts["artifacts"] if a["id"] == marker["id"]]
        if (len(matches) != 1 or matches[0] != marker or marker["expired"] is not False
                or marker["name"] != policy["artifact_prefix"] + "-" + policy["run_id"] + "-" + suffix
                or type(marker["workflow_run"]["id"]) is not int
                or marker["workflow_run"]["id"] != int(policy["run_id"])
                or marker["workflow_run"]["head_sha"] != policy["head"]):
            raise RuntimeError("Recent350 original probe/context stage witness differs")
    if (adoption["schema"] != policy["adoption_schema"] or adoption["status"] != policy["adoption_status"]
            or type(adoption["run"]) is not int or adoption["run"] != int(policy["run_id"])
            or adoption["run_attempt"] != 1 or adoption["job"] != policy["job_id"] or adoption["head"] != policy["head"]
            or adoption["original_log_endpoint_reads"] != 1 or adoption["creation_custody"] != policy["creation_custody"]
            or adoption["frozen_manifest"] != policy["manifest"] or adoption["controller"] != policy["controller"]
            or adoption["terminal_metadata"] != policy["terminal_metadata"] or adoption["terminal_summary"] != policy["summary"]
            or len(adoption["checks"]) != policy["adoption_checks"] or not all(v["pass"] is True for v in adoption["checks"])
            or [v["source"]["git_blob"] for v in adoption["results"]] != policy["source_ids"]
            or [v["status"] for v in adoption["results"]] != policy["statuses"]
            or [v["invocations"] for v in adoption["results"]] != policy["invocations"]
            or [v["index"] for v in adoption["results"] if v["status"] == PASS] != policy["accepted_indices"]
            or any(v["object"] is not None for v in adoption["results"] if v["status"] != PASS)):
        raise RuntimeError("Recent350 original partial adoption/held-rejected boundary differs")
    if (summary["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            or summary["run_id"] != policy["run_id"] or summary["head"] != policy["head"] or summary["branch"] != BRANCH
            or summary["status"] != policy["summary_status"] or summary["accepted_provider_compiles"] != 0
            or summary["accepted_provider_replays"] != 0 or summary["usable_provider_count"] != policy["usable_provider_count"]
            or summary["verified_public_theorem_audits"] != policy["public_audits"]
            or [v["source"]["git_blob"] for v in summary["targets"]] != policy["source_ids"]
            or [v["status"] for v in summary["targets"]] != policy["statuses"]
            or [v["invocations"] for v in summary["targets"]] != policy["invocations"]
            or summary["targets"][index]["original_entry"] != entry):
        raise RuntimeError("Recent350 original complete terminal summary differs")
    adopted = adoption["results"][index]
    if (adopted["index"] != index + 1 or adopted["module"] != provider["module"]
            or adopted["source"] != provider["source"] or adopted["object"] != provider["object"]
            or adopted["receipt"] != provider["receipt"] or adopted["status"] != PASS or adopted["invocations"] != 1
            or adopted["ordered_audits"] != (provider["recorded_audit_reports"]
                if policy["family"] == "five" else provider["exact_ordered_audit_names"])
            or adopted["original_binding"] != provider["original_binding_identity"]
            or adopted["original_binding_commit"] != provider["original_binding_commit"]
            or adopted["source_entry_path"] != path or adopted["source_utf8"] != receipt["exact_source_utf8"]
            or adopted["compile_carrier"] != receipt["compile_carrier"] or adopted["result_carrier"] != receipt["final_carrier"]):
        raise RuntimeError("Recent350 exact adopted PASS source/object/binding/carriers differ")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        matches = [a for a in artifacts["artifacts"] if a["id"] == carrier["artifact_id"]]
        if len(matches) != 1:
            raise RuntimeError("Recent350 original carrier metadata is not unique")
        artifact = matches[0]
        if (artifact["name"] != carrier["artifact_name"] or artifact["expired"] is not False
                or type(artifact["workflow_run"]["id"]) is not int
                or artifact["workflow_run"]["id"] != int(policy["run_id"])
                or artifact["workflow_run"]["head_sha"] != policy["head"]
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or type(carrier["run"]) is not str or carrier["run"] != policy["run_id"]
                or carrier["head"] != policy["head"] or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
            raise RuntimeError("Recent350 original immutable carrier identity differs")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Recent350 original imported audit text differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Recent350 original imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"]
            or runtime["after"] != receipt["runtime_integrity_after"] or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Recent350 runtime view differs from complete original receipt")
    write_json("owned-original-pass/" + source_id + "-copy-route.json", route)
    return runtime["before"]["checker_identity"]


def validate_owned_receipt(provider):
    allowed_originals = {
        "edcce14e0af076c2d5d8c876a9251729c6516537": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
            "b594bbac49a92e83f804256318dbc9b1b7cc0474",
            18364151962,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase64_phase68_forced_twelve",
                "UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_high_head_cases",
                "UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_eighteen_state_eight_impossible",
                "UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_phase64_returning_trace"
            ]
        ],
        "d94580f2fe56d20132962fc08a72745f004ffe13": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
            "f424692b229163106e6b39078617dd1586fa64d2",
            18364383083,
            "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_zero_impossible",
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_positive"
            ]
        ],
        "6fed135d1314f574562b7ccf6e09a63568a85221": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
            "d3fe8156431a3eb6392b9924c3295503099d7c98",
            18362839768,
            "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenLateRecurrence.phase53_seventeen_positive_late_recurrence"
            ]
        ],
        "5110fb8ccc79ad18f9d7c4007be689e5e12021e2": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
            "3c12b9e0a3c3d2dfc78fb44babce1e16670f9084",
            18364292334,
            "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_recurrence_third_zero",
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_four_row_recurrence"
            ]
        ],
        "3a45701c54ebb8201a4501f3983a273109fb53cd": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenSecondPositive",
            "64f059f5e5f27efcafff4a160c5fd336f4fa5c69",
            18364587714,
            "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenSecondPositive.phase53_seventeen_recurrence_second_positive",
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenSecondPositive.phase53_seventeen_two_row_recurrence"
            ]
        ],
        "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree",
            "648ee7f9ef2e30355d4ae493d93306d0f11fd2f4",
            18363827867,
            "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseSixtyOneThirteenStateThree.phase61_thirteen_state_three_reverse_one_impossible",
                "UniformCapLeftTailDynamics.PhaseSixtyOneThirteenStateThree.phase61_thirteen_state_three_reverse_zero"
            ]
        ]
    }
    allowed_originals.update({
        "a374e33c8388147f47f32129a546e54163b4c873": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyNineSeventyFiveCollar",
            "de61e12db2cd11e1e3847436cc4ad74d75807963",
            18369449559,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseSixtyNineSeventyFiveCollar.phase69_phase75_returning_trace",
                "UniformCapLeftTailDynamics.PhaseSixtyNineSeventyFiveCollar.phase69_state_seven_head_cases",
                "UniformCapLeftTailDynamics.PhaseSixtyNineSeventyFiveCollar.phase65_phase75_tail_restriction"
            ]
        ],
        "f493f640ff10c43a87e3fde5edd769f46df2f35c": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows",
            "f16884c1d3a3b3cd4b52643383b1162c02053dd9",
            18376355259,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseSixtyThreeEightFutureRows.phase63_eight_existing_future_rows",
                "UniformCapLeftTailDynamics.PhaseSixtyThreeEightFutureRows.phase63_eight_future_rows"
            ]
        ]
    })
    allowed_originals.update({
        "eb39640d04a0918135fbc1d82389f1fba92dd109": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourNineFollowingRows",
            "0e294cbf605cee4e32fca439893e44981f5db118",
            18381351164,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyFourNineFollowingRows.phase54_56_58_nine_following_rows"
            ]
        ],
        "f6f0e25e69a4c00faef20b25cbc2997270bf0a37": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtySixtyTwoNineImageObstruction",
            "6f690f8b9dc53010a6c8a3a1db6a41dc2fd31622",
            18380299768,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseSixtySixtyTwoNineImageObstruction.phase60_phase62_nine_image_positive_impossible"
            ]
        ],
        "89e95cff67fb524738997c174733d2666ea25b79": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourFollowingNineEleven",
            "5ff87fa8b38d7ca7fad89b7a6c233111049e3904",
            18381046217,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyFourFollowingNineEleven.phase54_phase56_state_zero_positive_heads",
                "UniformCapLeftTailDynamics.PhaseFiftyFourFollowingNineEleven.phase60_twelve_zero_reverse_impossible",
                "UniformCapLeftTailDynamics.PhaseFiftyFourFollowingNineEleven.phase58_one_phase60_forces_eleven"
            ]
        ],
        "0eb4271719492802d0a05c5959af91a69dd622fb": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtySixtySixElevenNines",
            "809d0404ced5771d9cac63835253bba0247c68a3",
            18381515193,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseSixtySixtySixElevenNines.phase60_phase66_eleven_forces_nine",
                "UniformCapLeftTailDynamics.PhaseSixtySixtySixElevenNines.state_nine_nine_tail"
            ]
        ]
    })
    allowed_originals.update({
        "887c3fdae0863a22aeff4f4e41b19fc2b456e048": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix",
            "61d2adaa58731e83c184d5dd827a1b2913e53a9b",
            18368253957,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenEarlierPrefix.phase53_seventeen_phase51_complete_prefix"
            ]
        ],
        "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFortyNineStateTwo",
            "a17458412386b1b9fbd804c5142b8112eb118fe6",
            18384331264,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_state_two",
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.phase49_seven_four_zero_impossible",
                "UniformCapLeftTailDynamics.PhaseFortyEightFortyNineStateTwo.returning_phase49_seven_four_impossible"
            ]
        ],
        "5672a02bac9dea8ea9fe4846911528f4b3a2b061": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight",
            "3a82ae29f63b64026d8dc84a592b990da8b7d83e",
            18385268971,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Eight.phase51_prefix_forces_phase49_eight"
            ]
        ],
        "63c62139734f4a57aaf8603ff912e3fc17e3ec13": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage",
            "fff7b2d55a0e4338919e781906e423e5fc8022f7",
            18388661367,
            "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_head_eight_fourteen_thirteen_preimage",
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_first_impossible",
                "UniformCapLeftTailDynamics.PhaseFiftyFourteenThirteenPreimage.phase50_original_state_c9_large_second_impossible"
            ]
        ]
    })
    allowed_originals.update({
        "b91d4bd5bd5048472b83c27d15ff5de813f6dd21": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar",
            "639f8a56bd738e1562e1f012cd240c75eca885b3",
            18367499745,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenHeadSeventeenCollar.phase53_seventeen_head17_collar"
            ]
        ],
        "a19644906bf08a267956e5a8df2dbac809db615c": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction",
            "f1184cd704e8818cbe59aa925b3e05f5930c7f07",
            18373932209,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenMiddlePortObstruction.phase53_head17_middle_extreme_rows_excluded"
            ]
        ],
        "f03e694cdc1ef8bdead7fbc269234811121f155e": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion",
            "83f08f84184b45b4db45c70ad63e647469969240",
            18394631556,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_eight_state_six_impossible",
                "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_eight_impossible",
                "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.phase48_fifteen_small_state_six_impossible",
                "UniformCapLeftTailDynamics.PhaseFortyEightOriginalK7FifteenEightExclusion.returning_phase47_eight_phase49_fifteen_small_impossible"
            ]
        ],
        "56d3f757699fd75621676ded94d27dae638fa2af": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion",
            "352a945a1d2423379beed52c5d6f121331d3b364",
            18395015678,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase50_original_state_seven_large_preimage",
                "UniformCapLeftTailDynamics.PhaseFiftySevenLargeOriginalK7Exclusion.phase51_seven_large_second_original_history_impossible"
            ]
        ],
        "335ecf41e3e878bb880b1a086cb21c1fe981e6ba": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve",
            "2cda71e2cb2cb83e29dcec9b088201681168c913",
            18394174273,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.phase49_twelve_from_complete_prefix",
                "UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenPhase49Twelve.returning_phase53_seventeen_phase49_twelve"
            ]
        ],
        "2cee1fe787c640cd344a5c6a60298acdd9bef0f2": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight",
            "8b2e06de5ea437a22cda811e43569d8b786b7d19",
            18396300494,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.phase48_three_twelve_positive_following_eight",
                "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.seven_eight_twelve_positive_following_phase47_eight",
                "UniformCapLeftTailDynamics.PhaseFortyEightTwelvePositiveFollowingEight.returning_phase49_twelve_positive_following_phase47_eight"
            ]
        ],
        "21f3ee2b15a5970ec31f16de9f2bd4fa84d29070": [
            "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveZeroFollowingFourThree",
            "c22655ca9ee3a2e139f32c6baf81e14e1d8cb8f7",
            18396451137,
            "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            [
                "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.phase48_zero_following_twelve_fifteen_preimage",
                "UniformCapLeftTailDynamics.PhaseFortyEightTwelveZeroFollowingFourThree.returning_phase49_twelve_fifteen_zero_following_source_four_three"
            ]
        ]
    })
    expected = allowed_originals.get(provider["source"]["git_blob"])
    binding = (provider["module"], provider["receipt"]["git_blob"],
               provider["compile_artifact"]["artifact_id"])
    if expected is None or binding != tuple(expected[:3]):
        raise RuntimeError("Only the twenty-three exact original FULL PASS copied providers are permitted")
    receipt, _ = pinned_json(provider["receipt"], "Exact original complete PASS receipt")
    runtime, _ = pinned_json(provider["runtime_receipt"], "Exact original runtime receipt")
    if receipt["schema"] != expected[3] or provider["receipt_schema"] != expected[3] or receipt["module"] != provider["module"]:
        raise RuntimeError("Original PASS schema or module differs")
    if (receipt["status"] != PASS or receipt["verification_status"] != PASS or receipt["invocations"] != 1
            or receipt["source_entry_claim_created"] is not True
            or receipt["compile_preserved_before_checker"] is not True
            or receipt["provider_source_objects_unchanged"] is not True
            or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0):
        raise RuntimeError("Original provider lacks complete immutable three-gate PASS")
    for key, expected_identity in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(receipt[key], expected_identity, "Original provider " + key)
    if receipt["imports"] != provider["imports"] or receipt["source_commit"] != provider["original_head"]:
        raise RuntimeError("Original provider imports or head differ")
    original_checker = (validate_recent350_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY"
                        else validate_c13_middle_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "FRESH_C13_MIDDLE_V2_ROOT_FILE_ORIGINAL_ENTRY"
                        else validate_k3_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] in ("ACTUAL2_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY", "RAW6_FIRST_CONTINUATION_V2_ORIGINAL_PASS")
                        else validate_frontier_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "ORIGINAL_C9_FRONTIER_V2_ROOT_FILE_FIRST_ENTRY"
                        else validate_repair6_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "FRESH_REPAIR6_V2_ROOT_FILE_ORIGINAL_ENTRY"
                        else validate_nine_eleven_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "FRESH_NINE_ELEVEN_V2_ROOT_FILE_ORIGINAL_ENTRY"
                        else validate_next5_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "FRESH_NEXT5_V2_ROOT_FILE_ORIGINAL_ENTRY"
                        else validate_repair3_owned_entry(provider, receipt, runtime)
                        if provider["origin_kind"] == "FRESH_REPAIR3_V2_ROOT_FILE_ORIGINAL_ENTRY"
                        else validate_root_file_owned_entry(provider, receipt, runtime))
    for key in ("runtime_integrity_before", "runtime_integrity_after"):
        bound = receipt[key]
        if (bound["status"] != "EXACT" or bound["standard_object_count"] != 1471
                or bound["standard_catalog"] != M["standard_object_catalog"]
                or bound["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or bound["checker_identity"] != original_checker):
            raise RuntimeError("Original provider runtime integrity is incomplete")
    versions = receipt["object_versions"]
    if not versions or versions[0]["stage"] != "compile":
        raise RuntimeError("Original compiled object capture is absent")
    for version in versions:
        identity_fields_match(version["identity"], provider["object"], "Captured original object")
    if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original provider stages are incomplete")
    streams, outputs = {}, {}
    for key, stage in receipt["stages"].items():
        if (stage["exit_code"] != 0 or stage["wall_timeout"] or stage["status"] != "COLLECTED"
                or stage["process_created"] is not True):
            raise RuntimeError("Original provider stage failed: " + key)
        output = dict(stage)
        for stream in ("stdout", "stderr"):
            pin = stage[stream + "_identity"]
            if pin["git_blob"] not in streams:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Original stage " + stream)
                streams[pin["git_blob"]] = raw.decode()
            output[stream] = streams[pin["git_blob"]]
        outputs[key] = output
    if "replaying " + provider["module"] not in outputs["official_checker"]["stdout"]:
        raise RuntimeError("Original checker module output differs")
    inline_names = provider["exact_ordered_audit_names"]
    inline_reports = provider["recorded_audit_reports"]
    imported_names, imported_reports = inline_names, inline_reports
    if (inline_names != expected[4]
            or provider["exact_ordered_imported_audit_names"] != inline_names
            or provider["recorded_imported_audit_reports"] != inline_reports
            or provider["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or receipt["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or receipt["expected_public_theorem_audits"] != len(inline_names)
            or receipt["expected_imported_axiom_reports"] != len(inline_names)
            or receipt["expected_existing_api_type_checks"] != []
            or receipt["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"):
        raise RuntimeError("Exact original actual17 public inline/imported audit scope differs")
    checked(receipt["exact_source_utf8"].encode(), provider["source"], "Exact original actual17 source bytes")
    for key, stage, names, reports in (
            ("inline_axiom_audit", "compile", inline_names, inline_reports),
            ("imported_axiom_audit", "imported_axiom_audit", imported_names, imported_reports)):
        audit = receipt[key]
        actual = audit_output(outputs[stage], names)
        if (audit["passed"] is not True or not actual["passed"]
                or actual["reports"] != reports or audit["reports"] != actual["reports"]
                or audit["expected"] != names):
            raise RuntimeError("Original ordered provider audits differ")
        validate_old_audit(actual["reports"], names)
    carrier, donor = receipt["compile_carrier"], provider["compile_artifact"]
    if (carrier["artifact_id"] != donor["artifact_id"] or carrier["artifact_name"] != donor["artifact_name"]
            or str(carrier["run"]) != str(donor["run"]) or carrier["head"] != donor["head"]
            or carrier["outer_archive"] != donor["outer_archive"] or carrier["package"] != donor["inner_archive"]
            or carrier["package_member"] != donor["inner_archive_member_suffix"]):
        raise RuntimeError("Original emitted-object carrier differs")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-final-receipt.json", receipt)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-runtime-receipt.json", runtime)
    return receipt

def hydrate_providers():
    archives = {}
    restoration = []
    try:
        for donor in PROVIDERS["donors"]:
            outer_path = download_exact_donor(donor)
            with zipfile.ZipFile(outer_path) as outer:
                if donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".zip")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = zipfile.ZipFile(inner_path)
                elif donor["kind"] == "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ":
                    inner_path = ROOT / ("inner-" + donor["donor_id"] + ".tar.gz")
                    unique_zip_member(outer, donor["inner_archive_member_suffix"], donor["inner_archive"], inner_path)
                    archives[donor["donor_id"]] = tarfile.open(inner_path, "r:gz")
                else:
                    raise RuntimeError("Unsupported immutable original donor")
        for provider in PROVIDERS["accepted_pairs"]:
            archive = archives[provider["donor_id"]]
            source = unique_zip_member(archive, provider["source_member_suffix"], provider["source"])
            obj = unique_zip_member(archive, provider["object_member_suffix"], provider["object"])
            restoration.append(install_provider(
                provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
                {"kind": "UNCHANGED_ACCEPTED_PAIR", "authority": provider["accepted_authority"],
                 "donor_id": provider["donor_id"], "no_compile": True, "no_replay": True}))
        for provider in PROVIDERS["compiled_proof_providers"]:
            receipt = validate_owned_receipt(provider)
            source, obj = original_compile_payload(provider, receipt, archives[provider["donor_id"]])
            restoration.append(install_provider(
                provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
                {"kind": "UNCHANGED_ORIGINAL_THREE_GATE_PASS",
                 "receipt": provider["receipt"], "runtime_receipt": provider["runtime_receipt"],
                 "literal_recorded_status": provider["recorded_status"],
                 "compile_artifact": provider["compile_artifact"],
                 "official_checker_claim": provider["official_checker_claim"],
                 "verification_scope": provider.get("verification_scope", "PUBLIC_THEOREM_AUDITS"),
                 "source_inline_audit_count": len(provider["exact_ordered_audit_names"]),
                 "imported_api_type_checks": provider.get("imported_type_check_names", []),
                 "no_compile": True, "no_replay": True}))
    finally:
        for archive in archives.values():
            archive.close()
    if len(PROVIDER_PINS) != 357 or len(INITIAL_PROVIDER_MODULES) != 357:
        raise RuntimeError("Exact357 accepted/original-PASS copy-only context is incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "FFBA_HEAD17_HEAD13_RESTORED_PROVIDER_CONTEXT_V1",
        "accepted": 334, "owned_actual_PASS": 23, "native_inline_only": 0, "installed": restoration,
        "excluded_cache_pairs": "Every cache member outside the exact334 accepted descriptors.",
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
    })
    return restoration


def build_imported_audit(target):
    canonical = target["verification_scope"] == "EXISTING_CANONICAL_SOURCE_VALIDATION"
    bindings = target["imported_api_bindings"] if canonical else target["audit_bindings"]
    if len(bindings) != target["expected_imported_audit_count"]:
        raise RuntimeError("Imported audit binding count changed")
    if canonical and (target["audit_bindings"] or target["expected_audit_count"] != 0):
        raise RuntimeError("Canonical source inline audits must remain zero")
    lines = ["import " + target["module"]]
    if any(b["declaration_visibility"] == "private" for b in bindings):
        lines += ["import Lean.Elab.Print", "import Lean.PrivateName"]
    lines.append("")
    for binding in bindings:
        user = binding["user_qualified_name"]
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", user):
            raise RuntimeError("Unsupported literal audit identifier")
        if binding["declaration_visibility"] == "private":
            if canonical:
                raise RuntimeError("Canonical API audit must be an explicit public declaration")
            construction = binding["name_construction"]
            if (construction["api"] != "Lean.mkPrivateNameCore"
                    or construction["main_module"] != target["module"]
                    or construction["private_prefix_numeric_component"] != 0
                    or construction["user_name"] != user):
                raise RuntimeError("Changed private-name construction")
            expected = "_private." + target["module"] + ".0." + user
            command = binding["imported_command_name"]
            if not re.fullmatch(r"ffbaWholeCPrivateAudit[0-9]+_[0-9]+", command):
                raise RuntimeError("Invalid private audit command")

            lines += ['macro "' + command + '" : command => do',
                      "  let id := Lean.mkIdent (Lean.mkPrivateNameCore `" + target["module"] + " `" + user + ")",
                      "  `(#print axioms $id:ident)", command, ""]
        elif binding["declaration_visibility"] == "public":
            expected = user
            if canonical:
                if binding["type_check_command"] != "#check @" + expected:
                    raise RuntimeError("Changed canonical imported type check")
                lines.append("#check @" + expected)
            lines += ["#print axioms " + expected, ""]
        else:
            raise RuntimeError("Unresolved audit visibility")
        if binding["qualified_name"] != expected:
            raise RuntimeError("Changed resolved audit name")
    text = "\n".join(lines)
    if text != target["imported_audit_source_utf8"]:
        raise RuntimeError("Imported audit differs from the reviewed literal template")
    checked(text.encode(), target["imported_audit_source_identity"], "Pinned imported audit")
    if [b["qualified_name"] for b in bindings] != target["exact_ordered_imported_audit_names"]:
        raise RuntimeError("Resolved imported audit ordering changed")
    if canonical and target["imported_type_check_names"] != target["exact_ordered_imported_audit_names"]:
        raise RuntimeError("Canonical imported type checks differ from axiom endpoints")
    return text


class EntryBudgetReached(RuntimeError):
    pass

def configure_deadline():
    global JOB_DEADLINE, ENTRY_CUTOFF, ACTUAL_JOB
    jobs = api("/actions/runs/" + RUN + "/attempts/1/jobs?per_page=100")
    matches = [j for j in jobs["jobs"] if j["name"] == M["workflow_job_name"]]
    if len(matches) != 1 or not matches[0].get("started_at") or matches[0]["head_sha"] != HEAD:
        raise RuntimeError("Cannot bind the actual current job start")
    ACTUAL_JOB = matches[0]
    start = datetime.datetime.fromisoformat(ACTUAL_JOB["started_at"].replace("Z", "+00:00")).timestamp()
    if M["cohort_budget_seconds"] != 19800 or M["job_timeout_seconds"] != 21600:
        raise RuntimeError("Changed reviewed job and cohort wall budgets")
    JOB_DEADLINE = start + M["cohort_budget_seconds"]
    upload = M["preservation"]["transport_seconds"] + 110
    final_reserve = upload + 300
    target_reserve = 3 * 1200 + 2 * upload + 120 + 120
    ENTRY_CUTOFF = JOB_DEADLINE - target_reserve - final_reserve
    write_json("deadline.json", {
        "actual_job": ACTUAL_JOB["id"], "job_started_at": ACTUAL_JOB["started_at"],
        "cohort_deadline_epoch": JOB_DEADLINE, "source_entry_cutoff_epoch": ENTRY_CUTOFF,
        "target_reserve_seconds": target_reserve, "final_reserve_seconds": final_reserve,
        "per_native_process_seconds": 1200, "repository_publication_processes": 0,
        "root_binding_wait_seconds": 600, "root_binding_max_polls": 20,
        "per_metadata_transaction_seconds": 120,
    })


def require_entry_budget():
    network_allowed()
    if (STOP_SIGNAL is not None or time.time() >= ENTRY_CUTOFF
            or API_REQUESTS + 150 > 750):
        raise EntryBudgetReached("No source entry: insufficient complete-target and final-preservation budget")


def preflight():
    global CATALOG, PROVIDERS, TARGETS, STANDARD_FILES
    if (os.environ.get("GITHUB_EVENT_NAME") != "push"
            or os.environ.get("GITHUB_RUN_ATTEMPT") != "1"
            or os.environ.get("GITHUB_REPOSITORY") != REPO
            or os.environ.get("GITHUB_REF_NAME") != BRANCH):
        raise RuntimeError("Only the exact original main ACTIVATE push is permitted")
    if M["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_MANIFEST_V1" or M["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION":
        raise RuntimeError("Manifest is not the exact frozen authorization")
    if (M["repository"] != REPO or M["branch"] != BRANCH or M["prefix"] != PREFIX
            or M["owner_anchor"] != OWNER_ANCHOR or M["claim_marker"] != CLAIM_MARKER):
        raise RuntimeError("Manifest ownership boundary differs")
    if M["runtime"] != PINNED_RUNTIME or M["checker"] != PINNED_CHECKER or M["limits"] != PINNED_LIMITS:
        raise RuntimeError("Original runtime/checker/limit semantics changed")
    if M["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Changed exact axiom allowlist")
    if (M["publication_transport"] != "OFFICIAL_IMMUTABLE_ARTIFACTS_ONLY_NO_REPOSITORY_MUTATIONS"
            or M["repository_api_mutations"] != 0 or M["maximum_artifacts"] != 16
            or M["root_binding_policy"] != "ROOT_CONNECTOR_CREATE_ONLY_FILE_ACTUAL_RUN_ATTEMPT_HEAD_JOB_MANIFEST_SOURCE"
            or M["root_binding_wait_seconds"] != 600 or M["root_binding_max_polls"] != 20):
        raise RuntimeError("Read-only source-entry/preservation policy differs")
    if (M["unentered_original_admissions"] != [] or tuple(M["excluded_prior_source_ids"]) != EXCLUDED_PRIOR_SOURCES
            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX
            or M["prior_source_current_disposition"] != "SIX_FRESH_K7_C11_SOURCES_THREE_DEPENDENCY_EDGES_ALL_ORIGINAL_BINDINGS_HELD_NO_ACCEPTED_REPLAY"):
        raise RuntimeError("Excluded prior sources must not be admitted to this cohort")
    checked(Path(__file__).read_bytes(), M["controller_identity"], "Reviewed controller")
    checked(Path(__file__).with_name("entry.js").read_bytes(), M["launcher_identity"], "Reviewed Node launcher")
    checked(Path(__file__).with_name("action.yml").read_bytes(), M["action_identity"], "Reviewed local action")
    if M["preservation"] != {"retention_days": 90, "retire_owned_branch": False,
                             "transport_seconds": 600, "upload_overwrite": False}:
        raise RuntimeError("Changed finite original artifact-preservation semantics")
    read_only_diagnostic_preflight()
    activation_raw = Path(__file__).with_name("ACTIVATE.json").read_bytes()
    activation = json.loads(activation_raw)
    if activation["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_ACTIVATE_ONLY_V1":
        raise RuntimeError("Wrong separate activation record")
    for key in ("manifest", "controller"):
        if not isinstance(activation[key], dict) or set(activation[key]) != {"bytes", "sha256", "git_blob"}:
            raise RuntimeError("Activation needs a complete exact identity")
    checked(MANIFEST_PATH.read_bytes(), activation["manifest"], "Exact activated manifest")
    checked(Path(__file__).read_bytes(), activation["controller"], "Exact activated controller")
    if tuple(activation["source_git_blobs"]) != TARGET_SOURCES or activation["owner_anchor"] != OWNER_ANCHOR:
        raise RuntimeError("Wrong activated source or owner")
    if not re.fullmatch(r"[0-9a-f]{40}", activation["staging_commit"]):
        raise RuntimeError("Missing exact immutable staging parent")
    head_info = api("/commits/" + HEAD)
    files = head_info.get("files", [])
    if ([p["sha"] for p in head_info["parents"]] != [activation["staging_commit"]]
            or len(files) != 1 or files[0]["filename"] != ACTIVATION_PATH
            or files[0]["status"] != "added" or files[0]["sha"] != ident(activation_raw)["git_blob"]):
        raise RuntimeError("Activation must be the exact one-file child of its staging parent")
    write_json("activation.json", {"activation": activation, "identity": ident(activation_raw),
                                 "commit": HEAD, "staging_parent": activation["staging_commit"]})
    live_claim()
    manifest_identity = ident(MANIFEST_PATH.read_bytes())
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact six-source original K7 C11 catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact357 copied-provider catalog")
    if CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 6 or len(TARGET_SPECS) != 6:
        raise RuntimeError("Exactly six fresh sources with target4 requiring2 and3 and target6 requiring5 same-run FULL PASS are selected")
    accepted = PROVIDERS["accepted_pairs"]
    owned = PROVIDERS["compiled_proof_providers"]
    if (PROVIDERS["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_PROVIDER_CATALOG_V1"
            or len(accepted) != 334 or len(owned) != 23 or PROVIDERS["count"] != 357
            or PROVIDERS["native_inline_providers"] != [] or len(PROVIDERS["donors"]) != 24
            or PROVIDERS["donors"][0]["artifact_id"] != 18295121708
            or PROVIDERS["donors"][0]["donor_id"] != "repair01cache471"
            or PROVIDERS["donors"][0]["kind"] != "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP"):
        raise RuntimeError("Only exact334 accepted pairs, twenty-three original FULL PASS copies and twenty-four original donors are permitted")
    expected_owned = [
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
            "source": {
                "bytes": 53856,
                "git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537",
                "sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d"
            },
            "object": {
                "bytes": 3749080,
                "git_blob": "6e4db4ea77f33049f546757fc0c5e77bfa1ac8f8",
                "sha256": "a35b193c1f9a1bbecd19d9787c9f3935ae6f28456c6a9416d20382e5fe5d20f9"
            },
            "receipt": {
                "bytes": 80151,
                "git_blob": "b594bbac49a92e83f804256318dbc9b1b7cc0474",
                "sha256": "5798dcbab79d92f7ba6cd249710dd5c75f72000ac817515840b635466775f980"
            },
            "origin_kind": "FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-actual17-edcce14e0af0"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
            "source": {
                "bytes": 16453,
                "git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13",
                "sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358"
            },
            "object": {
                "bytes": 3623504,
                "git_blob": "ad445a76903f25e1576cf5ce09b525c7ea4e9322",
                "sha256": "93b83dc301c0fbde59d473e3af30224dc3db31e3f935e779b5d3599ecae42bec"
            },
            "receipt": {
                "bytes": 86430,
                "git_blob": "f424692b229163106e6b39078617dd1586fa64d2",
                "sha256": "b6a3c41c2c1ae4f308468b8338de5109cb03eade2c926cd408b3737d4b7e4488"
            },
            "origin_kind": "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION",
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "donor_id": "original-actual17-d94580f2fe56"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
            "source": {
                "bytes": 20156,
                "git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221",
                "sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5"
            },
            "object": {
                "bytes": 2665400,
                "git_blob": "9a6773e38a43e304f297b74faab2b4f08a2e3329",
                "sha256": "b5adb05e726d16c5bd910561746fb92feb7ab3cb888afc36add9f8cf277de1f0"
            },
            "receipt": {
                "bytes": 84661,
                "git_blob": "d3fe8156431a3eb6392b9924c3295503099d7c98",
                "sha256": "024b35b37e3cf6d32f6b632795c355cfe13c5edd0c4db2f0b26624578f7cbbba"
            },
            "origin_kind": "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION",
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "donor_id": "original-actual17-6fed135d1314"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
            "source": {
                "bytes": 2630,
                "git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
                "sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967"
            },
            "object": {
                "bytes": 177552,
                "git_blob": "16ded37c231d67076db6767265f8c780a08b0be3",
                "sha256": "3332f12b5fab7c8ec2dfaaa99b1635d955420282ff99cae1f14045bbe41bdfbc"
            },
            "receipt": {
                "bytes": 66496,
                "git_blob": "3c12b9e0a3c3d2dfc78fb44babce1e16670f9084",
                "sha256": "3b1485d6715613162ea46e46196fddfc7664a6661542735e2b328d521d724031"
            },
            "origin_kind": "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION",
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "donor_id": "original-actual17-5110fb8ccc79"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenSecondPositive",
            "source": {
                "bytes": 8789,
                "git_blob": "3a45701c54ebb8201a4501f3983a273109fb53cd",
                "sha256": "19c570bfef4eba203f85929270f1564a4baa3a2f9f16584f460f6e18f91ffe49"
            },
            "object": {
                "bytes": 882512,
                "git_blob": "8b456d4d11f86370224374fb42c4f1d1f85be735",
                "sha256": "0f90451142671edf5d0347443cb37b528ba7d38ff8ed3a17711be71a6c89b886"
            },
            "receipt": {
                "bytes": 73371,
                "git_blob": "64f059f5e5f27efcafff4a160c5fd336f4fa5c69",
                "sha256": "958fc5344e73b1b0cf537224b928e40ece6e6cc50a892a4592303e927b13db4f"
            },
            "origin_kind": "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION",
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "donor_id": "original-actual17-3a45701c54eb"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree",
            "source": {
                "bytes": 10760,
                "git_blob": "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a",
                "sha256": "cb3ae5947fe3ae8862771aedf971b72f9bf891f8e0bd7d7c04b8131de54d19fb"
            },
            "object": {
                "bytes": 756384,
                "git_blob": "0f0a237975d8056d6d0e5768f01f78283fec8416",
                "sha256": "557fcc2e4c7384b522266a40b5c58fd5cc6a29c10bbeac7a63c9bdf18fc9baa1"
            },
            "receipt": {
                "bytes": 75982,
                "git_blob": "648ee7f9ef2e30355d4ae493d93306d0f11fd2f4",
                "sha256": "aab335a5e01692dfb29936a1193ccb9aa4a838c8cbd08d37a4e44c618b47064d"
            },
            "origin_kind": "EXACT_ZERO_ENTRY_CONTINUATION_FIRST_COMPILATION",
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "donor_id": "original-actual17-b4e956ef58b3"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyNineSeventyFiveCollar",
            "source": {
                "bytes": 35089,
                "git_blob": "a374e33c8388147f47f32129a546e54163b4c873",
                "sha256": "ede84f5febefdc7cfb016754dc486a26981f8962daab412ee9aca46634a4c93a"
            },
            "object": {
                "bytes": 3363400,
                "git_blob": "1f17022dc01b9f52af5ae2defe51a34e691aa91c",
                "sha256": "0361c693f7d11d624bca11f4591b8de14fe739599a3acae9712adf4adb157125"
            },
            "receipt": {
                "bytes": 62941,
                "git_blob": "de61e12db2cd11e1e3847436cc4ad74d75807963",
                "sha256": "33a298f9503639b7de7e86a9a16b201e23e452d40a28b2477ec18f294d11452d"
            },
            "origin_kind": "FRESH_REPAIR3_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-repair03-a374e33c8388"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows",
            "source": {
                "bytes": 14477,
                "git_blob": "f493f640ff10c43a87e3fde5edd769f46df2f35c",
                "sha256": "f93521f89b9334f80e2575e6acebf45344d64c0cd5879ea5cdfcaf2adc0c108d"
            },
            "object": {
                "bytes": 2083128,
                "git_blob": "4a48009fbd4bce2508bacfa8bd155fd8f5a058a5",
                "sha256": "2f5cb9257adad243f6f171a8e67b5a4b8ad8f66f1a9bb93c7f86f3d7a2886149"
            },
            "receipt": {
                "bytes": 40045,
                "git_blob": "f16884c1d3a3b3cd4b52643383b1162c02053dd9",
                "sha256": "78990ea47b6ac4d1fac806e81d7dc3c589ed71eb1dc0384b8d66ad4108ea69c7"
            },
            "origin_kind": "FRESH_NEXT5_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-next5-f493f640ff10"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourNineFollowingRows",
            "source": {
                "bytes": 9702,
                "git_blob": "eb39640d04a0918135fbc1d82389f1fba92dd109",
                "sha256": "826eb3dca09995361a1e55500571e2edbc19e2f2527408f4cd74af28a8005950"
            },
            "object": {
                "bytes": 2633832,
                "git_blob": "433911a297d5eb06b31bc759b6101792eee53f52",
                "sha256": "2a017bb8bfb08bd9e005fe703ebe39c664425ea7fd7d862b9b31a26967ce821f"
            },
            "receipt": {
                "bytes": 35963,
                "git_blob": "0e294cbf605cee4e32fca439893e44981f5db118",
                "sha256": "2e7e843545431362a2e1e8a11710f70b2de72de223a94ab99d438fad569ec471"
            },
            "origin_kind": "FRESH_NINE_ELEVEN_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-nine-eleven-eb39640d04a0"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtySixtyTwoNineImageObstruction",
            "source": {
                "bytes": 5990,
                "git_blob": "f6f0e25e69a4c00faef20b25cbc2997270bf0a37",
                "sha256": "366a50f364463d5b0eba9e6704cd86dd73ae881b84fa93203f46f5486f37e2c3"
            },
            "object": {
                "bytes": 193656,
                "git_blob": "051bb83c4979ca7336b6af1a98d24a8a9b8f7251",
                "sha256": "1d98d8bced7ad6f7caf60367eeade69c4c080e2bece9b0a0f87cb7c639054963"
            },
            "receipt": {
                "bytes": 30934,
                "git_blob": "6f690f8b9dc53010a6c8a3a1db6a41dc2fd31622",
                "sha256": "b65b8a0a9c3a5dce67669197d72a68ad18c00f54849d50056eb776ee7b423885"
            },
            "origin_kind": "FRESH_NINE_ELEVEN_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-nine-eleven-f6f0e25e69a4"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourFollowingNineEleven",
            "source": {
                "bytes": 13140,
                "git_blob": "89e95cff67fb524738997c174733d2666ea25b79",
                "sha256": "6912af31f61214c10e7d0dfe35923909f6ad1955e6c680744a7096c042fdb544"
            },
            "object": {
                "bytes": 1714160,
                "git_blob": "7705b6dcb873d13e0202b1464929b867a0294418",
                "sha256": "2a6e0e2c1083c590576cd663f77d4d042587c4442841dffe048f0e464ee07609"
            },
            "receipt": {
                "bytes": 42281,
                "git_blob": "5ff87fa8b38d7ca7fad89b7a6c233111049e3904",
                "sha256": "7e873824809a1ea56117d91cd626d21c23dd67e893583bf124b0183b07c1efe6"
            },
            "origin_kind": "FRESH_NINE_ELEVEN_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-nine-eleven-89e95cff67fb"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtySixtySixElevenNines",
            "source": {
                "bytes": 12452,
                "git_blob": "0eb4271719492802d0a05c5959af91a69dd622fb",
                "sha256": "56973d42db1fef9d1fc3ea899204c35848d4178d493b97f09abd692bb32ad259"
            },
            "object": {
                "bytes": 884648,
                "git_blob": "f1e4cb426c1ef56f69b82ad13c9fd1d2304fcef7",
                "sha256": "07da25e36f5c0fbeb11248a3a9662de64fdc5e55338bc397fd0f4da53462d2a6"
            },
            "receipt": {
                "bytes": 39756,
                "git_blob": "809d0404ced5771d9cac63835253bba0247c68a3",
                "sha256": "924eee3906164b7286e99c9477c127f5552dff7d0f113e96794ed7fc2e2854e6"
            },
            "origin_kind": "FRESH_NINE_ELEVEN_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-nine-eleven-0eb427171949"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix",
            "source": {
                "bytes": 16029,
                "git_blob": "887c3fdae0863a22aeff4f4e41b19fc2b456e048",
                "sha256": "fa3d88f494df086ceceaa5796a65e29667ee498b882da3c438327b69869d7af9"
            },
            "object": {
                "bytes": 1408952,
                "git_blob": "20487034ae78762fc9a5d3784c2c7c6d6206543c",
                "sha256": "7835874d3d13c2c008f41eccc13b38b770fb917fc63ed6b085ed12683af1f3ad"
            },
            "receipt": {
                "bytes": 42418,
                "git_blob": "61d2adaa58731e83c184d5dd827a1b2913e53a9b",
                "sha256": "71c395fae2b184e0524ec6e1e2092b420f35d74d9cdc9f6abeba42816b27edb8"
            },
            "origin_kind": "FRESH_REPAIR6_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-repair02-887c3fdae086"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFortyNineStateTwo",
            "source": {
                "bytes": 3845,
                "git_blob": "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70",
                "sha256": "03d759d68aa21de078cf97a78223e8f070b4385947cc96f140191174372e2c8a"
            },
            "object": {
                "bytes": 98528,
                "git_blob": "9f3adcaceaf97b231a3725ea51c0a6b67e7b0629",
                "sha256": "8f67b37e0b62bffaeb885cd65af3469d0b250a0f679b4bcc703907387b2438d4"
            },
            "receipt": {
                "bytes": 32368,
                "git_blob": "a17458412386b1b9fbd804c5142b8112eb118fe6",
                "sha256": "e4533e9c07d3a7de5d7b2955a849ed87a9b7e0c22723d508d599c9577780b34f"
            },
            "origin_kind": "ORIGINAL_C9_FRONTIER_V2_ROOT_FILE_FIRST_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-c9-frontier-d507f7a1e13c"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight",
            "source": {
                "bytes": 3425,
                "git_blob": "5672a02bac9dea8ea9fe4846911528f4b3a2b061",
                "sha256": "1b907a89dfd6cab2d2d1fb165e09bfdb07134bf9f022ef2f08bd0240598e755d"
            },
            "object": {
                "bytes": 197176,
                "sha256": "2bdc9c8fa1be16eb43161c33854135353b7d885c8dd654dc9bcc36db97e608fc",
                "git_blob": "f94c4f4b9654ff2b6cb8cfd5d435831e3b051f6f"
            },
            "receipt": {
                "bytes": 30501,
                "sha256": "5ca5f4b9ed2ef4c080fdd2f597fad5faa5e7a8be0d37767af55178258bbd474a",
                "git_blob": "3a82ae29f63b64026d8dc84a592b990da8b7d83e"
            },
            "origin_kind": "ACTUAL2_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-actual2-5672a02bac9d"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage",
            "source": {
                "bytes": 13888,
                "git_blob": "63c62139734f4a57aaf8603ff912e3fc17e3ec13",
                "sha256": "da17583e7002988895ffa402d7eada35e784cf7d5c0e4d7d96b4f1b324ab1610"
            },
            "object": {
                "bytes": 1131536,
                "sha256": "d96fd596768f1a0e88e675c84979994d3daa0a199a54b3a8a8f0f27573411779",
                "git_blob": "51e58efc62cf952fde8c598501f84e6726fcf9f9"
            },
            "receipt": {
                "bytes": 89813,
                "sha256": "9321b341aa8c0ed925b8d32a3d5b6b238fcbb98136ca412c37cd65a49abc8218",
                "git_blob": "fff7b2d55a0e4338919e781906e423e5fc8022f7"
            },
            "origin_kind": "RAW6_FIRST_CONTINUATION_V2_ORIGINAL_PASS",
            "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
            "donor_id": "original-mixed5-63c62139734f"
        }
    ]
    expected_owned.extend([
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenHeadSeventeenCollar",
            "source": {
                "bytes": 14840,
                "git_blob": "b91d4bd5bd5048472b83c27d15ff5de813f6dd21",
                "sha256": "c1c2f643aab6c1dc8d2c047c056d8dc90b62ec3a202da166072767d68aee8569"
            },
            "object": {
                "bytes": 1292392,
                "git_blob": "b0411eea37ca51e4d9d71931d9e77d4b8ff475bc",
                "sha256": "a37136ffea154366ff1564aa6b8908976ae793b4da07dad88ff8dd6bf1dacfb0"
            },
            "receipt": {
                "bytes": 38384,
                "git_blob": "639f8a56bd738e1562e1f012cd240c75eca885b3",
                "sha256": "2a1e07fc200adf3ed895af1250ceb3c0f5526574f2575888eca30917bf5fc4af"
            },
            "origin_kind": "FRESH_REPAIR6_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-repair02-b91d4bd5bd50"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenMiddlePortObstruction",
            "source": {
                "bytes": 16330,
                "git_blob": "a19644906bf08a267956e5a8df2dbac809db615c",
                "sha256": "5f2579d0c3294c6c4d4cb8902c0659e87a6b0a13f48d002b1d461dec870ca20a"
            },
            "object": {
                "bytes": 624392,
                "git_blob": "16d163994f5f1f373209ba26b3b78f9a704b7b05",
                "sha256": "e158d6f3a375cf171e6c6b938343153e192e89674f5d42a52649e372427110fd"
            },
            "receipt": {
                "bytes": 40553,
                "git_blob": "f1184cd704e8818cbe59aa925b3e05f5930c7f07",
                "sha256": "1aed1b0d929029e26dc2dbb139a4c4b466148af3fdf2ec2565efba7b573aaa7a"
            },
            "origin_kind": "FRESH_C13_MIDDLE_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-c13-middle-a19644906bf0"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion",
            "source": {
                "bytes": 15452,
                "git_blob": "f03e694cdc1ef8bdead7fbc269234811121f155e",
                "sha256": "8c8167b4ced51f66dc2634f23ad156f55572df6e29d49e8a928612dacfaa58f2"
            },
            "object": {
                "bytes": 1626656,
                "sha256": "64c974b3fda8e7f7f5cba215075f3c197cd655f037c2dac5b79ef12c069d896d",
                "git_blob": "50f158704e57f6c98236935c271a2fb6cf61b878"
            },
            "receipt": {
                "bytes": 48094,
                "sha256": "6327bcd98c0591850b6656320270c5f4cb28cbd1882c1fe1ddb664aada164bf3",
                "git_blob": "83f08f84184b45b4db45c70ad63e647469969240"
            },
            "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-five350-f03e694cdc1e"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion",
            "source": {
                "bytes": 12386,
                "git_blob": "56d3f757699fd75621676ded94d27dae638fa2af",
                "sha256": "44e8bd980386e765ca0d165ca61fff8533ad4db4d490b8d4ab2a21e70c371c2a"
            },
            "object": {
                "bytes": 988864,
                "sha256": "fc33db16bc6ccbf401a30f0b6b071c033ca693e3b0e89a814210da19e11c737c",
                "git_blob": "370c9232d4ccb10087f78ae2a8d5a176df54da3a"
            },
            "receipt": {
                "bytes": 50362,
                "sha256": "b8a44a26748d41bff29758bb485df6598da001ed2f3503baccb48d8d3f86a15c",
                "git_blob": "352a945a1d2423379beed52c5d6f121331d3b364"
            },
            "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-five350-56d3f757699f"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Twelve",
            "source": {
                "bytes": 5108,
                "git_blob": "335ecf41e3e878bb880b1a086cb21c1fe981e6ba",
                "sha256": "045eb3d5b04c2a7b131491a3e65b4b487a6bc55f0e0478e4a8fd754b88fca4f8"
            },
            "object": {
                "bytes": 133856,
                "sha256": "61f45b673d00cefc71dbe29537c9d13ab037fdf4c2a18a7031f82faeaf731e63",
                "git_blob": "327589a0ae7896a58bff5cafb55fbe6ee3368586"
            },
            "receipt": {
                "bytes": 34166,
                "sha256": "f8c944345c3d53d891bcf00f805da43b0114868475ca40f43615315cf884c9d7",
                "git_blob": "2cda71e2cb2cb83e29dcec9b088201681168c913"
            },
            "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-five350-335ecf41e3e8"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelvePositiveFollowingEight",
            "source": {
                "bytes": 8195,
                "git_blob": "2cee1fe787c640cd344a5c6a60298acdd9bef0f2",
                "sha256": "ed44992e00305da3b19b84611acfd4578b0b2ed901f6a05ed8f5199fa066f367"
            },
            "object": {
                "bytes": 704192,
                "sha256": "0c0292b1549019d0315fb7d436c9129b53d4c5e0222c36ce96836b99248ec33c",
                "git_blob": "96f14adf53abccafd0994db56941cf133446b18e"
            },
            "receipt": {
                "bytes": 38512,
                "sha256": "52cad456db52b50d65b8e2ca4bbd599552327f26941626ca1aaf0c296fa6f641",
                "git_blob": "8b2e06de5ea437a22cda811e43569d8b786b7d19"
            },
            "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-four350-2cee1fe787c6"
        },
        {
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveZeroFollowingFourThree",
            "source": {
                "bytes": 13365,
                "git_blob": "21f3ee2b15a5970ec31f16de9f2bd4fa84d29070",
                "sha256": "1a3b1e4a7144fa278bac439738d5c0b79dce3ae4c2151b029944401faf3beec1"
            },
            "object": {
                "bytes": 1503088,
                "sha256": "f07e09dfec66d4d22380be6da2e7a3485eb65fb5751d2ec0593b62bc4e0738df",
                "git_blob": "3af10add3ee7adbc81a45499fbbcdffd5fdc25cf"
            },
            "receipt": {
                "bytes": 44849,
                "sha256": "56d7803ce5213ada19211779ed4d833487ecb0d96945432d95f9c82678b02a54",
                "git_blob": "c22655ca9ee3a2e139f32c6baf81e14e1d8cb8f7"
            },
            "origin_kind": "RECENT350_FRESH_V2_ROOT_FILE_ORIGINAL_ENTRY",
            "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1",
            "donor_id": "original-four350-21f3ee2b15a5"
        }
    ])
    expected_donors = [
        {
            "donor_id": "original-actual17-edcce14e0af0",
            "artifact_id": 18364151962,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-actual17-d94580f2fe56",
            "artifact_id": 18364383083,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-actual17-6fed135d1314",
            "artifact_id": 18362839768,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-actual17-5110fb8ccc79",
            "artifact_id": 18364292334,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-actual17-3a45701c54eb",
            "artifact_id": 18364587714,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-actual17-b4e956ef58b3",
            "artifact_id": 18363827867,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-repair03-a374e33c8388",
            "artifact_id": 18369449559,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-next5-f493f640ff10",
            "artifact_id": 18376355259,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-nine-eleven-eb39640d04a0",
            "artifact_id": 18381351164,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-nine-eleven-f6f0e25e69a4",
            "artifact_id": 18380299768,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-nine-eleven-89e95cff67fb",
            "artifact_id": 18381046217,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-nine-eleven-0eb427171949",
            "artifact_id": 18381515193,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-repair02-887c3fdae086",
            "artifact_id": 18368253957,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-c9-frontier-d507f7a1e13c",
            "artifact_id": 18384331264,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-actual2-5672a02bac9d",
            "artifact_id": 18385268971,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-mixed5-63c62139734f",
            "artifact_id": 18388661367,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        }
    ]
    expected_donors.extend([
        {
            "donor_id": "original-repair02-b91d4bd5bd50",
            "artifact_id": 18367499745,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-c13-middle-a19644906bf0",
            "artifact_id": 18373932209,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-five350-f03e694cdc1e",
            "artifact_id": 18394631556,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-five350-56d3f757699f",
            "artifact_id": 18395015678,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-five350-335ecf41e3e8",
            "artifact_id": 18394174273,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-four350-2cee1fe787c6",
            "artifact_id": 18396300494,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        },
        {
            "donor_id": "original-four350-21f3ee2b15a5",
            "artifact_id": 18396451137,
            "kind": "ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ"
        }
    ])
    if ([{k: p[k] for k in expected_owned[0]} for p in owned] != expected_owned
            or [{k: d[k] for k in ("donor_id", "artifact_id", "kind")} for d in PROVIDERS["donors"][1:]] != expected_donors
            or any(type(d["run"]) is not int for d in PROVIDERS["donors"])):
        raise RuntimeError("The twenty-three exact original source/object/receipt/provenance/donor tuples differ")
    available = {p["module"] for p in accepted}
    if len(available) != 334:
        raise RuntimeError("Duplicate initial provider module")
    core, _ = pinned_json(PROVIDERS["accepted_authority"], "Original accepted958 authority")
    cache, _ = pinned_json(PROVIDERS["cache_index"], "Exact471 cache member index")
    core_by_module = {p["module"]: p for p in core["pairs"]}
    cache_by_module = {p["module"]: p for p in cache["pairs"]}
    for provider in accepted:
        row = core_by_module[provider["module"]]
        if (row["source_sha256"] != provider["source"]["sha256"]
                or row["object_sha256"] != provider["object"]["sha256"]
                or row["imports"] != provider["imports"]
                or provider["donor_id"] != "repair01cache471"):
            raise RuntimeError("Provider differs from its exact original accepted tuple")
        for kind in ("source", "object"):
            identity_fields_match(cache_by_module[provider["module"]][kind], provider[kind], "Exact accepted " + kind)
        if provider["module"] == "P196.UniformCapLeftTailDynamics.RootEightB581Row107FourSixPhaseTen":
            raise RuntimeError("Refuted033 provider is prohibited")
        if any(i.startswith("P196.") and i not in available for i in provider["imports"]):
            raise RuntimeError("Accepted copied context is not closed")
    root = next(p for p in accepted if p["module"] == PADDED_MODULE)
    if (root["source"]["git_blob"] != "2a9ae3fd32e09d5df33cfbad98826ac42ad925bd"
            or root["object"]["sha256"] != "e777ff2bc8dc093f62f2881cb6c37ada3cad117b12d2cbd6db6be9c15238bcac"):
        raise RuntimeError("Exact Padded root tuple differs")
    by_module = {p["module"]: p for p in accepted}
    reached, active = set(), set()
    def visit(module):
        if not module.startswith("P196."):
            return
        if module in active:
            raise RuntimeError("Accepted import cycle")
        if module in reached:
            return
        active.add(module)
        for dependency in by_module[module]["imports"]:
            visit(dependency)
        active.remove(module)
        reached.add(module)
    for root_module in ACCEPTED_CLOSURE_ROOTS:
        visit(root_module)
    if reached != available:
        raise RuntimeError("The selected copied context is not exactly the334 four-root accepted closure")
    for provider in owned:
        if provider["module"] in available or any(i.startswith("P196.") and i not in available for i in provider["imports"]):
            raise RuntimeError("An original owned provider shadows a module or lacks exact accepted dependencies")
        validate_owned_receipt(provider)
        available.add(provider["module"])
    all_providers = accepted + owned
    if len(available) != 357:
        raise RuntimeError("Exact copied context must contain357 distinct providers")
    standard, _ = pinned_json(M["standard_object_catalog"], "Pinned official standard objects")
    STANDARD_FILES = standard["files"]
    if standard["file_count"] != 1471 or len(STANDARD_FILES) != 1471:
        raise RuntimeError("Pinned standard-object inventory differs")
    snapshot_values = {}
    for name, pin in M["current_snapshots"].items():
        value, _ = pinned_json(pin, "Bounded exclusion authority " + name)
        snapshot_values[name] = set(literal_strings(value))
    protected = set(M["never_enter_source_ids"]) | set(M["legacy_unknown_source_ids"]) | set(EXCLUDED_PRIOR_SOURCES)
    protected |= {p["source"]["git_blob"] for p in all_providers}
    seen_modules, seen_sources = set(available), set()
    for index, (target, specification) in enumerate(zip(TARGETS, TARGET_SPECS), 1):
        module, source = target["module"], target["source_identity"]
        if (module != specification["module"] or source != specification["source"]
                or target["exact_ordered_audit_names"] != specification["audits"]
                or target["verification_scope"] != specification["verification_scope"]
                or target["proof_claim"] != specification["proof_claim"]
                or target["predecessor"] != specification["predecessor"] or target["original_catalog_sequence"] is not None
                or target["full_topological_sequence"] != index):
            raise RuntimeError("Exact fresh source/audit/scope/order changed")
        module_path(module, ".lean")
        if module in seen_modules or source["git_blob"] in seen_sources:
            raise RuntimeError("Duplicate target or provider shadowing")
        data = target["full_source_utf8"].encode()
        checked(data, source, module)
        if (target["relative_source"] != module.replace(".", "/") + ".lean"
                or target["imports"] != specification["imports"]
                or any(i.startswith("P196.") and i not in seen_modules for i in target["imports"])
                or re.findall(r"^import\s+(\S+)\s*$", target["full_source_utf8"], re.M) != target["imports"]):
            raise RuntimeError("The target exact reviewed imports or source path differ")
        directives = re.findall(r"^\s*(#print\s+axioms\s+\S+)\s*$", target["full_source_utf8"], re.M)
        if (directives != target["literal_audit_directives"] or len(directives) != len(specification["audits"])
                or target["expected_audit_count"] != len(specification["audits"])
                or target["expected_imported_audit_count"] != len(specification["audits"])
                or target["exact_ordered_imported_audit_names"] != specification["audits"]
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != []
                or len(target["audit_bindings"]) != len(specification["audits"])
                or any(b["declaration_visibility"] != "public" for b in target["audit_bindings"])):
            raise RuntimeError("Literal inline/imported public audit binding differs")
        if source["git_blob"] in protected or any(source["git_blob"] in v or source["sha256"] in v for v in snapshot_values.values()):
            raise RuntimeError("Selected source is consumed, held, accepted or already recorded")
        build_imported_audit(target)
        if re.search(r"\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b", target["full_source_utf8"]):
            raise RuntimeError("Forbidden executable source construct")
        if re.search(r"^\s*#(?:eval|reduce|check)\b", target["full_source_utf8"], re.M):
            raise RuntimeError("Unplanned evaluation/checking command")
        target.update(source=source, source_utf8=target["full_source_utf8"],
                      audits=target["exact_ordered_audit_names"],
                      imported_audits=target["exact_ordered_imported_audit_names"],
                      max_original_compiler_entries=1)
        SOURCE_BYTES[module] = data
        seen_modules.add(module)
        seen_sources.add(source["git_blob"])
    if tuple(t["source"]["git_blob"] for t in TARGETS) != TARGET_SOURCES:
        raise RuntimeError("Exact selected source sequence differs")
    expected_edges = [
        {
            "target_index": 4,
            "dependency_index": 2,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyOneSevenLargeOriginalK7PositiveFollowing",
            "source": {
                "bytes": 2738,
                "sha256": "ecdeb7f56666cc1e925400502aac2871572bfc807a305d7f6f2d3ad5ccc6ca5a",
                "git_blob": "2df149beee07240a6560330d54431436c955aaa8"
            },
            "required_status": "REQUIRE_FULL_PASS"
        },
        {
            "target_index": 4,
            "dependency_index": 3,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeZeroFollowingHistory",
            "source": {
                "bytes": 5930,
                "sha256": "6d68ed155aa8f991105b4855814a132c0d520e0e2e3d3fab14152d8a3cd57fa8",
                "git_blob": "6b63990e0abdc233d68b42fd7b3348d1fe71de89"
            },
            "required_status": "REQUIRE_FULL_PASS"
        },
        {
            "target_index": 6,
            "dependency_index": 5,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenEarlierResiduals",
            "source": {
                "bytes": 20926,
                "sha256": "5b49f5bac9af34d72b7f7fdf45641d80309194f020b8d18dce455bacacbef5e8",
                "git_blob": "1975a13d6ccee5c0686e56fae7a3398c68f4d17a"
            },
            "required_status": "REQUIRE_FULL_PASS"
        }
    ]
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [1, 1, 2, 2, 1, 2]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact selected dependency policy or nine ordered audits differ")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    configure_deadline()
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 6, "inline_audits": 9, "imported_audits": 9,
        "accepted": 334, "owned_PASS": 23, "native_inline_only": 0,
        "repository_api_mutations": 0, "excluded_prior_sources": list(EXCLUDED_PRIOR_SOURCES),
        "p196_impossibility_claims": 0})


def redact_transport(text):
    replacements = 0
    secrets = [v for k, v in os.environ.items()
               if v and ("TOKEN" in k or k.endswith("_SECRET")) and len(v) >= 8]
    for secret in sorted(set(secrets), key=len, reverse=True):
        occurrences = text.count(secret)
        if occurrences:
            text = text.replace(secret, "[REDACTED_CREDENTIAL]")
            replacements += occurrences
    text, query_count = re.subn(r"https?://[^\s'\"<>?]+\?[^\s'\"<>]*",
                               "[REDACTED_SIGNED_OR_QUERY_URL]", text)
    return text, replacements + query_count

def public_exception(exc):
    message, redactions = redact_transport(str(exc))
    return {"type": type(exc).__name__, "message": message, "redactions": redactions}

def transport_environment():
    env = clean_environment()
    for key in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "ACTIONS_RUNTIME_URL"):
        if os.environ.get(key):
            env[key] = os.environ[key]
    env.pop("GITHUB_TOKEN", None)
    return env

def parse_action_outputs(path):
    if not path.is_file():
        raise RuntimeError("Uploader output file absent")
    lines = path.read_text().splitlines()
    result, index = {}, 0
    while index < len(lines):
        line = lines[index]
        index += 1
        if not line:
            continue
        if "<<" in line and ("=" not in line or line.index("<<") < line.index("=")):
            key, delimiter = line.split("<<", 1)
            chunks = []
            while index < len(lines) and lines[index] != delimiter:
                chunks.append(lines[index])
                index += 1
            if index == len(lines):
                raise RuntimeError("Unterminated action output")
            index += 1
            value = "\n".join(chunks)
        elif "=" in line:
            key, value = line.split("=", 1)
        else:
            raise RuntimeError("Unexpected action output format")
        if key in result:
            raise RuntimeError("Duplicate action output")
        result[key] = value
    return result


def setup_uploader():
    global UPLOADER
    folder = ROOT / "official-upload-artifact"
    env = clean_environment()
    required_run("uploader-init", ["git", "init", folder], ROOT, env)
    required_run("uploader-fetch", ["git", "fetch", "--depth", "1", "https://github.com/actions/upload-artifact", UPLOADER_COMMIT], folder, env)
    required_run("uploader-checkout", ["git", "checkout", "--detach", "FETCH_HEAD"], folder, env)
    pin = required_run("uploader-pin", ["git", "rev-parse", "HEAD"], folder, env)
    if pin["stdout"].strip() != UPLOADER_COMMIT:
        raise RuntimeError("Official artifact uploader commit mismatch")
    UPLOADER = folder / "dist" / "upload" / "index.js"
    if not UPLOADER.is_file():
        raise RuntimeError("Pinned official uploader entry absent")
    node = Path(os.environ["FFBA_NODE_BINARY"])
    version = required_run("uploader-node-version", [node, "--version"], ROOT, env)
    if not version["stdout"].strip().startswith("v24."):
        raise RuntimeError("The reviewed uploader requires the Node24 action runtime")
    write_json("uploader_identity.json", {
        "commit": UPLOADER_COMMIT, "entry": file_identity(UPLOADER),
        "node": file_identity(node), "version": version["stdout"],
        "overwrite": False, "credential_scope": "OFFICIAL_UPLOADER_ONLY",
    })

def package_files(label, paths):
    if not re.fullmatch(r"[a-z0-9-]+", label):
        raise RuntimeError("Unsafe artifact label")
    destination = PACKAGES / (label + ".tar.gz")
    if destination.exists():
        raise RuntimeError("Artifact package cannot be overwritten")
    with tarfile.open(destination, "x:gz") as archive:
        seen = set()
        for name, path in paths:
            if name in seen or name.startswith("/") or ".." in name.split("/"):
                raise RuntimeError("Invalid or duplicate package member")
            if not path.is_file() or path.is_symlink():
                raise RuntimeError("Only literal regular files enter object packages")
            seen.add(name)
            info = archive.gettarinfo(str(path), arcname=name)
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            with path.open("rb") as stream:
                archive.addfile(info, stream)
    return destination, file_identity(destination)


def uploaded_artifact_metadata(artifact_id, label):
    deadline = time.monotonic() + 110
    observations = []
    delays = (2, 5)
    for attempt in range(3):
        network_allowed()
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise RuntimeError("Artifact metadata propagation deadline reached; upload is not repeated")
        try:
            result = api("/actions/artifacts/" + artifact_id, timeout=min(30, remaining))
            observations.append({"attempt": attempt + 1, "http_status": 200, "observed_at": time.time()})
            write_json("artifact_metadata_probes/" + label + ".json",
                       {"artifact_id": artifact_id, "observations": observations, "upload_retries": 0})
            return result
        except urllib.error.HTTPError as exc:
            observations.append({"attempt": attempt + 1, "http_status": exc.code, "observed_at": time.time()})
            write_json("artifact_metadata_probes/" + label + ".json",
                       {"artifact_id": artifact_id, "observations": observations, "upload_retries": 0})
            if exc.code != 404 or NETWORK_BLOCKED is not None or attempt == 2:
                raise
            if time.monotonic() + delays[attempt] >= deadline:
                raise
            time.sleep(delays[attempt])
    raise RuntimeError("No artifact metadata result")


def upload_package(label, paths):
    global NETWORK_BLOCKED
    network_allowed()
    if len(ARTIFACT_HISTORY) >= 15:
        raise RuntimeError("Finite fifteen controller artifacts exhausted; one separate fallback is reserved")
    package, package_id = package_files(label, paths)
    private = ROOT / "transport_private"
    private.mkdir(exist_ok=True)
    out_path, err_path = private / (label + ".out"), private / (label + ".err")
    output_path = private / (label + ".outputs")
    output_path.touch(mode=0o600, exist_ok=False)
    name = "ffba-original-k7-c11-six-source-repair01-artifact-only-" + RUN + "-" + label
    env = transport_environment()
    env.update({
        "INPUT_NAME": name, "INPUT_PATH": str(package),
        "INPUT_IF-NO-FILES-FOUND": "error", "INPUT_OVERWRITE": "false",
        "INPUT_COMPRESSION-LEVEL": "0", "INPUT_INCLUDE-HIDDEN-FILES": "false",
        "INPUT_RETENTION-DAYS": str(M["preservation"]["retention_days"]),
        "GITHUB_OUTPUT": str(output_path),
    })
    start = time.monotonic()
    timeout = False
    with out_path.open("xb") as out, err_path.open("xb") as err:
        network_allowed()
        process = subprocess.Popen([os.environ["FFBA_NODE_BINARY"], str(UPLOADER)],
            cwd=ROOT, env=env, stdout=out, stderr=err, start_new_session=True)
        try:
            code = process.wait(timeout=M["preservation"]["transport_seconds"])
        except subprocess.TimeoutExpired:
            timeout = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait(timeout=30)


    logs = {}
    network_log = ""
    for stream, path in (("stdout", out_path), ("stderr", err_path)):
        raw = path.read_bytes()
        cleaned, count = redact_transport(raw.decode(errors="replace"))
        network_log += cleaned + "\n"
        public_path = EVIDENCE / "transport" / (label + "." + stream + ".txt")
        public_path.parent.mkdir(parents=True, exist_ok=True)
        public_path.write_text(cleaned)
        public_frame("transport/" + label + "." + stream + ".txt", cleaned.encode())
        logs[stream] = {"original_identity": ident(raw), "published_identity": file_identity(public_path),
                        "redactions": count, "published_path": str(public_path.relative_to(EVIDENCE))}
        path.unlink()
    transport = {"label": label, "artifact_name": name, "package": package_id,
                 "exit_code": code, "wall_timeout": timeout,
                 "elapsed_seconds": time.monotonic() - start, "logs": logs}
    write_json("transport/" + label + ".json", transport)
    print("FFBA_TRANSPORT_RESULT " + json.dumps(transport, sort_keys=True), flush=True)
    if re.search(r"\b(?:HTTP|status|error|response)\b[^\n]*\b(?:401|403|429)\b|rate limit exceeded|secondary rate limit", network_log, re.I):
        NETWORK_BLOCKED = {"transport": "official_uploader", "label": label,
                           "status": "OBSERVED_AUTH_OR_RATE_BLOCK_NO_RETRY", "observed_at": time.time()}
        write_json("network_backoff.json", NETWORK_BLOCKED)
        raise RuntimeError("Uploader authorization/rate block; no further network publication")
    if code != 0 or timeout:
        raise RuntimeError("Evidence upload failed; source entries remain consumed")
    outputs = parse_action_outputs(output_path)
    output_path.unlink()
    if not re.fullmatch(r"[0-9]+", outputs.get("artifact-id", "")):
        raise RuntimeError("Uploader did not return an artifact id")
    digest = outputs.get("artifact-digest", "")
    if not re.fullmatch(r"[0-9a-f]{64}", digest):
        raise RuntimeError("Uploader did not return an exact outer-archive digest")
    write_json("artifact_upload_outputs/" + label + ".json", {
        "artifact_id": int(outputs["artifact-id"]), "artifact_name": name,
        "outer_archive_sha256": digest, "run": RUN, "head": HEAD,
        "official_upload_exit_code": code, "package": package_id,
        "metadata_status": "NOT_YET_OBSERVED", "upload_retries": 0})
    metadata = uploaded_artifact_metadata(outputs["artifact-id"], label)
    if metadata["expired"] or metadata["name"] != name or metadata.get("digest") != "sha256:" + digest:
        raise RuntimeError("Uploaded artifact metadata mismatch")
    run = metadata["workflow_run"]
    if str(run["id"]) != RUN or run["head_sha"] != HEAD:
        raise RuntimeError("Uploaded artifact belongs to a different run/head")
    result = {"artifact_id": metadata["id"], "artifact_name": name,
              "run": RUN, "head": HEAD, "outer_archive": {
                  "bytes": metadata["size_in_bytes"], "sha256": digest},
              "package": package_id, "package_member": package.name,
              "transport": transport, "immutable_overwrite": False}
    ARTIFACT_HISTORY.append(result)
    write_json("artifacts/" + label + ".json", result)
    print("FFBA_IMMUTABLE_ARTIFACT " + json.dumps(result, sort_keys=True), flush=True)
    return result


def network_allowed():
    if NETWORK_BLOCKED is not None:
        raise RuntimeError("Network publication blocked after an observed transport limit or authorization failure")

def current_summary():
    SUMMARY["targets"] = [
        {"module": t["module"], "source": t.get("source", t["source_identity"]),
         "status": OUTCOMES[t["module"]]["status"],
         "verification_status": OUTCOMES[t["module"]].get("verification_status"),
         "verification_scope": t["verification_scope"], "proof_claim": t["proof_claim"],
         "expected_public_theorem_audits": t["expected_audit_count"],
         "expected_imported_axiom_reports": t["expected_imported_audit_count"],
         "expected_existing_api_type_checks": t["imported_type_check_names"],
         "invocations": OUTCOMES[t["module"]].get("invocations", 0),
         "record_path": OUTCOMES[t["module"]].get("record_path"),
         "blocked_by": OUTCOMES[t["module"]].get("blocked_by", []),
         "original_entry": OUTCOMES[t["module"]].get("original_entry")}
        for t in TARGETS if t["module"] in OUTCOMES]
    SUMMARY["verified_public_theorem_audits"] = sum(
        t["expected_audit_count"] for t in TARGETS
        if OUTCOMES.get(t["module"], {}).get("verification_status") == PASS)
    SUMMARY["verified_existing_canonical_modules"] = sum(
        t["verification_scope"] == "EXISTING_CANONICAL_SOURCE_VALIDATION"
        and OUTCOMES.get(t["module"], {}).get("verification_status") == PASS
        for t in TARGETS)
    SUMMARY["verified_existing_imported_api_audits"] = sum(
        len(t["imported_type_check_names"]) for t in TARGETS
        if OUTCOMES.get(t["module"], {}).get("verification_status") == PASS)
    SUMMARY["canonical_new_mathematics_credit"] = 0
    SUMMARY["verified_local_predicate_refutation_modules"] = sum(
        t["verification_scope"] == "LOCAL_PREDICATE_REFUTATION"
        and OUTCOMES.get(t["module"], {}).get("verification_status") == PASS
        for t in TARGETS)
    SUMMARY["usable_provider_count"] = len(PROVIDER_PINS)
    SUMMARY["artifact_count"] = len(ARTIFACT_HISTORY)
    SUMMARY["repository_api_mutations"] = 0
    SUMMARY["repository_checkpoint_operations"] = 0
    SUMMARY["root_bindings"] = {key: value["commit"] for key, value in ROOT_BINDINGS.items()}
    SUMMARY["excluded_prior_sources"] = list(EXCLUDED_PRIOR_SOURCES)
    return SUMMARY



def preserve_compile_stage(index, record, source_path, object_path):
    paths = [("source/" + record["module"].replace(".", "/") + ".lean", source_path)]
    label = "target" + str(index).zfill(3)
    source_receipt = EVIDENCE / (label + "-compile.json")
    write_json(source_receipt.relative_to(EVIDENCE).as_posix(), record)
    paths.append(("compile_receipt.json", source_receipt))
    for stream in ("stdout", "stderr"):
        paths.append(("compile." + stream + ".txt", EVIDENCE / (label + "-compile." + stream + ".txt")))
    if object_path.is_file():
        paths.append(("object/" + record["module"].replace(".", "/") + ".olean", object_path))
    emit_target_evidence(label + "-compile", record)
    return upload_package(label + "-compile", paths)

def preserve_final_stage(index, record):
    label = "target" + str(index).zfill(3)
    receipt_path = EVIDENCE / (label + "-final.json")
    write_json(receipt_path.relative_to(EVIDENCE).as_posix(), record)
    paths = [("complete_receipt.json", receipt_path)]
    for stage in record.get("stages", {}).values():
        for stream in ("stdout", "stderr"):
            paths.append(("logs/" + stage["label"] + "." + stream + ".txt",
                          EVIDENCE / (stage["label"] + "." + stream + ".txt")))
    if record.get("imported_audit_path"):
        paths.append(("imported_audit.lean", Path(record["imported_audit_path"])))
    for item in record.get("object_versions", []):
        if item["stage"] != "compile":
            paths.append(("additional_emitted_objects/" + item["stage"] + ".olean", Path(item["path"])))
    emit_target_evidence(label + "-result", record)
    return upload_package(label + "-result", paths)


def audit_bridge_probe(lean, env):
    specification = M["audit_probe"]
    if (specification["source"]["git_blob"] != "5d8d9acf66a37874984e19fcd87ad61cd3abf377"
            or specification["audit"]["git_blob"] != "1bbf054bfff84c3c873335d831bec8f22d691ea0"):
        raise RuntimeError("Changed reviewed private-audit probe")
    folder = ROOT / "audit_probe"
    folder.mkdir()
    source = blob(specification["source"]["git_blob"])
    audit = blob(specification["audit"]["git_blob"])
    checked(source, specification["source"], "Probe source")
    checked(audit, specification["audit"], "Probe imported audit")
    sp, op = folder / "FFBAPrivateAuditProbe.lean", folder / "FFBAPrivateAuditProbe.olean"
    ap = folder / "ProbeImportedAudit.lean"
    sp.write_bytes(source)
    ap.write_bytes(audit)
    penv = dict(env)
    penv["LEAN_PATH"] = str(folder) + os.pathsep + str(lean.parent.parent / "lib" / "lean")
    expected = ["_private.FFBAPrivateAuditProbe.0.FFBAPrivateAuditProbeNS.outerValue",
                "_private.FFBAPrivateAuditProbe.0.FFBAPrivateAuditProbeNS.Inner.nestedValue"]
    cr = run_process("probe-compile", [lean, "-j1", "-o", op, sp.name], folder, penv)
    inline = audit_output(cr, expected)
    record = {"schema": "FFBA_NONPROJECT_PRIVATE_AUDIT_BRIDGE_V1",
              "source": ident(source), "audit_source": ident(audit),
              "compile": cr, "inline_audit": inline,
              "project_source_entries": 0, "status": "PROBE_REJECTED"}
    original = file_identity(op) if op.is_file() else None
    record["object"] = original
    if inline["passed"] and original is not None and all(r["axioms"] == [] for r in inline["reports"]):
        ar = run_process("probe-imported-audit", [lean, "-j1", ap.name], folder, penv)
        imported = audit_output(ar, expected)
        record["imported"] = ar
        record["imported_audit"] = imported
        if imported["passed"] and all(r["axioms"] == [] for r in imported["reports"]):
            check_file(op, original, "SAME probe object after imported audit")
            record["status"] = "PROBE_PASS_NO_P196_CREDIT"


    write_json("audit_probe.json", record)
    paths = [("FFBAPrivateAuditProbe.lean", sp), ("ProbeImportedAudit.lean", ap),
             ("audit_probe.json", EVIDENCE / "audit_probe.json")]
    for stage in (cr, record.get("imported")):
        if stage is not None:
            for stream in ("stdout", "stderr"):
                paths.append((stage["label"] + "." + stream + ".txt",
                              EVIDENCE / (stage["label"] + "." + stream + ".txt")))
    if op.is_file():
        paths.append(("FFBAPrivateAuditProbe.olean", op))
    record["carrier"] = upload_package("audit-probe", paths)
    SUMMARY["audit_probe"] = {"status": record["status"], "carrier": record["carrier"],
                              "project_source_entries": 0}
    write_json("audit_probe.json", record)
    public_frame("audit-probe/record.json", (EVIDENCE / "audit_probe.json").read_bytes())
    if record["status"] != "PROBE_PASS_NO_P196_CREDIT":
        raise RuntimeError("Private audit bridge failed; every P196 source remains unentered")
    return record

def preserve_initial_context():
    reference = {"kind": "EXACT_ACCEPTED334_PLUS_TWENTY_THREE_ORIGINAL_PASS_COPY_ONLY_REFERENCE",
                 "donors": PROVIDERS["donors"], "installed_provider_count": len(INITIAL_PROVIDER_MODULES),
                 "provider_context_index": file_identity(EVIDENCE / "provider_context_index.json"),
                 "new_provider_archive_uploaded": False}
    write_json("initial_context_reference.json", reference)
    names = ("provider_context_index.json", "runtime_identity.json", "uploader_identity.json",
             "input_identity.json", "activation.json", "deadline.json", "read_only_diagnostic.json",
             "initial_context_reference.json")
    carrier = upload_package("initial-context-metadata", [(name, EVIDENCE / name) for name in names])
    SUMMARY["initial_context_carrier"] = carrier
    print("FFBA_INITIAL_CONTEXT_VALIDATED " + json.dumps({
        "run_id": RUN, "head": HEAD, "accepted_providers": 334, "original_FULL_PASS_providers": 23,
        "artifact": carrier, "provider_compiles": 0, "provider_replays": 0}), flush=True)
    return carrier


def capture_emitted_object(record, path, stage):
    if not path.is_file():
        return None
    identity = file_identity(path)
    versions = record.setdefault("object_versions", [])
    for old in versions:
        if old["identity"] == identity:
            return old
    folder = ROOT / "quarantine" / record["source"]["git_blob"]
    folder.mkdir(parents=True, exist_ok=True)
    destination = folder / (stage + ".olean")
    shutil.copyfile(path, destination)
    check_file(destination, identity, "Captured emitted object")
    value = {"stage": stage, "identity": identity, "path": str(destination)}
    versions.append(value)
    return value

def check_target(index, target, lean, checker, env):
    global CURRENT_RECORD, CURRENT_INDEX
    name = "target" + str(index).zfill(3)
    sp, op = module_path(target["module"], ".lean"), module_path(target["module"], ".olean")
    if sp.exists() or op.exists():
        raise RuntimeError("Target destination already exists")
    assert_provider_integrity()
    live_claim()
    record = {"schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1", "module": target["module"],
              "source": target["source"], "exact_source_utf8": target["source_utf8"],
              "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
              "expected_public_theorem_audits": len(target["audits"]),
              "expected_imported_axiom_reports": len(target["imported_audits"]),
              "expected_existing_api_type_checks": target["imported_type_check_names"],
              "canonical_new_mathematics_credit": 0,
              "source_catalog": M["source_catalog"], "source_catalog_index": index - 1,
              "input_manifest": ident(MANIFEST_PATH.read_bytes()), "source_commit": HEAD,
              "original_catalog_sequence": target["original_catalog_sequence"],
              "runtime_integrity_before": assert_runtime_integrity(),
              "record_path": "targets/" + name + ".json", "imports": target["imports"],
              "status": "UNENTERED", "stages": {}, "invocations": 0,
              "accepted_provider_compiles": 0, "accepted_provider_replays": 0}
    CURRENT_RECORD, CURRENT_INDEX = record, index
    OUTCOMES[target["module"]] = record


    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_bytes(SOURCE_BYTES[target["module"]])
    record["source_entry_claim_created"] = False
    record["root_original_binding_exists"] = target["source"]["git_blob"] in ROOT_BINDINGS
    record["intended_source_entry_file"] = GLOBAL_ENTRY_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    record["original_entry"] = reserve_original(target)
    record["source_entry_claim_created"] = True
    record["source_entry_claim_created_by_runner"] = False
    record["source_entry_claim_creation_authority"] = "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
    record["root_original_binding_validated"] = True
    record["local_exclusive_intent_created"] = True
    record["status"] = "ORIGINAL_ENTRY_CLAIMED_RESULT_UNCOLLECTED"
    write_json(name + ".json", record)
    result = run_process(name + "-compile", [lean, "-j1", "-o", op, sp.relative_to(CONTEXT)], CONTEXT, env)
    record["invocations"] = 1
    record["stages"]["compile"] = result
    record["inline_axiom_audit"] = audit_output(result, target["audits"])
    record["source_after"] = file_identity(sp)
    emitted = capture_emitted_object(record, op, "compile")
    if emitted is not None:
        record["object"] = emitted["identity"]
    clean_source = record["source_after"] == target["source"]
    compile_ok = (result["exit_code"] == 0 and not result["wall_timeout"] and clean_source
                  and emitted is not None and record["inline_axiom_audit"]["passed"])
    record["status"] = "COMPILE_COLLECTED_AWAITING_CHECKS" if compile_ok else "COMPILE_OR_INLINE_AUDIT_REJECTED"
    if not compile_ok:
        op.unlink(missing_ok=True)
    capture_path = Path(emitted["path"]) if emitted else ROOT / "no-emitted-object"
    record["compile_carrier"] = preserve_compile_stage(index, record, sp, capture_path)
    record["compile_preserved_before_checker"] = True
    write_json(name + ".json", record)
    if compile_ok and STOP_SIGNAL is None:
        kr = run_process(name + "-official-checker", [checker, "-v", target["module"]], CONTEXT, env)
        record["stages"]["official_checker"] = kr
        after_checker = capture_emitted_object(record, op, "after-checker")
        object_same = after_checker is not None and after_checker["identity"] == record["object"]
        record["status"] = "OFFICIAL_CHECKER_REJECTED"
        checker_ok = (kr["exit_code"] == 0 and not kr["wall_timeout"] and object_same
                      and ("replaying " + target["module"]) in kr["stdout"])


        if checker_ok and STOP_SIGNAL is None:
            audit_text = build_imported_audit(target)
            audit_path = ROOT / ("Audit" + str(index) + ".lean")
            audit_path.write_text(audit_text)
            record["imported_audit_path"] = str(audit_path)
            record["imported_audit_source_utf8"] = audit_text
            ar = run_process(name + "-imported-audit", [lean, "-j1", audit_path], CONTEXT, env)
            record["stages"]["imported_axiom_audit"] = ar
            record["imported_axiom_audit"] = audit_output(ar, target["imported_audits"])
            record["imported_api_type_checks"] = {
                "names": target["imported_type_check_names"],
                "command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",
                "passed": ar["exit_code"] == 0 and not ar["wall_timeout"],
                "source": ident(audit_text.encode())}
            after_audit = capture_emitted_object(record, op, "after-imported-audit")
            same = after_audit is not None and after_audit["identity"] == record["object"]
            record["status"] = PASS if same and record["imported_axiom_audit"]["passed"] else "IMPORTED_AXIOM_AUDIT_REJECTED"
    if STOP_SIGNAL is not None and record["status"] != PASS:
        record["status"] = "INTERRUPTED_AFTER_ORIGINAL_ENTRY"
    if file_identity(sp) != target["source"]:
        record["status"] = "SOURCE_IDENTITY_CHANGED_REJECTED"
    assert_provider_integrity()
    record["provider_source_objects_unchanged"] = True
    record["runtime_integrity_after"] = assert_runtime_integrity()
    record["verification_status"] = record["status"]
    if record["status"] != PASS:
        op.unlink(missing_ok=True)
    record["final_carrier"] = preserve_final_stage(index, record)
    record["transport_status"] = "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
    if record["status"] == PASS:
        PROVIDER_PINS[target["module"]] = {
            "source": target["source"], "object": record["object"], "imports": target["imports"],
            "origin": {"kind": "PRIOR_FULLY_CHECKED_PASS_THIS_COHORT",
                       "verification_scope": target["verification_scope"],
                       "source_inline_audits": len(target["audits"]),
                       "imported_api_type_checks": target["imported_type_check_names"],
                       "canonical_new_mathematics_credit": 0,
                       "root_binding_commit": record["original_entry"]["commit"],
                       "compile_carrier": record["compile_carrier"]["artifact_id"],
                       "final_carrier": record["final_carrier"]["artifact_id"]}}
    write_json(name + ".json", record)
    emit_target_evidence(name + "-complete", record)
    print("FFBA_ORIGINAL_TARGET_OUTCOME " + json.dumps({
        "run_id": RUN, "module": target["module"], "source": target["source"],
        "verification_status": record["verification_status"], "transport_status": record["transport_status"],
        "invocations": record["invocations"], "object": record.get("object"),
        "compile_artifact": record["compile_carrier"], "result_artifact": record["final_carrier"]}), flush=True)
    CURRENT_RECORD = None
    CURRENT_INDEX = None


def record_unentered(index, target, status, blockers=()):
    module = target["module"]
    source = target.get("source", target["source_identity"])
    roots = set()
    for name in blockers:
        prior = OUTCOMES.get(name, {})
        roots.update(prior.get("blocking_roots") or [name])
    record = {"module": module, "source": source, "status": status, "invocations": 0,
              "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
              "expected_public_theorem_audits": target["expected_audit_count"],
              "expected_imported_axiom_reports": target["expected_imported_audit_count"],
              "expected_existing_api_type_checks": target["imported_type_check_names"],
              "canonical_new_mathematics_credit": 0,
              "source_entry_claim_created": False,
              "root_original_binding_exists": source["git_blob"] in ROOT_BINDINGS,
              "root_binding_disposition": "HELD_ONCE_BOUND_NO_REENTRY" if source["git_blob"] in ROOT_BINDINGS else "NOT_OBSERVED",
              "blocked_by": list(blockers),
              "blocking_roots": sorted(roots),
              "record_path": "targets/target" + str(index).zfill(3) + ".json"}
    OUTCOMES[module] = record
    write_json(record["record_path"], record)
    return record

def finish_unentered(reason):
    records = []
    for index, target in enumerate(TARGETS, 1):
        if target["module"] in OUTCOMES:
            continue
        blockers = [i for i in target["imports"]
                    if i.startswith("P196.") and i not in PROVIDER_PINS]
        status = "UNENTERED_BLOCKED" if blockers else reason
        records.append(record_unentered(index, target, status, blockers))
    return records

def run_cohort(lean, checker, env):
    for index, target in enumerate(TARGETS, 1):
        if STOP_SIGNAL is not None:
            finish_unentered("UNENTERED_CANCELED")
            break
        if time.time() >= ENTRY_CUTOFF or API_REQUESTS + 150 > 750:
            finish_unentered("UNENTERED_TIME_OR_TRANSPORT_BUDGET")
            break
        blockers = [i for i in target["imports"] if i.startswith("P196.") and i not in PROVIDER_PINS]
        if blockers:
            record_unentered(index, target, "UNENTERED_BLOCKED", blockers)
            continue
        check_target(index, target, lean, checker, env)
    statuses = [OUTCOMES[t["module"]]["status"] for t in TARGETS]
    SUMMARY["status"] = "PASS" if all(s == PASS for s in statuses) else "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"


def collect_incomplete_target(exc):
    if CURRENT_RECORD is None:
        return
    record = CURRENT_RECORD
    record["exception"] = public_exception(exc)
    name = "target" + str(CURRENT_INDEX).zfill(3)
    if isinstance(exc, EntryBudgetReached) and "original_entry" not in record:
        record.update(status="UNENTERED_TIME_BUDGET", invocations=0,
                      source_entry_claim_created=False, root_binding_disposition="RETAIN_ANY_ROOT_BINDING_NO_REENTRY")
        module_path(record["module"], ".lean").unlink(missing_ok=True)
        write_json(name + ".json", record)
        emit_target_evidence(name + "-incomplete", record)
        return
    record["last_stage_status_before_exception"] = record["status"]
    prior = record.get("verification_status")
    record["verification_status"] = prior if prior is not None else "INCOMPLETE_FINAL_INTEGRITY_NOT_ESTABLISHED"
    record["status"] = "PASS_TRANSPORT_PENDING" if prior == PASS else "INCOMPLETE_AFTER_BINDING_OR_ENTRY"
    record["transport_status"] = "PENDING_NO_SOURCE_REENTRY"
    intent = EVIDENCE / "intents" / (name + "-compile.json")
    if intent.is_file():
        observed = json.loads(intent.read_text())
        record["compiler_intent"] = observed
        if observed.get("status") == "PROCESS_CREATED_RESULT_UNCOLLECTED":
            record["invocations"] = 1
    if name + "-compile" in CREATED_PROCESSES:
        record["invocations"] = 1
        record["process_created_observation"] = CREATED_PROCESSES[name + "-compile"]
    elif record.get("local_exclusive_intent_created") and not record.get("invocations"):
        record["invocations"] = None
        record["source_entry_uncertain"] = True
    path = module_path(record["module"], ".olean")
    capture_emitted_object(record, path, "infrastructure-stop")
    path.unlink(missing_ok=True)
    write_json(name + ".json", record)
    emit_target_evidence(name + "-incomplete", record)


def final_evidence_artifact():
    write_json("summary.json", current_summary())
    paths = [(p.relative_to(EVIDENCE).as_posix(), p)
             for p in sorted(EVIDENCE.rglob("*")) if p.is_file()]
    if CURRENT_RECORD is not None:
        for item in CURRENT_RECORD.get("object_versions", []):
            paths.append(("current_emitted_objects/" + item["stage"] + ".olean", Path(item["path"])))
    carrier = upload_package("cohort-final", paths)
    SUMMARY["final_evidence_carrier"] = carrier
    return carrier

class HttpWallDeadline:
    """A real wall timer spans opening, reading and JSON decoding, not only open()."""
    def __init__(self, seconds):
        self.seconds = seconds
    def __enter__(self):
        if self.seconds <= 0:
            raise RuntimeError("No HTTP wall-time budget remains")
        self.prior_handler = signal.getsignal(signal.SIGALRM)
        self.prior_timer = signal.getitimer(signal.ITIMER_REAL)
        if self.prior_timer[0] != 0:
            raise RuntimeError("Unexpected nested HTTP wall timer")
        def expire(signum, frame):
            raise TimeoutError("Read-only HTTP aggregate wall deadline reached")
        signal.signal(signal.SIGALRM, expire)
        signal.setitimer(signal.ITIMER_REAL, self.seconds)
        return self
    def __exit__(self, exc_type, exc, tb):
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, self.prior_handler)
        return False


def public_frame(label, data):
    """Bounded exact public bytes, or explicitly qualified redacted/omitted bytes."""
    global FRAME_BYTES
    if not re.fullmatch(r"[A-Za-z0-9_./-]+", label):
        raise RuntimeError("Invalid public evidence frame label")
    cleaned, redactions = redact_transport(data.decode("utf-8", errors="replace"))
    emitted = cleaned.encode()
    descriptor = {"label": label, "original": ident(data), "published": ident(emitted),
                  "redactions": redactions, "exact": emitted == data}
    if len(emitted) > 4 * 1024 * 1024 or FRAME_BYTES + len(emitted) > 16 * 1024 * 1024:
        descriptor.update(status="BOUNDED_FRAME_OMITTED_ARTIFACT_REQUIRED")
        print("FFBA_EVIDENCE_FRAME " + json.dumps(descriptor, sort_keys=True), flush=True)
        return descriptor
    FRAME_BYTES += len(emitted)
    descriptor.update(status="BEGIN", encoding="base64", chunk_bytes=12288)
    print("FFBA_EVIDENCE_FRAME " + json.dumps(descriptor, sort_keys=True), flush=True)
    for offset in range(0, len(emitted), 12288):
        print("FFBA_EVIDENCE_CHUNK " + json.dumps({
            "label": label, "offset": offset,
            "base64": base64.b64encode(emitted[offset:offset + 12288]).decode("ascii")}), flush=True)
    print("FFBA_EVIDENCE_END " + json.dumps({"label": label, "published": ident(emitted)}), flush=True)
    return descriptor


def emit_target_evidence(label, record):
    public_frame(label + "/receipt.json", (json.dumps(record, ensure_ascii=False, indent=2) + "\n").encode())
    for stage in record.get("stages", {}).values():
        for stream in ("stdout", "stderr"):
            path = EVIDENCE / (stage["label"] + "." + stream + ".txt")
            if path.is_file():
                public_frame(label + "/" + path.name, path.read_bytes())


def observe_http_failure(exc, context=None):
    global NETWORK_BLOCKED
    headers = exc.headers or {}
    context = context or {}
    safe_headers = {key: headers.get(key) for key in (
        "Retry-After", "X-RateLimit-Reset", "X-RateLimit-Remaining",
        "X-RateLimit-Limit", "X-RateLimit-Resource", "X-GitHub-Request-Id")
        if headers.get(key) is not None}
    record = {"transport": "read_only_http", "http_status": exc.code,
              "observed_at": time.time(), "request": context, "headers": safe_headers,
              "response_body_captured": False,
              "response_body_qualification": "Not read: retain bounded original request failure without another network operation.",
              "current_module": CURRENT_RECORD.get("module") if CURRENT_RECORD else None,
              "current_invocations": CURRENT_RECORD.get("invocations") if CURRENT_RECORD else 0,
              "source_binding_ids": sorted(ROOT_BINDINGS),
              "active_process": ACTIVE_PROCESS.pid if ACTIVE_PROCESS is not None else None}
    if exc.code in (401, 403, 429) or headers.get("Retry-After"):
        record["action"] = "STOP_ALL_NETWORK_AND_NEW_SOURCE_ENTRIES_NO_RETRY"
        NETWORK_BLOCKED = record
        write_json("network_backoff.json", record)
    else:
        record["action"] = "PROPAGATE_FAILURE_NO_RETRY_EXCEPT_EXPLICIT_SAME_ID_404_WAIT"
    write_json("http_failures/" + str(API_REQUESTS).zfill(4) + ".json", record)
    print("FFBA_HTTP_FAILURE " + json.dumps(record, sort_keys=True), flush=True)


def api(path, method="GET", payload=None, timeout=120):
    global API_REQUESTS
    network_allowed()
    if method != "GET" or payload is not None:
        raise RuntimeError("Repository API mutations are absent from this controller")
    allowed = (
        re.fullmatch(r"/git/blobs/[0-9a-f]{40}", path)
        or re.fullmatch(r"/commits/[0-9a-f]{40}", path)
        or re.fullmatch(r"/contents/" + re.escape(GLOBAL_ENTRY_PREFIX)
                        + r"/(?:" + "|".join(TARGET_SOURCES) + r")\.json\?ref=main", path)
        or path == "/issues/comments/" + str(OWNER_ANCHOR)
        or path == "/actions/runs/" + RUN
        or path == "/actions/runs/" + RUN + "/attempts/1/jobs?per_page=100"
        or re.fullmatch(r"/actions/artifacts/[0-9]+", path))
    if not allowed:
        raise RuntimeError("Endpoint outside the finite read-only route")
    if API_REQUESTS >= 750:
        raise RuntimeError("Finite read-only REST budget exhausted")
    if HTTP_METADATA_DEADLINE is not None:
        timeout = min(timeout, HTTP_METADATA_DEADLINE - time.monotonic())
    API_REQUESTS += 1
    context = {"sequence": API_REQUESTS, "method": "GET", "host": "api.github.com",
               "path": path.split("?", 1)[0], "stage": CONTROL_STAGE}
    req = urllib.request.Request(API + path, method="GET", headers={
        "Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
        "User-Agent": "FFBA-Root361-artifact-only-original-check",
        "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with HttpWallDeadline(timeout):
            with urllib.request.build_opener(NoRedirect).open(req, timeout=timeout) as response:
                status = response.status
                raw = response.read(8 * 1024 * 1024 + 1)
            if status != 200 or len(raw) > 8 * 1024 * 1024:
                raise RuntimeError("Read-only JSON response status or size is invalid")
            return json.loads(raw)
    except urllib.error.HTTPError as exc:
        observe_http_failure(exc, context)
        raise


def read_only_diagnostic_preflight():
    global RUN_METADATA
    run = api("/actions/runs/" + RUN)
    if (str(run["id"]) != RUN or run["run_attempt"] != 1 or run["head_sha"] != HEAD
            or run["event"] != "push" or run["head_branch"] != BRANCH
            or run["repository"]["full_name"] != REPO
            or run["path"] != M["workflow_path"]):
        raise RuntimeError("Actual original workflow/run binding differs")
    RUN_METADATA = run
    write_json("read_only_diagnostic.json", {
        "observed_run": {k: run[k] for k in ("id", "run_attempt", "head_sha", "workflow_id", "path", "event", "head_branch")},
        "repository_api_mutations": 0, "failed_git_data_checkpoint_endpoints_called": 0,
        "qualification": "A successful bounded run metadata read does not resolve or retry the earlier HTTP403."})
    print("FFBA_READ_ONLY_PREFLIGHT " + json.dumps({
        "run_id": RUN, "head": HEAD, "workflow_id": run["workflow_id"],
        "attempt": 1, "repository_api_mutations": 0}), flush=True)


def direct_dependency_plan(target):
    initial = {p["module"]: p for p in
               PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]}
    selected = {p["module"]: (index, p) for index, p in enumerate(TARGETS, 1)}
    target_index = selected[target["module"]][0]
    result = []
    for module in target["imports"]:
        if not module.startswith("P196."):
            continue
        if module in initial:
            provider = initial[module]
            result.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                           "source": provider["source"], "object": provider["object"]})
        else:
            index, provider = selected[module]
            if index >= target_index:
                raise RuntimeError("A fresh dependency must precede its consumer")
            result.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                           "source": provider["source"], "target_index": index,
                           "ordered_audits": provider["audits"],
                           "verification_scope": provider["verification_scope"],
                           "required_status": "REQUIRE_FULL_PASS",
                           "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
    return result


def resolve_direct_dependencies(target):
    resolved = []
    for plan in direct_dependency_plan(target):
        module = plan["module"]
        pin = PROVIDER_PINS.get(module)
        if pin is None:
            raise RuntimeError("A direct dependency has no admitted object")
        if pin["source"] != plan["source"]:
            raise RuntimeError("A direct dependency source changed")
        check_file(module_path(module, ".lean"), pin["source"], "Direct provider source")
        check_file(module_path(module, ".olean"), pin["object"], "Direct provider object")
        if plan["kind"] == "COPIED_EXACT_PROVIDER":
            if pin["object"] != plan["object"] or module not in INITIAL_PROVIDER_MODULES:
                raise RuntimeError("A copied direct dependency differs from its original pinned object")
            resolved.append({**plan, "resolution": "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"})
            continue
        index = plan["target_index"]
        provider = TARGETS[index - 1]
        record = OUTCOMES.get(module)
        if (record is None or provider["module"] != module or provider["source"] != plan["source"]
                or record.get("status") != PASS or record.get("verification_status") != PASS
                or record.get("transport_status") != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or record.get("invocations") != 1 or record.get("source_entry_claim_created") is not True
                or record.get("source_commit") != HEAD
                or record.get("input_manifest") != ident(MANIFEST_PATH.read_bytes())
                or record.get("source_catalog") != M["source_catalog"]
                or record.get("source_catalog_index") != index - 1
                or record.get("source") != provider["source"] or record.get("source_after") != provider["source"]
                or record.get("imports") != provider["imports"] or record.get("object") != pin["object"]
                or record.get("provider_source_objects_unchanged") is not True
                or record.get("compile_preserved_before_checker") is not True):
            raise RuntimeError("A planned dependency lacks the exact same-run durable FULL PASS")
        if set(record["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("A planned dependency is missing a verification stage")
        for stage in record["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or stage["exit_code"] != 0 or stage["wall_timeout"]):
                raise RuntimeError("A planned dependency stage was not successfully collected")
            for stream in ("stdout", "stderr"):
                check_file(EVIDENCE / (stage["label"] + "." + stream + ".txt"),
                           stage[stream + "_identity"], "Fresh dependency original stage stream")
        if "replaying " + module not in record["stages"]["official_checker"]["stdout"]:
            raise RuntimeError("A planned dependency checker did not replay its exact module")
        for key, stage, names in (
                ("inline_axiom_audit", "compile", provider["audits"]),
                ("imported_axiom_audit", "imported_axiom_audit", provider["imported_audits"])):
            audit = audit_output(record["stages"][stage], names)
            if not audit["passed"] or audit != record[key]:
                raise RuntimeError("A planned dependency exact ordered audit changed")
        if (record["imported_audit_source_utf8"] != build_imported_audit(provider)
                or record["runtime_integrity_before"]["status"] != "EXACT"
                or record["runtime_integrity_after"] != assert_runtime_integrity()
                or not record.get("object_versions")
                or any(v["identity"] != pin["object"] for v in record["object_versions"])):
            raise RuntimeError("A planned dependency object, runtime or imported script changed")
        source = provider["source"]["git_blob"]
        if source not in ROOT_BINDINGS or record["original_entry"]["commit"] != ROOT_BINDINGS[source]["commit"]:
            raise RuntimeError("A planned dependency lacks its exact Root original creation authority")
        for key in ("compile_carrier", "final_carrier"):
            carrier = record[key]
            if (carrier not in ARTIFACT_HISTORY or carrier["run"] != RUN or carrier["head"] != HEAD
                    or carrier["immutable_overwrite"] is not False
                    or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]):
                raise RuntimeError("A planned dependency lacks verified original artifact custody")
        origin = pin["origin"]
        if (origin["kind"] != "PRIOR_FULLY_CHECKED_PASS_THIS_COHORT"
                or origin["root_binding_commit"] != record["original_entry"]["commit"]
                or origin["compile_carrier"] != record["compile_carrier"]["artifact_id"]
                or origin["final_carrier"] != record["final_carrier"]["artifact_id"]):
            raise RuntimeError("A planned dependency provider admission is not its original FULL PASS")
        record_path = EVIDENCE / ("target" + str(index).zfill(3) + ".json")
        if json.loads(record_path.read_text()) != record:
            raise RuntimeError("A planned dependency's final local receipt changed")
        resolved.append({**plan, "object": pin["object"],
                         "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                         "original_binding_commit": record["original_entry"]["commit"],
                         "final_local_receipt": file_identity(record_path),
                         "compile_carrier": record["compile_carrier"],
                         "final_carrier": record["final_carrier"]})
    return resolved


def root_binding_expected(target):
    path = GLOBAL_ENTRY_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    return {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": REPO, "branch": BRANCH, "run_id": RUN, "run_attempt": 1,
        "head": HEAD, "workflow_id": RUN_METADATA["workflow_id"],
        "workflow_path": M["workflow_path"], "job_id": ACTUAL_JOB["id"],
        "job_name": M["workflow_job_name"], "owner_anchor": OWNER_ANCHOR,
        "claim_marker": CLAIM_MARKER, "manifest": ident(MANIFEST_PATH.read_bytes()),
        "controller": M["controller_identity"], "source_catalog": M["source_catalog"],
        "provider_catalog": M["provider_catalog"], "module": target["module"],
        "source": target["source"], "ordered_audits": target["audits"],
        "verification_scope": target["verification_scope"],
        "proof_claim": target["proof_claim"], "max_original_compiler_entries": 1,
        "probe_artifact": SUMMARY["audit_probe"]["carrier"]["artifact_id"],
        "initial_context_artifact": SUMMARY["initial_context_carrier"]["artifact_id"],
        "direct_project_dependency_plan": direct_dependency_plan(target),
        "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
        "excluded_prior_sources": list(EXCLUDED_PRIOR_SOURCES),
        "prior_http403_not_resolved_or_retried": True,
        "root_create_only_file_required": True, "global_entry_path": path,
    }


def root_file_creation_authority(target, binding_identity, allow_absent=False):
    begins, ends = LIVE_ANCHOR_BODY.count(ROOT_ADMISSION_BEGIN), LIVE_ANCHOR_BODY.count(ROOT_ADMISSION_END)
    if begins == 0 and ends == 0 and allow_absent:
        return None
    if begins != 1 or ends != 1:
        raise RuntimeError("No unique Root create-file admission block exists")
    begin = LIVE_ANCHOR_BODY.index(ROOT_ADMISSION_BEGIN) + len(ROOT_ADMISSION_BEGIN)
    end = LIVE_ANCHOR_BODY.index(ROOT_ADMISSION_END)
    if begin >= end:
        raise RuntimeError("Root admission delimiters are reversed")
    raw_admission = LIVE_ANCHOR_BODY[begin:end].strip()
    if "```" in raw_admission:
        raise RuntimeError("Root admission must contain raw JSON without Markdown fences")
    block = json.loads(raw_admission)
    if (not isinstance(block, dict)
            or set(block) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            or type(block["run_id"]) is not str or type(block["run_attempt"]) is not int
            or not isinstance(block["entries"], list)):
        raise RuntimeError("Root admission must match the exact typed seven-field manifest template")
    if (block.get("schema") != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1"
            or block.get("repository") != REPO or block.get("run_id") != RUN
            or block.get("run_attempt") != 1 or block.get("head") != HEAD
            or block.get("manifest") != ident(MANIFEST_PATH.read_bytes())):
        raise RuntimeError("Root creation admission belongs to a different original run")
    entries = block.get("entries", [])
    ids = [entry.get("source_git_blob") for entry in entries]
    if len(ids) > 6 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
        raise RuntimeError("Root source-file admission set differs")
    matches = [entry for entry in entries if entry["source_git_blob"] == target["source"]["git_blob"]]
    if not matches and allow_absent:
        return None
    if len(matches) != 1:
        raise RuntimeError("Missing exact Root create-file response")
    entry = matches[0]
    path = GLOBAL_ENTRY_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": binding_identity, "sha_argument_supplied": False}
    if (entry.get("tool") != "mcp__codex_apps__github_create_file"
            or entry.get("request") != expected_request
            or entry.get("response_disposition") != "ORIGINAL_SUCCESS_RESULT_COLLECTED"):
        raise RuntimeError("Only the supported original create_file response authorizes the binding")
    result = entry.get("response", {})
    if set(result) != {"commit_sha"} or not re.fullmatch(r"[0-9a-f]{40}", result.get("commit_sha", "")):
        raise RuntimeError("Root create_file must provide its exact original commit_sha response")
    commit = api("/commits/" + result["commit_sha"], timeout=15)
    files = commit.get("files", [])
    if (commit.get("sha") != result["commit_sha"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path
            or files[0].get("status") != "added" or files[0].get("sha") != binding_identity["git_blob"]):
        raise RuntimeError("Original Root creation commit is not the exact single added source-binding file")
    return {"original_connector_record": entry, "commit": result["commit_sha"],
            "single_added_file_commit_verified": True,
            "creation_method_authority": "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
            "HTTP_status_not_exposed_by_connector": True}


def read_root_binding(target, allow_absent=False):
    source = target["source"]["git_blob"]
    path = GLOBAL_ENTRY_PREFIX + "/" + source + ".json"
    try:
        content = api("/contents/" + path + "?ref=main", timeout=15)
    except urllib.error.HTTPError as exc:
        if allow_absent and exc.code == 404 and NETWORK_BLOCKED is None:
            return None
        raise
    if (content.get("type") != "file" or content.get("path") != path
            or content.get("encoding") != "base64"
            or not re.fullmatch(r"[0-9a-f]{40}", content.get("sha", ""))
            or not isinstance(content.get("size"), int) or not 0 < content["size"] <= 65536):
        raise RuntimeError("Global source-entry path is not the expected bounded ordinary file")
    encoded = re.sub(r"\s+", "", content["content"])
    raw = base64.b64decode(encoded, validate=True)
    identity = checked(raw, {"bytes": content["size"], "git_blob": content["sha"]}, "Global original source-binding file")
    binding = json.loads(raw)
    if binding != root_binding_expected(target):
        raise RuntimeError("Global source file is already bound differently; no overwrite or entry is allowed")
    authority = root_file_creation_authority(target, identity, allow_absent=allow_absent)
    if authority is None:
        return None
    result = {"commit": authority["commit"], "binding_path": path,
              "binding_identity": identity, "binding": binding,
              "creation_authority": authority, "created_by_this_controller": False,
              "readback_complete": True, "observed_ref": BRANCH}
    prior = ROOT_BINDINGS.get(source)
    if prior is not None and (prior["commit"] != result["commit"]
                              or prior["binding_identity"] != result["binding_identity"]):
        raise RuntimeError("Original global source binding changed; no process entry is authorized")
    write_json("root_bindings/" + source + ".json", result)
    return result


def await_root_bindings():
    global HTTP_METADATA_DEADLINE
    if SUMMARY.get("audit_probe", {}).get("status") != "PROBE_PASS_NO_P196_CREDIT":
        raise RuntimeError("Root source-binding wait requires a validated nonproject probe")
    if len(INITIAL_PROVIDER_MODULES) != 357:
        raise RuntimeError("Root source-binding wait requires the exact copied context")
    deadline = min(time.monotonic() + 600,
                   time.monotonic() + max(0, ENTRY_CUTOFF - time.time()))
    requests = {t["source"]["git_blob"]: root_binding_expected(t) for t in TARGETS}
    write_json("root_reservation_requests.json", requests)
    print("FFBA_ROOT_RESERVATION_REQUESTS " + json.dumps(requests, sort_keys=True), flush=True)
    HTTP_METADATA_DEADLINE = deadline
    try:
        for poll in range(20):
            require_entry_budget()
            live_claim()
            for target in TARGETS:
                source = target["source"]["git_blob"]
                if source in ROOT_BINDINGS:
                    continue
                result = read_root_binding(target, allow_absent=True)
                if result is not None:
                    ROOT_BINDINGS[source] = result
            if len(ROOT_BINDINGS) == len(TARGETS):
                print("FFBA_ROOT_BINDINGS_VALIDATED " + json.dumps({
                    "run_id": RUN, "attempt": 1, "head": HEAD,
                    "source_commits": {key: value["commit"] for key, value in ROOT_BINDINGS.items()}}), flush=True)
                return
            remaining = deadline - time.monotonic()
            if poll == 19 or remaining <= 15:
                break
            time.sleep(min(15, remaining))
    finally:
        HTTP_METADATA_DEADLINE = None
    raise EntryBudgetReached("No project process: exact Root original-run source bindings were not available within the finite wait")


def reserve_original(target):
    require_entry_budget()
    source = target["source"]["git_blob"]
    if source not in ROOT_BINDINGS or source in EXCLUDED_PRIOR_SOURCES:
        raise RuntimeError("No exact fresh Root source binding exists")
    binding = read_root_binding(target)
    resolved = resolve_direct_dependencies(target)
    require_entry_budget()
    path = EVIDENCE / "local_source_entries" / (source + ".json")
    path.parent.mkdir(parents=True, exist_ok=True)
    entry = {**binding, "local_status": "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN",
             "source_invocations": 0, "repository_write_by_runner": False,
             "resolved_project_providers_before_entry": resolved,
             "once_only_claim_remains_held_on_any_failure": True}
    with path.open("xb") as stream:
        stream.write((json.dumps(entry, ensure_ascii=False, indent=2) + "\n").encode())
    public_frame("source-entry/" + source + ".json", path.read_bytes())
    return entry

def main():
    global CONTROL_STAGE
    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    final_carrier = None
    try:
        CONTROL_STAGE = "READ_ONLY_PREFLIGHT"
        preflight()
        CONTROL_STAGE = "PINNED_RUNTIME_AND_OFFICIAL_CHECKER_SETUP"
        lean, checker, env = setup_runtime()
        CONTROL_STAGE = "OFFICIAL_ARTIFACT_RUNTIME_SETUP"
        setup_uploader()
        CONTROL_STAGE = "NONPROJECT_PRIVATE_AUDIT_PROBE"
        audit_bridge_probe(lean, env)
        CONTROL_STAGE = "EXACT_ACCEPTED334_PLUS_TWENTY_THREE_ORIGINAL_PASS_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_SIX_FRESH_SOURCE_CHECKS"
        SUMMARY["status"] = "RUNNING_NEW_TOPOLOGICAL_SOURCES"
        run_cohort(lean, checker, env)
    except Exception as exc:
        if ACTIVE_PROCESS is not None:
            request_stop(signal.SIGTERM, None)
            try:
                ACTIVE_PROCESS.wait(timeout=30)
            except subprocess.TimeoutExpired:
                pass
        SUMMARY["status"] = "INCOMPLETE"
        SUMMARY["exception"] = public_exception(exc)
        SUMMARY["exception_stage"] = CONTROL_STAGE
        print("FFBA_CONTROLLER_EXCEPTION " + json.dumps({
            "stage": CONTROL_STAGE, "exception": SUMMARY["exception"]}), flush=True)
        try:
            collect_incomplete_target(exc)
        except Exception as collection_error:
            SUMMARY["collection_error"] = public_exception(collection_error)
        finish_unentered("UNENTERED_INFRASTRUCTURE_STOP")
    finally:
        CONTROL_STAGE = "FINAL_ORIGINAL_EVIDENCE"
        write_json("summary.json", current_summary())
        public_frame("cohort/summary-before-final-artifact.json", (EVIDENCE / "summary.json").read_bytes())
        if UPLOADER is not None and NETWORK_BLOCKED is None:
            try:
                final_carrier = final_evidence_artifact()
            except Exception as preservation_error:
                SUMMARY["final_preservation_error"] = public_exception(preservation_error)
                print("FFBA_FINAL_PRESERVATION_ERROR " + json.dumps(
                    SUMMARY["final_preservation_error"]), flush=True)
                write_json("final_preservation_error.json", SUMMARY["final_preservation_error"])
        elif NETWORK_BLOCKED is not None:
            SUMMARY["final_transport_status"] = "STOPPED_AFTER_OBSERVED_DENIAL_NO_RETRY"
        else:
            SUMMARY["final_transport_status"] = "OFFICIAL_UPLOADER_NOT_INITIALIZED"
        write_json("summary.json", current_summary())
        public_frame("cohort/final-summary.json", (EVIDENCE / "summary.json").read_bytes())
    print("FFBA_ORIGINAL_COHORT_OUTCOME " + json.dumps({
        "status": SUMMARY["status"], "selected_sources": list(TARGET_SOURCES),
        "fully_checked_passes": sum(r.get("verification_status") == PASS for r in OUTCOMES.values()),
        "artifact_verified_passes": sum(r["status"] == PASS for r in OUTCOMES.values()),
        "unentered": sum(r["status"].startswith("UNENTERED") for r in OUTCOMES.values()),
        "rest_requests": API_REQUESTS, "repository_api_mutations": 0,
        "artifacts": len(ARTIFACT_HISTORY), "final_carrier": final_carrier,
        "prior_sources_excluded_from_this_cohort": list(EXCLUDED_PRIOR_SOURCES),
        "p196_impossibility_claims": 0}), flush=True)
    return 0 if SUMMARY["status"] == "PASS" and final_carrier is not None else 1


if __name__ == "__main__":
    sys.exit(main())
