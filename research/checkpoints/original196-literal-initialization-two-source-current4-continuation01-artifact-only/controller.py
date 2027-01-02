#!/usr/bin/env python3
"""Two unchanged literal initialization sources under exact original-zero-entry continuation.
SOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates only continuation bindings.
The original global files, distinct zero-entry statuses and four accepted copies remain literal.
The geometry consumer requires the same-run support FULL PASS before local intent and each process.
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
PREFIX = "research/checkpoints/original196-literal-initialization-two-source-current4-continuation01-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original196-literal-initialization-two-source-current4-continuation01-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8211901373
CLAIM_MARKER = "ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_CONTINUATION01_ARTIFACT_ONLY_HOSTED_RESERVED"
TARGET_SOURCES = ("6c50ae21375785baf7a50bb111901d632795f878", "72f84996bd55006839ad1d316733b646d7b154b0")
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
    "finite_observer_results_do_not_establish_P196": True, "p196_impossibility_claims": 0,
}

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3", "bcc6e37845e38b79d19f76624d9a71be148ff7c9", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "4352d49a986003e9fe1dab52714233109faf099a", "3909b7a1d8a2e90fd84dc0aa376965aa60342407", "48e519de0dbdbcdeb43144a855bc56de75e0bb3e", "ebc1388c7ac2776911ea7f8224180d89d18bf9fb", "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "b8cbeabbe2e037a3d2c899002acb4b447609b163", "e44b8bfe5361720837db4ebccad28e9d7ac8a2da", "aa53a52fc6d4303d5159678e05e26d092df3f56d", "cec139129bd249c277312632f7dc9a6589dd71ab", "0bbb3d636457794a2c78b871bd5b1232e62509af", "4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb", "936e2df6389e74e4d020f2faee2bf9aea77d8f0f", "9db953ecf6fdbe4ab107beeda095cc908102065d", "d4345497be977509ee01f9f9fad20ac249d169c5", "4bc0ed5e9cd28ce8f1eda68126aa948730d789e1", "7a6c51b38ea907c087e0b225400186ec61bffb79", "9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_LITERAL_INITIALIZATION4_ZERO_ENTRY_CONTINUATION01_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_LITERAL_INITIALIZATION4_ZERO_ENTRY_CONTINUATION01_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0

TARGET_SPECS = json.loads(r'''[
  {
    "module": "P196.VerticalStack.LiteralCore",
    "source": {
      "bytes": 9245,
      "sha256": "7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63",
      "git_blob": "6c50ae21375785baf7a50bb111901d632795f878"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerOutput"
    ],
    "audits": [
      "Fusion196.VerticalStack.vertical_cons_iff",
      "Fusion196.VerticalStack.row_actual_unique",
      "Fusion196.VerticalStack.vertical_actual",
      "Fusion196.VerticalStack.vertical_complete"
    ],
    "type_checks": [],
    "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
    "proof_claim": "Exact literal vertical-stack transition contracts over the accepted Output module; no all-time safety claim.",
    "predecessor": {
      "disposition": "FRESH_IMPORT_CORRECTED_SUPPORT_NATIVE_PENDING",
      "original_support": "9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab",
      "original_support_native_qualification": "UNRECOVERED_NOT_ASSUMED",
      "exact_import_delta": {
        "bytes": 19851,
        "sha256": "89eb3a335787059858bf46cfde000ad3fa9d9ed1cb242f42367aeb37ea68b712",
        "git_blob": "5000639190fb419b7eecf0c41851b79cb8b1e24e"
      }
    }
  },
  {
    "module": "P196.VerticalStack.LiteralInitialTerminalGeometry",
    "source": {
      "bytes": 6284,
      "sha256": "f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538",
      "git_blob": "72f84996bd55006839ad1d316733b646d7b154b0"
    },
    "imports": [
      "P196.VerticalStack.LiteralCore"
    ],
    "audits": [
      "Fusion196.VerticalStack.literal_initial_terminal_cases",
      "Fusion196.VerticalStack.literal_initial_terminal_length",
      "Fusion196.VerticalStack.literal_initial_terminal_not_bad"
    ],
    "type_checks": [],
    "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
    "proof_claim": "SAME initialized trace terminal geometry and original BadWord exclusion at this literal initialization boundary; high-budget closure remains open.",
    "predecessor": {
      "disposition": "FRESH_NEW_GEOMETRY_SOURCE_NO_PREVIOUS_NATIVE_ENTRY"
    }
  }
]''')

PROVIDER_SPECS = json.loads(r'''[
  {
    "module": "P196.Foundations.LychrelDigitSums",
    "source": {
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "bytes": 218799,
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
    },
    "object": {
      "bytes": 13922984,
      "git_blob": "63f80c5d3211e3835241337b7622593246519fb3",
      "sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    },
    "imports": [
      "Std"
    ],
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "descriptor": {
        "bytes": 1191,
        "sha256": "da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef",
        "git_blob": "d5a201c7e0d15f6f522e3f722c53236267468207"
      },
      "payload": {
        "git_blob": "2872ff56eb3ebb460810ea86a150f475adc8d97a",
        "bytes": 4623361,
        "sha256": "c231dd4b9d490066458d1a632fb34619b6439cbee68ee08dde7e19e5890f3e14"
      },
      "maximum_decoded_bytes": 13922985
    },
    "canonical_provider_index": 1,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 23502,
      "git_blob": "70e148b30dbec20262793ff71421e93ea1dc87a8",
      "sha256": "f191489d9a0550ce9939bc926e186b2bf9d9236c5f325b3c9f2fdffd203fd67e"
    }
  },
  {
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
    "source": {
      "git_blob": "7742b0b922e0e2de96fa9fba46253f11d211bac2",
      "bytes": 3209,
      "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
    },
    "object": {
      "bytes": 360240,
      "git_blob": "9fbc6057e834119daa7e89f4c6dfc5c60e35da1b",
      "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
    },
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 360240,
        "git_blob": "9fbc6057e834119daa7e89f4c6dfc5c60e35da1b",
        "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
      }
    },
    "canonical_provider_index": 2,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 2068,
      "git_blob": "af5874705c1e3bf2c3b6799a0c0ae073a6af76bc",
      "sha256": "a1503a5ac36c61321310a2dc76c9ba3264b202feed732b0203064d174e4c16ca"
    }
  },
  {
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerPath",
    "source": {
      "git_blob": "c7405852744dc641967344df5da46c808046bad2",
      "bytes": 7538,
      "sha256": "9ac8ba4160445966507951b6f3d2d5b5c4bae6af12d4c87d2f6ecb8ac170614b"
    },
    "object": {
      "bytes": 505216,
      "git_blob": "1c7d1356cdfb7b3c223c9b3fbe54497d235596ae",
      "sha256": "677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 505216,
        "git_blob": "1c7d1356cdfb7b3c223c9b3fbe54497d235596ae",
        "sha256": "677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d"
      }
    },
    "canonical_provider_index": 3,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 3713,
      "git_blob": "2c21c534afc58e41b174cb9f6798710b7bce2dee",
      "sha256": "5276be9f4354a4e9ae6b77f0fbe8329d4fc6dc376c75230cecd96e685103c2e8"
    }
  },
  {
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerOutput",
    "source": {
      "git_blob": "377db9fe9000bb12d373e543c10f0dbcbd52c2d7",
      "bytes": 7671,
      "sha256": "8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26"
    },
    "object": {
      "bytes": 749376,
      "git_blob": "d0f0c92c2e96705e6774a7e4051640fc63fe3a1b",
      "sha256": "e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerPath"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 749376,
        "git_blob": "d0f0c92c2e96705e6774a7e4051640fc63fe3a1b",
        "sha256": "e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b"
      }
    },
    "canonical_provider_index": 5,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 2710,
      "git_blob": "ea93193a48b70a555312c32f31e4f0e43e56bce5",
      "sha256": "a30dfb1f9d302e085b63fa5741155158fdc644eaee3cfd69d24774bb047e0317"
    }
  }
]''')

COPY_AUTHORITIES = json.loads(r'''{
  "providers528": {
    "bytes": 26801,
    "sha256": "7d0cec5137841a630da245c676c5e554140131f60ffdd064277d0ee75ba151b0",
    "git_blob": "9224e2259f951d2ec4aa0f55b87bad75aec8e8dc"
  },
  "retiming628": {
    "bytes": 37310,
    "sha256": "41951b80a89b2df39ae5f342b0fb60ee9842f807a2312af360a2b0412c59b2fb",
    "git_blob": "6781df1e0801da3b8d3cd719e6768026b3a63b45"
  },
  "foundation_carrier_descriptor": {
    "bytes": 1191,
    "sha256": "da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef",
    "git_blob": "d5a201c7e0d15f6f522e3f722c53236267468207"
  },
  "foundation_original_authority": {
    "bytes": 259160,
    "sha256": "736e90b59a5aaf21c48249fcaaa2d4240786b7992822baea1dddaf8b807161b0",
    "git_blob": "854a524d1a0e46489870088fcd4cb9122cda5458"
  },
  "current_provider_catalog": {
    "bytes": 131269,
    "sha256": "ae5f1aefa4d764ff4e647c3356f7946f96f33c215657d4da51e49cf85146ba03",
    "git_blob": "9074621e74764e17c0b82659f42a0a1c8097f76a"
  },
  "original_guard6_cache": {
    "bytes": 66969,
    "sha256": "68bc4527516974507c43450444df3149c700ea8e78a3dad70d386ca066e27a5b",
    "git_blob": "1517a159c00f70edca6ccd88f9b0a8f67b1b2c7b"
  },
  "later_object_portability": {
    "bytes": 6485,
    "sha256": "3bb8f44c6c71bbbe6f34951c19421bc639d38b3b4ba9bf13826f8c36c4dd42c1",
    "git_blob": "001015fe6172f29de23b34436108c3ab16b5102d"
  }
}''')

COPY_RUNTIME = json.loads(r'''{
  "lean": "4.19.0 (6caaee842e94)",
  "toolchain": "leanprover/lean4:v4.19.0",
  "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
  "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
  "checker_revision": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
  "standard_object_catalog": {
    "bytes": 260922,
    "git_blob": "c61513526f4dbc8d56dbc2e006df20a49d046dfc",
    "sha256": "1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2"
  }
}''')

MOD11_ORIGINAL_PROVIDER_SPECS = json.loads(r'''[
  {
    "module": "P196.Foundations.LychrelDigitSums",
    "source": {
      "bytes": 218799,
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
    },
    "object": {
      "bytes": 13922984,
      "git_blob": "63f80c5d3211e3835241337b7622593246519fb3",
      "sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    },
    "imports": [
      "Std"
    ],
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "descriptor": {
        "bytes": 1191,
        "sha256": "da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef",
        "git_blob": "d5a201c7e0d15f6f522e3f722c53236267468207"
      },
      "payload": {
        "git_blob": "2872ff56eb3ebb460810ea86a150f475adc8d97a",
        "bytes": 4623361,
        "sha256": "c231dd4b9d490066458d1a632fb34619b6439cbee68ee08dde7e19e5890f3e14"
      },
      "maximum_decoded_bytes": 13922985
    }
  },
  {
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
    "source": {
      "bytes": 3209,
      "git_blob": "7742b0b922e0e2de96fa9fba46253f11d211bac2",
      "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
    },
    "object": {
      "bytes": 360240,
      "git_blob": "9fbc6057e834119daa7e89f4c6dfc5c60e35da1b",
      "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
    },
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 360240,
        "git_blob": "9fbc6057e834119daa7e89f4c6dfc5c60e35da1b",
        "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
      }
    }
  }
]''')
MOD11_ORIGINAL_COPY_AUTHORITIES = json.loads(r'''{
  "providers528": {
    "bytes": 26801,
    "sha256": "7d0cec5137841a630da245c676c5e554140131f60ffdd064277d0ee75ba151b0",
    "git_blob": "9224e2259f951d2ec4aa0f55b87bad75aec8e8dc"
  },
  "retiming628": {
    "bytes": 37310,
    "sha256": "41951b80a89b2df39ae5f342b0fb60ee9842f807a2312af360a2b0412c59b2fb",
    "git_blob": "6781df1e0801da3b8d3cd719e6768026b3a63b45"
  },
  "foundation_carrier_descriptor": {
    "bytes": 1191,
    "sha256": "da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef",
    "git_blob": "d5a201c7e0d15f6f522e3f722c53236267468207"
  },
  "foundation_original_authority": {
    "bytes": 259160,
    "sha256": "736e90b59a5aaf21c48249fcaaa2d4240786b7992822baea1dddaf8b807161b0",
    "git_blob": "854a524d1a0e46489870088fcd4cb9122cda5458"
  }
}''')
MOD11_PROVIDER_SPEC = json.loads(r'''{
  "module": "P196.Original196FirstCountFourModEleven",
  "source": {
    "bytes": 12310,
    "sha256": "8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2",
    "git_blob": "1da8e621ef4539a14761c2170cda665835745d38"
  },
  "object": {
    "bytes": 1004760,
    "sha256": "6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534",
    "git_blob": "9672bd7fb1205247c3f5209e6890eb5907fd76b8"
  },
  "imports": [
    "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
  ],
  "transport": {
    "kind": "RAW_GIT",
    "payload": {
      "bytes": 1004760,
      "sha256": "6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534",
      "git_blob": "9672bd7fb1205247c3f5209e6890eb5907fd76b8"
    }
  },
  "qualification": {
    "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
    "policy": {
      "bytes": 11485,
      "sha256": "747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b",
      "git_blob": "e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34"
    },
    "original_receipt": {
      "bytes": 44499,
      "sha256": "634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7",
      "git_blob": "48ecd45487fb9ac6e7d98e9e64367f704e64fe35"
    },
    "Root_adoption": {
      "bytes": 26023,
      "sha256": "40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e",
      "git_blob": "851494979059adae0eb3180c4572c0d0113328e4"
    },
    "physical_readback": {
      "bytes": 1527,
      "sha256": "52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857",
      "git_blob": "2d17ad67101704341a2825fb4587bcf3be7bc5df"
    },
    "compiler_invocations_in_current_context": 0,
    "checker_replays_in_current_context": 0
  }
}''')
MOD11_COPY_POLICY_PIN = json.loads(r'''{
  "bytes": 11485,
  "sha256": "747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b",
  "git_blob": "e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34"
}''')
MOD11_COPY_POLICY = json.loads(r'''{
  "schema": "ORIGINAL196_ACCEPTED_MOD11_COPY_AUTHORITY_V1",
  "status": "PREPARED_EXACT_ORIGINAL_FULL_PASS_COPY_ONLY",
  "original_run_id": "53156075732",
  "original_job_id": 164605849754,
  "original_head": "c84335ba2121bf69c5fdfac6de1b9368aeef7b17",
  "original_attempt": 1,
  "original_target_index": 1,
  "original_binding_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
  "original_admission_schema": "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",
  "original_admission_begin": "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->",
  "original_admission_end": "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->",
  "pins": {
    "original_manifest": {
      "bytes": 50662,
      "sha256": "d528718dd83d49c3c1736a36297cd07e42986915c01cca5c7bc26b5ec99c77c4",
      "git_blob": "432125550fecb803d6017bd0ede996ace8f9f1d4"
    },
    "original_controller": {
      "bytes": 111904,
      "sha256": "f9267c859ed680207115d71f7adc5247946325718214b200a7304a7f3b20a3bc",
      "git_blob": "5f3c8efd1ff73f9596b14e88bc1c140b898a8033"
    },
    "original_source_catalog": {
      "bytes": 42806,
      "sha256": "471772988f8e64f1a5076863da79e75d81072fbcbcc96c81e8a38a697693500c",
      "git_blob": "b4317d65157093a4f19d6dd1bf7672f6841b3310"
    },
    "original_provider_catalog": {
      "bytes": 4229,
      "sha256": "55eae3d94b03a577d7a4c5f621db943a634d4dbb9580e87453d28f70099f3f90",
      "git_blob": "8f1985034f0615e28fb1d80365e8d227e322d53f"
    },
    "original_receipt": {
      "bytes": 44499,
      "sha256": "634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7",
      "git_blob": "48ecd45487fb9ac6e7d98e9e64367f704e64fe35"
    },
    "Root_adoption": {
      "bytes": 26023,
      "sha256": "40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e",
      "git_blob": "851494979059adae0eb3180c4572c0d0113328e4"
    },
    "terminal_metadata": {
      "bytes": 72972,
      "sha256": "71385f681fdf71e70b57eaca339c771ede909ae1846b1c0dda915685b5ea11b2",
      "git_blob": "5793c4f5bef6ae71b75b8cf771ce7f74b647a218"
    },
    "terminal_summary": {
      "bytes": 43430,
      "sha256": "97736dcb4fa381662058c38c2bf156c7f2895c319c46123b1edbd94b8d3e91b1",
      "git_blob": "dbdc6de4ce674669b2aacd9feaedaadded6632e5"
    },
    "frame_index": {
      "bytes": 66014,
      "sha256": "802d6019b23479ad740a25cced3fdf96d49190ef5c726867c3fdec8b1b8ae053",
      "git_blob": "f11ecfcf6a71d22836ffe328b6116c456d11da9f"
    },
    "original_creation_custody": {
      "bytes": 70501,
      "sha256": "8020c49d2dc59647f5bffaa5f6d5667b24df9801366ea2e0a402c043848f9f30",
      "git_blob": "c100026b56c4976bf601caf80b777f8cb4c28c7c"
    },
    "original_admission_custody": {
      "bytes": 503221,
      "sha256": "1b462f0e113c7a2bc3bef943ed95c1e65b8527a55dc2a025a10d5a06d066fc22",
      "git_blob": "68a67068c3aaadba991865b08bc053b6b47410e1"
    },
    "transport_receipt": {
      "bytes": 4785,
      "sha256": "69a781a2575a99106ff3d6844fd13c4effcbc74fd50932b9e4518788cb80fcaf",
      "git_blob": "dfd460ee0a1b9eff452378caf13668c2f6ecfa38"
    },
    "transport_reconstruction": {
      "bytes": 11453,
      "sha256": "601d82900b841d08861f3aa5928c58c1195e6ffeed4f9c67b8db33a0acc0a276",
      "git_blob": "7b71b9c5ae9a7b308f2a0a53b13854e2e9b983c3"
    },
    "physical_readback": {
      "bytes": 1527,
      "sha256": "52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857",
      "git_blob": "2d17ad67101704341a2825fb4587bcf3be7bc5df"
    }
  },
  "expected_provider": {
    "module": "P196.Original196FirstCountFourModEleven",
    "source": {
      "bytes": 12310,
      "sha256": "8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2",
      "git_blob": "1da8e621ef4539a14761c2170cda665835745d38"
    },
    "object": {
      "bytes": 1004760,
      "sha256": "6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534",
      "git_blob": "9672bd7fb1205247c3f5209e6890eb5907fd76b8"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 1004760,
        "sha256": "6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534",
        "git_blob": "9672bd7fb1205247c3f5209e6890eb5907fd76b8"
      }
    }
  },
  "ordered_audits": [
    "Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_original_predecessor",
    "Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_not_from_mod11_valid_source",
    "Agent107.FoldedTransducer.FirstCountFourModEleven.original196_source_mod11_after_five",
    "Agent107.FoldedTransducer.FirstCountFourModEleven.original196_first_alias_ne_after_six",
    "Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_after_six",
    "Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_all_times"
  ],
  "verification_scope": "PUBLIC_THEOREM_AUDITS",
  "proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
  "required_status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
  "required_invocations": 1,
  "required_stage_names": [
    "compile",
    "official_checker",
    "imported_axiom_audit"
  ],
  "required_reports": 6,
  "runtime": {
    "lean": "4.19.0 (6caaee842e94)",
    "toolchain": "leanprover/lean4:v4.19.0",
    "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
    "checker_revision": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "standard_object_catalog": {
      "bytes": 260922,
      "git_blob": "c61513526f4dbc8d56dbc2e006df20a49d046dfc",
      "sha256": "1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2"
    }
  },
  "original_compile_carrier": {
    "artifact_id": 18408326917,
    "artifact_name": "original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-compile",
    "run": "53156075732",
    "head": "c84335ba2121bf69c5fdfac6de1b9368aeef7b17",
    "outer_archive": {
      "bytes": 343633,
      "sha256": "087fc513ee26310ffeb3efa3f4a25df5482265fb7646fa4de558e0fab892d7bd"
    },
    "package": {
      "bytes": 343471,
      "sha256": "5b5e27677f9ce4afcb61917a18e2a0e55ac77f1874f294af26eaaa8f72d18e2e",
      "git_blob": "c4c1ed5a02675b8cc475eaad669770f1cfd3b134"
    },
    "package_member": "target001-compile.tar.gz",
    "transport": {
      "label": "target001-compile",
      "artifact_name": "original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-compile",
      "package": {
        "bytes": 343471,
        "sha256": "5b5e27677f9ce4afcb61917a18e2a0e55ac77f1874f294af26eaaa8f72d18e2e",
        "git_blob": "c4c1ed5a02675b8cc475eaad669770f1cfd3b134"
      },
      "exit_code": 0,
      "wall_timeout": false,
      "elapsed_seconds": 1.5689201350000133,
      "logs": {
        "stdout": {
          "original_identity": {
            "bytes": 3952,
            "sha256": "f00f443f8c0ccfb36559a361876006ac8a45bf4a9c70bee7b0af4c2b64c5f911",
            "git_blob": "3e814571dbf47400ebaf916f5eb5228c5008017b"
          },
          "published_identity": {
            "bytes": 3416,
            "sha256": "82e1dc6662a5619d1d2f99f052ee010d9d03773486bbc236a8a2bf06259c71c5",
            "git_blob": "291a2b707596c8dc51924ab9b397a5a645db7b06"
          },
          "redactions": 1,
          "published_path": "transport/target001-compile.stdout.txt"
        },
        "stderr": {
          "original_identity": {
            "bytes": 422,
            "sha256": "322624f7bcd6c8e1bcb4dd03f4e303bbd23a7ba5d178814f281bc7d0f49b0154",
            "git_blob": "46200c929d7d01700b05e6259a033d4809bf4735"
          },
          "published_identity": {
            "bytes": 422,
            "sha256": "322624f7bcd6c8e1bcb4dd03f4e303bbd23a7ba5d178814f281bc7d0f49b0154",
            "git_blob": "46200c929d7d01700b05e6259a033d4809bf4735"
          },
          "redactions": 0,
          "published_path": "transport/target001-compile.stderr.txt"
        }
      }
    },
    "immutable_overwrite": false
  },
  "original_result_carrier": {
    "artifact_id": 18408666986,
    "artifact_name": "original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-result",
    "run": "53156075732",
    "head": "c84335ba2121bf69c5fdfac6de1b9368aeef7b17",
    "outer_archive": {
      "bytes": 12527,
      "sha256": "ff6970c0f5ac48d50e5b6f8e03927ef08ebbd07c4950398fbade62800d5b2edb"
    },
    "package": {
      "bytes": 12367,
      "sha256": "36f8d332805e4906ab039e97db391cfad5506af48a123a25617eb265327d5678",
      "git_blob": "ba29b5168baba924d4e8b706c3e3b7fad199572a"
    },
    "package_member": "target001-result.tar.gz",
    "transport": {
      "label": "target001-result",
      "artifact_name": "original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-result",
      "package": {
        "bytes": 12367,
        "sha256": "36f8d332805e4906ab039e97db391cfad5506af48a123a25617eb265327d5678",
        "git_blob": "ba29b5168baba924d4e8b706c3e3b7fad199572a"
      },
      "exit_code": 0,
      "wall_timeout": false,
      "elapsed_seconds": 1.2683768760000191,
      "logs": {
        "stdout": {
          "original_identity": {
            "bytes": 3962,
            "sha256": "4b5a40cf2c7fc5dcf965b24fdbe1a85451110f1b3ee32a6098222ac5e05f1c11",
            "git_blob": "2db2c3c43e339db9aba38a8a4f9ad9b9f407c80d"
          },
          "published_identity": {
            "bytes": 3418,
            "sha256": "d930ac82e91c176cb271866b45e57cb9d930678c973a8d2fb85702af8a70eb12",
            "git_blob": "733bff0aa730df46c1cd2df08236a25d414fa254"
          },
          "redactions": 1,
          "published_path": "transport/target001-result.stdout.txt"
        },
        "stderr": {
          "original_identity": {
            "bytes": 422,
            "sha256": "673d3f9b3a368d84977e1e2bf13e275f5818cfb1e01602e8579dd9802e7c5749",
            "git_blob": "5458597686c02120d68583f866d4e0a3a4316283"
          },
          "published_identity": {
            "bytes": 422,
            "sha256": "673d3f9b3a368d84977e1e2bf13e275f5818cfb1e01602e8579dd9802e7c5749",
            "git_blob": "5458597686c02120d68583f866d4e0a3a4316283"
          },
          "redactions": 0,
          "published_path": "transport/target001-result.stderr.txt"
        }
      }
    },
    "immutable_overwrite": false
  },
  "physical_object_path": "research/checkpoints/original196-mod11-object-once-transport01/object/P196/Original196FirstCountFourModEleven.olean",
  "physical_object_commit": "c230b066bf419e461bcf058008e0b0cc665cb723",
  "transport_run_id": "53162057912",
  "transport_job_id": 164624624940,
  "transport_head": "f0713f69a8f185be0b46da0a1f868791309dde58",
  "copy_context": {
    "retained_legacy_providers": 2,
    "original_FULL_PASS_providers": 1,
    "total": 3,
    "donors": 0,
    "required": 3,
    "unused": 0
  },
  "limits_and_authority": {
    "accepted_source_compilers": 0,
    "accepted_provider_replays": 0,
    "original_job_log_endpoint_reads": 0,
    "author_binary_acquisitions": 0,
    "claim_mutations": 0
  },
  "qualification": "The proof provider is qualified by its original strict compiler, same-object official checker and imported audit receipt. The later transport only restores those exact bytes and supplies no new proof acceptance. The other accepted original cohort source eda26 is not copied here."
}''')
MOD11_COPY_VALIDATED = False
HISTORY_PROVIDER_SPEC = json.loads(r'''{
  "module": "P196.Original196ModElevenHistoryDomain",
  "source": {
    "bytes": 3436,
    "sha256": "a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2",
    "git_blob": "9a24550d2de2a7721d012966a395d3d244a88d6b"
  },
  "object": {
    "bytes": 121080,
    "sha256": "67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228",
    "git_blob": "45136df57102fed7aa13504d2e114cbf6627c5a8"
  },
  "imports": [
    "P196.Original196FirstCountFourModEleven"
  ],
  "transport": {
    "kind": "RAW_GIT",
    "payload": {
      "bytes": 121080,
      "sha256": "67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228",
      "git_blob": "45136df57102fed7aa13504d2e114cbf6627c5a8"
    }
  },
  "qualification": {
    "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
    "original_receipt": {
      "bytes": 77150,
      "sha256": "304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063",
      "git_blob": "e54c8bae590c1fc51a758b833af62016b989a28c"
    },
    "Root_adoption": {
      "bytes": 20553,
      "sha256": "765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96",
      "git_blob": "d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9"
    },
    "transport_receipt": {
      "bytes": 4784,
      "sha256": "a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46",
      "git_blob": "6ce9cc4122f50634c125345ef5e89ce256dd5979"
    },
    "transport_reconstruction": {
      "bytes": 2299,
      "sha256": "ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2",
      "git_blob": "381d69ca92a65b09cbc65baf28b03e628b7718c8"
    },
    "physical_readback": {
      "bytes": 1630,
      "sha256": "65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d",
      "git_blob": "c651ca507d3bbdf3b4f7e298322b3ac22ef7818d"
    },
    "original_source_invocations": 1,
    "raw_object_available": true,
    "compiler_invocations_in_current_context": 0,
    "checker_replays_in_current_context": 0
  }
}''')
HISTORY_EVIDENCE_PINS = json.loads(r'''{
  "native_receipt": {
    "bytes": 77150,
    "sha256": "304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063",
    "git_blob": "e54c8bae590c1fc51a758b833af62016b989a28c"
  },
  "Root_adoption": {
    "bytes": 20553,
    "sha256": "765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96",
    "git_blob": "d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9"
  },
  "transport_receipt": {
    "bytes": 4784,
    "sha256": "a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46",
    "git_blob": "6ce9cc4122f50634c125345ef5e89ce256dd5979"
  },
  "transport_reconstruction": {
    "bytes": 2299,
    "sha256": "ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2",
    "git_blob": "381d69ca92a65b09cbc65baf28b03e628b7718c8"
  },
  "physical_readback": {
    "bytes": 1630,
    "sha256": "65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d",
    "git_blob": "c651ca507d3bbdf3b4f7e298322b3ac22ef7818d"
  }
}''')
HISTORY_COPY_VALIDATED = False

D434_ORIGINAL_PROVIDER_CATALOG_PIN = {"bytes":284296,"sha256":"05a0b0757af683a60066236898a0a1d6fe5a6ad7620979ddf85947e99c0b4976","git_blob":"267fc925006e9ad2819043c9078108c32990ec0a"}
D434_PROVIDER_SPEC = json.loads(r'''{
  "module": "P196.OriginalCountObserver.ThirdModElevenAliasExclusion",
  "source": {
    "bytes": 15368,
    "sha256": "decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f",
    "git_blob": "d4345497be977509ee01f9f9fad20ac249d169c5"
  },
  "object": {
    "bytes": 470904,
    "sha256": "694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd",
    "git_blob": "e91d511e322813f0e57282bafa825828621f7b0b"
  },
  "imports": [
    "P196.OriginalForwardImage.TransducerLists",
    "P196.Original196ModElevenHistoryDomain"
  ],
  "transport": {
    "kind": "RAW_GIT",
    "payload": {
      "bytes": 470904,
      "sha256": "694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd",
      "git_blob": "e91d511e322813f0e57282bafa825828621f7b0b"
    }
  },
  "qualification": {
    "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
    "policy": {
      "bytes": 25731,
      "sha256": "83067f209d34b4456d2277f99a06cc7e69c009eb2b565cadc9ec225171eeac25",
      "git_blob": "a051811d3fda2716ed51a16ae6607a7edb166637"
    },
    "original_receipt": {
      "bytes": 61581,
      "sha256": "0d6669a2da496f83c8481369b920e313473d1a74f77af63cda5041663c8cbd94",
      "git_blob": "b5ef7e493345401a47a77b774b2dbf7ed9b340d9"
    },
    "Root_adoption": {
      "bytes": 19510,
      "sha256": "6bf03ea6aa14606726f8c280feaf9bf73408a9ecf7833cf64aa1f37be402fefe",
      "git_blob": "ea1740b1a54e353dfa769c006948e8e2268035ed"
    },
    "original_creation_custody": {
      "bytes": 98703,
      "sha256": "83dbd94bdc729c467df62d88d0a56c59cc05a3bcc48bd3d375f091c03221ad0d",
      "git_blob": "5898ecd154bfc202433b45cd24bb00e3e78948cb"
    },
    "original_raw_admission": {
      "bytes": 3989,
      "sha256": "5174da959f9a2b37f95ad660d1d7a5355a01ad44283dd1e8bf35ef06f0ac7118",
      "git_blob": "7e5a9e4a333b7d93431bdca2a4fa450761c41b61"
    },
    "transport_receipt": {
      "bytes": 4900,
      "sha256": "f83df6be189305250a8fbb2286f94761d3dd908c437d7b119d15c55a28428670",
      "git_blob": "f4058e408499adfbc51d67b99e2421fe25a1a762"
    },
    "physical_readback": {
      "bytes": 1744,
      "sha256": "ac5c4a4bde80a09e360cc2763871b84d67bf784b0ed7b984f0a98edc2056319f",
      "git_blob": "a5ab246f861886c7b6317d18eea5b180ac1ec78c"
    },
    "materialization": {
      "bytes": 1803,
      "sha256": "0d9e588473b5a25d5e6d3624b7b8e0cc1fd468fb3d8f314624e4dad87f4a25b1",
      "git_blob": "b4969ae94cc40ede100f1a421c7c4db7a013cb49"
    },
    "original_source_invocations": 1,
    "compiler_invocations_in_current_context": 0,
    "checker_replays_in_current_context": 0
  }
}''')
D434_COPY_POLICY_PIN = {"bytes":25731,"sha256":"83067f209d34b4456d2277f99a06cc7e69c009eb2b565cadc9ec225171eeac25","git_blob":"a051811d3fda2716ed51a16ae6607a7edb166637"}
D434_COPY_POLICY = json.loads(r'''{
  "schema": "P196_H10_D434_ORIGINAL_FULL_PASS_COPY_POLICY_V1",
  "status": "PINNED_ORIGINAL_ACCEPTANCE_AND_PHYSICAL_COPY_ONLY",
  "repository": "taco-jpg/p196-algorithm",
  "module": "P196.OriginalCountObserver.ThirdModElevenAliasExclusion",
  "source": {
    "bytes": 15368,
    "sha256": "decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f",
    "git_blob": "d4345497be977509ee01f9f9fad20ac249d169c5"
  },
  "object": {
    "bytes": 470904,
    "sha256": "694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd",
    "git_blob": "e91d511e322813f0e57282bafa825828621f7b0b"
  },
  "imports": [
    "P196.OriginalForwardImage.TransducerLists",
    "P196.Original196ModElevenHistoryDomain"
  ],
  "pins": {
    "source": {
      "bytes": 15368,
      "sha256": "decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f",
      "git_blob": "d4345497be977509ee01f9f9fad20ac249d169c5"
    },
    "original_manifest": {
      "bytes": 234753,
      "sha256": "5768c520aa2fbceb1b233fe142edc2f6acb6356d9ca9025cb24797bc4647e3ba",
      "git_blob": "7d514e5fed8df6ae8ca1f619c28e2ede4f4a44d4"
    },
    "original_providers": {
      "bytes": 284296,
      "sha256": "05a0b0757af683a60066236898a0a1d6fe5a6ad7620979ddf85947e99c0b4976",
      "git_blob": "267fc925006e9ad2819043c9078108c32990ec0a"
    },
    "original_source_catalog": {
      "bytes": 119693,
      "sha256": "7db8108a2fe6f3edab830fcac33e1ae979d2ab63304b4fa800df118729a19a4a",
      "git_blob": "8405e7ece23e494a3e931cc790be63e6dcdb2ff5"
    },
    "original_controller": {
      "bytes": 428042,
      "sha256": "ec65dcbb5a574e544adc8ff06f5b78fd9fec59b21ae29e3d881d614a0097ad44",
      "git_blob": "cf154f206dcb944646d6cea302986f4149f9110d"
    },
    "receipt": {
      "bytes": 61581,
      "sha256": "0d6669a2da496f83c8481369b920e313473d1a74f77af63cda5041663c8cbd94",
      "git_blob": "b5ef7e493345401a47a77b774b2dbf7ed9b340d9"
    },
    "Root_adoption": {
      "bytes": 19510,
      "sha256": "6bf03ea6aa14606726f8c280feaf9bf73408a9ecf7833cf64aa1f37be402fefe",
      "git_blob": "ea1740b1a54e353dfa769c006948e8e2268035ed"
    },
    "terminal_summary": {
      "bytes": 122097,
      "sha256": "7312396ed09e8af756ca298842748c02d49dd175753a9b6615862fea569d4923",
      "git_blob": "d0b29591e29e9cd367f563257992045eb14d5989"
    },
    "creation": {
      "bytes": 98703,
      "sha256": "83dbd94bdc729c467df62d88d0a56c59cc05a3bcc48bd3d375f091c03221ad0d",
      "git_blob": "5898ecd154bfc202433b45cd24bb00e3e78948cb"
    },
    "raw_admission": {
      "bytes": 3989,
      "sha256": "5174da959f9a2b37f95ad660d1d7a5355a01ad44283dd1e8bf35ef06f0ac7118",
      "git_blob": "7e5a9e4a333b7d93431bdca2a4fa450761c41b61"
    },
    "transport": {
      "bytes": 4900,
      "sha256": "f83df6be189305250a8fbb2286f94761d3dd908c437d7b119d15c55a28428670",
      "git_blob": "f4058e408499adfbc51d67b99e2421fe25a1a762"
    },
    "physical": {
      "bytes": 1744,
      "sha256": "ac5c4a4bde80a09e360cc2763871b84d67bf784b0ed7b984f0a98edc2056319f",
      "git_blob": "a5ab246f861886c7b6317d18eea5b180ac1ec78c"
    },
    "materialization": {
      "bytes": 1803,
      "sha256": "0d9e588473b5a25d5e6d3624b7b8e0cc1fd468fb3d8f314624e4dad87f4a25b1",
      "git_blob": "b4969ae94cc40ede100f1a421c7c4db7a013cb49"
    }
  },
  "required_input_names": [
    "source",
    "original_manifest",
    "original_providers",
    "original_source_catalog",
    "original_controller",
    "receipt",
    "Root_adoption",
    "terminal_summary",
    "creation",
    "raw_admission",
    "transport",
    "physical",
    "materialization"
  ],
  "original": {
    "run_id": 53220103949,
    "run_id_string": "53220103949",
    "attempt": 1,
    "job_id": 164808419417,
    "head": "cb4451a4a94a03f4e0471892559d4cd751ea2856",
    "source_catalog_index": 0,
    "target_index": 1,
    "status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
    "source_entries": 1,
    "creation_commit": "c70f294a01ccd6b0a75be20d50d107e86c70a3d4",
    "absence_head": "6971f0b52a66f8213b24760bface82fab74b9c08",
    "binding_identity": {
      "bytes": 12280,
      "sha256": "50849f751d9614192358a5b0f130d422828210c383e4da60ea567bf2935230cb",
      "git_blob": "564f6a19ebfa2341c6248cfc10f63dda99654375"
    },
    "binding": {
      "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
      "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
      "repository": "taco-jpg/p196-algorithm",
      "branch": "main",
      "run_id": "53220103949",
      "run_attempt": 1,
      "head": "cb4451a4a94a03f4e0471892559d4cd751ea2856",
      "workflow_id": 477255561,
      "workflow_path": ".github/workflows/original196-causal-repair-three-continuations-four-source-current12-ledger-repair01-artifact-only.yml",
      "job_id": 164808419417,
      "job_name": "Original196 causal repair three continuations current12 ledger repair01 artifact-only",
      "owner_anchor": 8211901373,
      "claim_marker": "ORIGINAL196_CAUSAL_REPAIR_THREE_CONTINUATIONS_FOUR_SOURCE_CURRENT12_LEDGER_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED",
      "manifest": {
        "bytes": 234753,
        "sha256": "5768c520aa2fbceb1b233fe142edc2f6acb6356d9ca9025cb24797bc4647e3ba",
        "git_blob": "7d514e5fed8df6ae8ca1f619c28e2ede4f4a44d4"
      },
      "controller": {
        "bytes": 428042,
        "sha256": "ec65dcbb5a574e544adc8ff06f5b78fd9fec59b21ae29e3d881d614a0097ad44",
        "git_blob": "cf154f206dcb944646d6cea302986f4149f9110d"
      },
      "source_catalog": {
        "bytes": 119693,
        "sha256": "7db8108a2fe6f3edab830fcac33e1ae979d2ab63304b4fa800df118729a19a4a",
        "git_blob": "8405e7ece23e494a3e931cc790be63e6dcdb2ff5"
      },
      "provider_catalog": {
        "bytes": 284296,
        "sha256": "05a0b0757af683a60066236898a0a1d6fe5a6ad7620979ddf85947e99c0b4976",
        "git_blob": "267fc925006e9ad2819043c9078108c32990ec0a"
      },
      "module": "P196.OriginalCountObserver.ThirdModElevenAliasExclusion",
      "source": {
        "bytes": 15368,
        "sha256": "decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f",
        "git_blob": "d4345497be977509ee01f9f9fad20ac249d169c5"
      },
      "ordered_audits": [
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.original_predecessor_mem",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_predecessor_list",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_predecessor_list",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_original_predecessor",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_original_predecessor",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_grandparent_no_valid_parent",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_third_image",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_has_valid_two_step_history",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.actual_has_valid_third_history",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_has_bad_word",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_closed",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_original_closed",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.canonical_after_eight",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_original_closed",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_literal_all_times",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_history_domain",
        "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.literal196_alias_ne_all_times"
      ],
      "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
      "proof_claim": "Original196 causal three-predecessor alias separation with exact all-width inverse coverage and original transition semantics; no global safety or CountEscape conclusion.",
      "max_original_compiler_entries": 1,
      "probe_artifact": 18433930800,
      "initial_context_artifact": 18432094861,
      "direct_project_dependency_plan": [
        {
          "kind": "COPIED_EXACT_PROVIDER",
          "module": "P196.OriginalForwardImage.TransducerLists",
          "source": {
            "git_blob": "7943a1ed61ec544abbcfd7c6c8d3f7c9934bb51e",
            "bytes": 11120,
            "sha256": "dec0e3260222c99bc96ca742eee3f62c0c57d7f07e3de283c3a8f982a03adea3"
          },
          "object": {
            "bytes": 470864,
            "git_blob": "f764590cf6e6ce840c620a326e0f0ebc9ef6aa7c",
            "sha256": "b5952dc7720e29a897ace5fa6ff14ebe9912c938fafed1e9dcf4c4d371459d10"
          }
        },
        {
          "kind": "COPIED_EXACT_PROVIDER",
          "module": "P196.Original196ModElevenHistoryDomain",
          "source": {
            "bytes": 3436,
            "sha256": "a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2",
            "git_blob": "9a24550d2de2a7721d012966a395d3d244a88d6b"
          },
          "object": {
            "bytes": 121080,
            "sha256": "67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228",
            "git_blob": "45136df57102fed7aa13504d2e114cbf6627c5a8"
          }
        }
      ],
      "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
      "excluded_prior_sources": [
        "ff757ba480beff4a76ad03a2d6b368e235f6de9e",
        "fa94213c3d10530f50330b157349c529443bee13",
        "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3",
        "6ab2122ed38cae13d168bf7dceae145031444ab2",
        "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a",
        "fe56594243e8da4d78bed368abf4e62a2c21c65b",
        "819d42ea27ccca785917dab9d58b7ce9973a7a41",
        "332ee5edce5b6a054738fc04c453872647254d3a",
        "dbe843ed77be6b1cf5a6aa39140c39296903728d",
        "14f2f968569289ecee9c3d7423af3b1202bdf4fe",
        "7698d0102016762e108876bf461522e678d01196",
        "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b",
        "73569257c839bbec34b0392efc60f2dc3aa2ffc9",
        "9670e96b77b167c676142e515e626a68fd6b5786",
        "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a",
        "bcdf157c85229fc2f93a9371c5d486a067c04837",
        "4244ed58705cab7c03e24a925dfb15fed7eb4abb",
        "e2e5036fcf38e72a14695630be909e2f9d610c3c",
        "737a86354873ae494fc0e5ee69defa255f7d1359",
        "d9a5d7fac25cf2d4aebade2faa835c77773fa02a",
        "304395ef5adab529319ebdc8ffaa0dccfe9497ea",
        "b6801715aaa302bda2ee833019933f91a83f0810",
        "6d2f8ab57a4ade820b9c3834fbdb592385b6d021",
        "aaac7deb63d005a9235316c82f2adcf680439c60",
        "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3",
        "c16149178a2a264ba17b444c96318e295481724e",
        "6e00d0a1bd535bd72147559d2204b67092647eba",
        "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b",
        "47a59a2b37cc479eb0ec30cf37f416baad8759e7",
        "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f",
        "eca14304955da1a39155a9e24ccc9684818708a3",
        "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c",
        "edcce14e0af076c2d5d8c876a9251729c6516537",
        "d94580f2fe56d20132962fc08a72745f004ffe13",
        "6fed135d1314f574562b7ccf6e09a63568a85221",
        "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
        "3a45701c54ebb8201a4501f3983a273109fb53cd",
        "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a",
        "5e2690f4d5ac765f84b5578a0d911d3c63446b63",
        "e33c5eae38a767f07dbd76def9d70eb6f9bba27a",
        "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25",
        "6893e564a826aae08160435adfd2130a7749592d",
        "2cffb794c905141f3e024d8eb01f609cd78bfebb",
        "9eefec72cefb59ca0534f13de3f5c9e8bef6f370",
        "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d",
        "655218248ad33ec242e6a6f0cc72a6d23299c80c",
        "4443e48af386eb948f5a6e3596f19b62d08392ff",
        "7da21f9d993fc67bafc394900485cd9b4d4ad5a8",
        "125d21dbedb34c9d374cc6467b3356550a6fbfa9",
        "afdf35ebdf45c94d29092524c9004a8cb8564aa6",
        "ac572f0702bf1c8f493ee6e390a96b5261d9134b",
        "6fec82011646e3f36fb2736223d71f4885a35d3a",
        "c34f4431e20b6fd8317e84627e6cb54fd2835b16",
        "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0",
        "6215c4ecd3827f5098d7760004873120e2dc1b5f",
        "12d241d49009082da68ddba379f77fc3619f8815",
        "d8e103ea84dc14469ed4da6e7e3c9b411d525930",
        "a335a1750fbddf2290e806f30ce25993c86c6fba",
        "fc758e0917bd09ebc663a9e4c98ffd59c744b717",
        "976e2a254bce51bed7458ce1b19d361be5be35d3",
        "eda288f1cf28904757933e589eddf70b394b3e1c",
        "b91d4bd5bd5048472b83c27d15ff5de813f6dd21",
        "b4a587b62b82d7d9be2a5722b186f88a88a0a709",
        "887c3fdae0863a22aeff4f4e41b19fc2b456e048",
        "7ae489486ab705da3a8ddc2c6649c19d976b81bb",
        "798722ed5828721f3a38bc7a512e04758ad6189e",
        "a86b89a9be75d3c620624b26d973d9fb963d2d40",
        "a374e33c8388147f47f32129a546e54163b4c873",
        "3dbe89ab07367ea3c55847ff4ea8734701437a5d",
        "80fbbf89fed554fe03c393066c3ccd897e66b9bf",
        "2e86b5f3502cae346edf047b015b4e2142486c10",
        "6e8571eaacb2bfce33a9d62ea94c3b50c970e591",
        "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977",
        "a19644906bf08a267956e5a8df2dbac809db615c",
        "611f364930a4b8b319cbba1a44d47bf9cc68a246",
        "0abe849e07db2c64a6d00143376e28ca54f1e756",
        "18213be9fe89f5fa504f82cda65dc20b7deefa74",
        "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d",
        "f493f640ff10c43a87e3fde5edd769f46df2f35c",
        "896b0be0900cd9a17aa0764c73b23d8c14a330e0",
        "b242d60be936dd26116f250e40fdfb49a1bcb58b",
        "782e258924b989674cfe9332626598c2c1c4a127",
        "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b",
        "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6",
        "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874",
        "983a109f248b29c2a413f43c7f82ce6d494dc65c",
        "f428557eb582dfdbc6925dd60b281e16791852d4",
        "f4da57dd3f157386d559979369b7f1ec22c5ba13",
        "db9991b7f5898cd3869e6697e744ae22635cd38c",
        "b7fa539eaaad1e67d0dfd500c713b48029038e6a",
        "3667aec4de29253410bc98892ee6e2a26e7dd7e7",
        "eb39640d04a0918135fbc1d82389f1fba92dd109",
        "f6f0e25e69a4c00faef20b25cbc2997270bf0a37",
        "89e95cff67fb524738997c174733d2666ea25b79",
        "0eb4271719492802d0a05c5959af91a69dd622fb",
        "98144c761168f883ca7e32da6e266153fd18fa22",
        "ec1fe3f57f184ee91e675a67507b5f4646e52309",
        "62732d4dc2747c7e706d85d4aedfa82963fabb49",
        "39bb799a00da6c113ebffb1054a754d23b058c5d",
        "e26605e4a6c4a81b7fbfea31b56ca80252861ad8",
        "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70",
        "82ec308d5a8e45e74486e22dfa674fcbba7b15e9",
        "4dee19e50d833bfd96ce5d23646a37465c659c4e",
        "d789dc2bdbbac5519006679c2927121971c64155",
        "5e2514f514845c401c01a59118ed5ff14c3d8d89",
        "967a4bef1173586b5349f590443d64dd1c1464d3",
        "2005d037b228ef846acfcfee73f7d4f341829b48",
        "f8c9f4a6f6dc608a5df609099ae41438cf03322a",
        "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a",
        "63c62139734f4a57aaf8603ff912e3fc17e3ec13",
        "fef79df9be0408a4ab27ca94cd7c70deb785cfd8",
        "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7",
        "108f198d498187e01db13d67bf91decf2c48dd23",
        "bae048b057b3655f308d70a3a2714025bee2b5f5",
        "5672a02bac9dea8ea9fe4846911528f4b3a2b061",
        "0c4b6526071993436dc4ce8a02ecd40369d16b7a",
        "32a001ea3bd0359a9048f374b4a99787d29f9026",
        "f59fc1765be6c0044d8ab6d819de33277d1dd780",
        "e4e5c850e31995ac2998284429e5b4d3ce8bd53a",
        "e73756bf350397a471c4c2c1646daddc21aa0edb",
        "b3f4f43713dab0b9855c15be8c1a9e39f71d5881",
        "55015bb61c0e4da67908e27eaa22d0f9727e49b1",
        "a4931074a18c17680e1f7e5f7ffc569292c3e70c",
        "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f",
        "9a24550d2de2a7721d012966a395d3d244a88d6b",
        "f45d1b6ca5cabe9b817a59caeab27f319796bee2",
        "da9eff3b22736311c3ce335633a875bfdb211e65",
        "1da8e621ef4539a14761c2170cda665835745d38",
        "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b",
        "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3",
        "bcc6e37845e38b79d19f76624d9a71be148ff7c9",
        "358afe43829f10bb0a64179c2eb3875e44a39f61",
        "d27f9d79fb4526557efda01c6de45736e71461f2",
        "4574ec3d8d3a86efc5210b19c3714c761f57d780",
        "52a20d0ab91c4eaf509007603a416f1876ab014e",
        "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4",
        "595341b060a99fa758a1d9ccd1f08f0e79ccc003",
        "8610cc84df29e818dbf7169ff52bf5093696adf1",
        "4352d49a986003e9fe1dab52714233109faf099a",
        "3909b7a1d8a2e90fd84dc0aa376965aa60342407",
        "48e519de0dbdbcdeb43144a855bc56de75e0bb3e",
        "ebc1388c7ac2776911ea7f8224180d89d18bf9fb",
        "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c",
        "bb74ce90df3360b483ac3db167bcdabd4175ba3e",
        "b8cbeabbe2e037a3d2c899002acb4b447609b163",
        "e44b8bfe5361720837db4ebccad28e9d7ac8a2da",
        "aa53a52fc6d4303d5159678e05e26d092df3f56d",
        "cec139129bd249c277312632f7dc9a6589dd71ab",
        "0bbb3d636457794a2c78b871bd5b1232e62509af"
      ],
      "prior_http403_not_resolved_or_retried": true,
      "root_create_only_file_required": true,
      "global_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/d4345497be977509ee01f9f9fad20ac249d169c5.json"
    },
    "admission_begin": "<!-- FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->",
    "admission_end": "<!-- /FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->",
    "admission": {
      "schema": "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1",
      "repository": "taco-jpg/p196-algorithm",
      "run_id": "53220103949",
      "run_attempt": 1,
      "head": "cb4451a4a94a03f4e0471892559d4cd751ea2856",
      "manifest": {
        "bytes": 234753,
        "sha256": "5768c520aa2fbceb1b233fe142edc2f6acb6356d9ca9025cb24797bc4647e3ba",
        "git_blob": "7d514e5fed8df6ae8ca1f619c28e2ede4f4a44d4"
      },
      "zero_entry_adoption": {
        "bytes": 4205,
        "sha256": "1e1724904b1f3e456f33a463bbf28168c0da20a5f2c70aa27aff2865157e5fd2",
        "git_blob": "61ba9a16afd4398b8c81e01d04eb78064acfde63"
      },
      "entries": [
        {
          "source_git_blob": "d4345497be977509ee01f9f9fad20ac249d169c5",
          "tool": "mcp__codex_apps__github_create_file",
          "request": {
            "repository_full_name": "taco-jpg/p196-algorithm",
            "branch": "main",
            "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/d4345497be977509ee01f9f9fad20ac249d169c5.json",
            "content_identity": {
              "bytes": 12280,
              "sha256": "50849f751d9614192358a5b0f130d422828210c383e4da60ea567bf2935230cb",
              "git_blob": "564f6a19ebfa2341c6248cfc10f63dda99654375"
            },
            "sha_argument_supplied": false
          },
          "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
          "response": {
            "commit_sha": "c70f294a01ccd6b0a75be20d50d107e86c70a3d4"
          }
        },
        {
          "source_git_blob": "4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb",
          "tool": "mcp__codex_apps__github_create_file",
          "request": {
            "repository_full_name": "taco-jpg/p196-algorithm",
            "branch": "main",
            "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb.json",
            "content_identity": {
              "bytes": 19482,
              "sha256": "46c57ffe73ab472ae647de882d0ebf5bf5314a50e14ef6ad2b1b8d4df28da322",
              "git_blob": "98911e694fac786f84dfdbb6757de59c10ba0f96"
            },
            "sha_argument_supplied": false
          },
          "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
          "response": {
            "commit_sha": "e9423acc6366701b36e3a00a01bd4154d341dd06"
          }
        },
        {
          "source_git_blob": "936e2df6389e74e4d020f2faee2bf9aea77d8f0f",
          "tool": "mcp__codex_apps__github_create_file",
          "request": {
            "repository_full_name": "taco-jpg/p196-algorithm",
            "branch": "main",
            "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/936e2df6389e74e4d020f2faee2bf9aea77d8f0f.json",
            "content_identity": {
              "bytes": 18419,
              "sha256": "b6c43b5e79206ae9c600685755edbf39c3ca81accffadf3602bca190991aa964",
              "git_blob": "477ddcbdb401130e27330ceac56eb96f58a33c6a"
            },
            "sha_argument_supplied": false
          },
          "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
          "response": {
            "commit_sha": "cf3e26a57d4c08a79688f98c57c873e99133e30b"
          }
        },
        {
          "source_git_blob": "9db953ecf6fdbe4ab107beeda095cc908102065d",
          "tool": "mcp__codex_apps__github_create_file",
          "request": {
            "repository_full_name": "taco-jpg/p196-algorithm",
            "branch": "main",
            "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/9db953ecf6fdbe4ab107beeda095cc908102065d.json",
            "content_identity": {
              "bytes": 16958,
              "sha256": "22fbe441fabf2f2520cb4a90fb922139a7f799e40e552c6228fb76e305fa5362",
              "git_blob": "ae55b001c2a6e3805184398dd5dfc62c2803e507"
            },
            "sha_argument_supplied": false
          },
          "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
          "response": {
            "commit_sha": "ae285bbee256336d2124272d0b42b389349b5145"
          }
        }
      ]
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.original_predecessor_mem",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_predecessor_list",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_predecessor_list",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_original_predecessor",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_original_predecessor",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_grandparent_no_valid_parent",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_third_image",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_has_valid_two_step_history",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.actual_has_valid_third_history",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_has_bad_word",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_closed",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_original_closed",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.canonical_after_eight",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_original_closed",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_literal_all_times",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_history_domain",
      "P196.OriginalCountObserver.ThirdModElevenAliasExclusion.literal196_alias_ne_all_times"
    ],
    "runtime": {
      "standard_object_count": 1471,
      "standard_catalog": {
        "bytes": 260922,
        "git_blob": "c61513526f4dbc8d56dbc2e006df20a49d046dfc",
        "sha256": "1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2"
      },
      "lean_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
      "checker_identity": {
        "bytes": 154840392,
        "sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
        "git_blob": "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"
      },
      "status": "EXACT"
    },
    "probe_artifact": 18433930800,
    "initial_context_artifact": 18432094861,
    "terminal_status_vector": [
      "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
      "COMPILE_OR_INLINE_AUDIT_REJECTED",
      "UNENTERED_BLOCKED",
      "UNENTERED_BLOCKED"
    ],
    "terminal_invocations": [
      1,
      1,
      0,
      0
    ],
    "original_provider_count": 12,
    "accepted_context_after_d434": 13
  },
  "physical": {
    "payload_commit": "750b11dd626584b94986b1115ee8f9363e7b3b35",
    "payload_path": "research/checkpoints/original196-causal-third-mod11-d434-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenAliasExclusion.olean",
    "carrier_kind": "RAW_GIT",
    "transport_run": 53222079680,
    "transport_job": 164814897843,
    "transport_head": "b86925818b17fe09a8c5c2d0f202ac0729c3cae0"
  },
  "current_scope": {
    "copied_providers": 13,
    "appended_provider_count": 1,
    "selected_sources": [
      "4bc0ed5e9cd28ce8f1eda68126aa948730d789e1"
    ],
    "selected_edges": [],
    "accepted_provider_compiles": 0,
    "accepted_provider_replays": 0,
    "no_original_endpoint_read": true,
    "raw_object_only": true
  },
  "qualification": "The original target receipt, creation custody, eight-field historical cohort admission, terminal summary, Root adoption, transport and physical materialization are separately pinned. Historical source_invocations=0 is the pre-Popen entry record; actual terminal invocations=1 is preserved. No downstream held source is selected or re-authorized."
}''')
D434_COPY_VALIDATED = False

CONTINUED_SOURCES = TARGET_SOURCES
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_CONTROLLER_BYTES = None
ZERO_ENTRY_POLICY = json.loads(r'''{"schema":"P196_LITERAL_INITIALIZATION_TWO_DISTINCT_ZERO_ENTRY_POLICY_V1","status":"PREPARED_EXACT_ORIGINAL_ZERO_ENTRY_POLICY_NO_CURRENT_ENTRY_AUTHORITY","original_run_id":"53236064240","original_job_id":164860252088,"original_head":"6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906","original_workflow_id":477357506,"original_workflow_path":".github/workflows/original196-literal-initialization-two-source-current4-artifact-only.yml","original_job_name":"Original196 literal initialization two source current4 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED","original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_LITERAL_INITIALIZATION4_ZERO_ENTRY_CONTINUATION01_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"original_probe_artifact":18440577488,"original_context_artifact":18441025581,"original_artifact_count":4,"original_admission_accepted":false,"original_admission_failure":"Root source-file admission set differs","pins":{"original_controller":{"bytes":246827,"sha256":"4abfdaa53f897a5e6c41590ffd3f96e9d41011078261436e0c7f55e8de39e238","git_blob":"7b365d2ac30071de9f2a1f98662816c2d1d206cf"},"original_manifest":{"bytes":48223,"sha256":"6dc27b894e3e866b5370220eaaf9710bc9ff4967d99c17bd069cb690fc673a1d","git_blob":"4f7b3425eafc7f4847ec145025970293e4f02b1d"},"original_source_catalog":{"bytes":27819,"sha256":"078f1316984804d460845971ef9884922f808377b5dc11687e8931481af15172","git_blob":"220e34aea4602db8032c5e8d3a47944818ccc818"},"original_provider_catalog":{"bytes":153014,"sha256":"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b","git_blob":"b72969ec5fe9e937c337d83b5950ef6776ccb18d"},"terminal_summary":{"bytes":17495,"sha256":"bab04fc63c2248df3dd26aa9ded61abb6af8dfc6f8e49df87205476a689f37ec","git_blob":"d26910ee135e82db29a86215007b5f5de5c22483"},"terminal_metadata":{"bytes":21712,"sha256":"1c3bea161a4cd455c490f699f043fb8925bdfa44a1548e7032a8f42c1709a840","git_blob":"343cb276f40d7aca653968552ea7937279e5a04c"},"adoption":{"bytes":4215,"sha256":"fdfcb3f83af714ea7bd21f80fa57014d60fe0a098d4eb2415144fa6c61beb71a","git_blob":"6b77b7971c243d3fc706f8b66d3611fe28900312"},"original_creation_custody_1":{"bytes":88017,"sha256":"ebd8c2a5da99959887f70a4bc74f05f4befe1faa59d43d27985d3131d7e5e6f4","git_blob":"89ca4d0a904781af5c8636634421f87c260cbf0c"},"original_binding_1":{"bytes":10605,"sha256":"a10e192259dc141b33a57e7af0da83b7316aeeb375642d617c7939c00cd9a3df","git_blob":"ac98bcd8fe12130091626729d64167b1c4557af9"},"original_creation_custody_2":{"bytes":89967,"sha256":"f606be726af16fde4b858bb412cc40e434c4d5d2477d450bb25925939c934cce","git_blob":"d56ce36471867ceb5f841f478b00b1a8a52b13cb"},"original_binding_2":{"bytes":10907,"sha256":"e025573ed9226a0d186a0d3259d64331e011f3b3be48136a9467a8cdbddbfe58","git_blob":"29db9ef723943f5a24069404962385706d50b3f7"},"original_raw_admission":{"bytes":2167,"sha256":"a203d5d6166b58516c8466af254fcfaff77223fb9b981696126d7497b986eb6c","git_blob":"ea74992b3e30f54fe8004d3bfd5ae0729a0cc027"},"attempted_raw_admission_parsed":{"bytes":2029,"sha256":"a21ea6de3770880b49fcf74c4a4193ffb08c7f5740b54939a1eeb7a793b47322","git_blob":"ea022f1de9093f3f13cc9b35a6996199d50eb549"},"original_endpoint":{"bytes":140869,"sha256":"f5d662a2919539de508cc1d723d912db7e540bd52600d7817d2d6f1ecb67a1c3","git_blob":"d10a97df0caa2b18e1a3fe5300656ff4911af435"}},"original_entry_invariant_functions":{"main":{"start_utf8":243114,"end_utf8":246827,"identity":{"bytes":3713,"sha256":"0ead9e4551e266f4d4b902fc091ebe496f0a44d2c6cdca8ed1e89a2e4ff9f930","git_blob":"803fb3541ed1c6fb2fca6946b7c816ab62dd4e96"}},"run_cohort":{"start_utf8":215111,"end_utf8":215908,"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"}},"check_target":{"start_utf8":205984,"end_utf8":213354,"identity":{"bytes":7370,"sha256":"3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461","git_blob":"94ee712fe1f0215bfe0ec85a88837e5d5a4575e4"}},"reserve_original":{"start_utf8":242136,"end_utf8":243114,"identity":{"bytes":978,"sha256":"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480","git_blob":"02138a52d3b0fe3939e14974d9f50235f305dc5d"}},"record_unentered":{"start_utf8":213354,"end_utf8":214677,"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"}},"finish_unentered":{"start_utf8":214677,"end_utf8":215111,"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"}},"await_root_bindings":{"start_utf8":240279,"end_utf8":242136,"identity":{"bytes":1857,"sha256":"eb887e1b7d09adefba23e194f6ffbabcdfb0476d85da6be1ad0ba2fb9bda552c","git_blob":"d6e687e8c6de8a53003f7ff4611adac7a8430317"}}},"source_contracts":[{"source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"module":"P196.VerticalStack.LiteralCore","original_target_index":1,"current_target_index":1,"original_status":"UNENTERED_INFRASTRUCTURE_STOP","original_blocked_by":[],"ordered_audits":["Fusion196.VerticalStack.vertical_cons_iff","Fusion196.VerticalStack.row_actual_unique","Fusion196.VerticalStack.vertical_actual","Fusion196.VerticalStack.vertical_complete"],"original_binding_pin":"original_binding_1","original_creation_custody_pin":"original_creation_custody_1","original_binding_identity":{"bytes":10605,"sha256":"a10e192259dc141b33a57e7af0da83b7316aeeb375642d617c7939c00cd9a3df","git_blob":"ac98bcd8fe12130091626729d64167b1c4557af9"},"original_binding_commit":"1ea41bde9670d92a64387eb250e5666ab4c403e3","original_binding_parent":"3132799088956071538d9ac22e74f16c7e3eafe0","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/6c50ae21375785baf7a50bb111901d632795f878.json","original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53236064240\",\n  \"run_attempt\": 1,\n  \"head\": \"6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906\",\n  \"workflow_id\": 477357506,\n  \"workflow_path\": \".github/workflows/original196-literal-initialization-two-source-current4-artifact-only.yml\",\n  \"job_id\": 164860252088,\n  \"job_name\": \"Original196 literal initialization two source current4 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 48223,\n    \"sha256\": \"6dc27b894e3e866b5370220eaaf9710bc9ff4967d99c17bd069cb690fc673a1d\",\n    \"git_blob\": \"4f7b3425eafc7f4847ec145025970293e4f02b1d\"\n  },\n  \"controller\": {\n    \"bytes\": 246827,\n    \"sha256\": \"4abfdaa53f897a5e6c41590ffd3f96e9d41011078261436e0c7f55e8de39e238\",\n    \"git_blob\": \"7b365d2ac30071de9f2a1f98662816c2d1d206cf\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 27819,\n    \"sha256\": \"078f1316984804d460845971ef9884922f808377b5dc11687e8931481af15172\",\n    \"git_blob\": \"220e34aea4602db8032c5e8d3a47944818ccc818\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 153014,\n    \"sha256\": \"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b\",\n    \"git_blob\": \"b72969ec5fe9e937c337d83b5950ef6776ccb18d\"\n  },\n  \"module\": \"P196.VerticalStack.LiteralCore\",\n  \"source\": {\n    \"bytes\": 9245,\n    \"sha256\": \"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63\",\n    \"git_blob\": \"6c50ae21375785baf7a50bb111901d632795f878\"\n  },\n  \"ordered_audits\": [\n    \"Fusion196.VerticalStack.vertical_cons_iff\",\n    \"Fusion196.VerticalStack.row_actual_unique\",\n    \"Fusion196.VerticalStack.vertical_actual\",\n    \"Fusion196.VerticalStack.vertical_complete\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact literal vertical-stack transition contracts over the accepted Output module; no all-time safety claim.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18440577488,\n  \"initial_context_artifact\": 18441025581,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.Agent107FoldedTransducer.Agent107TransducerOutput\",\n      \"source\": {\n        \"git_blob\": \"377db9fe9000bb12d373e543c10f0dbcbd52c2d7\",\n        \"bytes\": 7671,\n        \"sha256\": \"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26\"\n      },\n      \"object\": {\n        \"bytes\": 749376,\n        \"git_blob\": \"d0f0c92c2e96705e6774a7e4051640fc63fe3a1b\",\n        \"sha256\": \"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b\"\n      }\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\n    \"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\n    \"52a20d0ab91c4eaf509007603a416f1876ab014e\",\n    \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\n    \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\n    \"8610cc84df29e818dbf7169ff52bf5093696adf1\",\n    \"4352d49a986003e9fe1dab52714233109faf099a\",\n    \"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\n    \"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\n    \"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\n    \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\n    \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\n    \"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\n    \"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\n    \"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\n    \"cec139129bd249c277312632f7dc9a6589dd71ab\",\n    \"0bbb3d636457794a2c78b871bd5b1232e62509af\",\n    \"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\n    \"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\n    \"9db953ecf6fdbe4ab107beeda095cc908102065d\",\n    \"d4345497be977509ee01f9f9fad20ac249d169c5\",\n    \"4bc0ed5e9cd28ce8f1eda68126aa948730d789e1\",\n    \"7a6c51b38ea907c087e0b225400186ec61bffb79\",\n    \"9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/6c50ae21375785baf7a50bb111901d632795f878.json\"\n}\n","original_summary_record":{"container":{"bytes":17495,"sha256":"bab04fc63c2248df3dd26aa9ded61abb6af8dfc6f8e49df87205476a689f37ec","git_blob":"d26910ee135e82db29a86215007b5f5de5c22483"},"json_pointer":"/targets/0","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_summary_row":{"module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"status":"UNENTERED_INFRASTRUCTURE_STOP","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact literal vertical-stack transition contracts over the accepted Output module; no all-time safety claim.","expected_public_theorem_audits":4,"expected_imported_axiom_reports":4,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target001.json","blocked_by":[],"original_entry":null},"original_adoption_record":{"module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"status":"UNENTERED_INFRASTRUCTURE_STOP","invocations":0,"original_entry":null,"original_create_commit":"1ea41bde9670d92a64387eb250e5666ab4c403e3","original_global_binding_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/6c50ae21375785baf7a50bb111901d632795f878.json","original_binding_identity":{"bytes":10605,"sha256":"a10e192259dc141b33a57e7af0da83b7316aeeb375642d617c7939c00cd9a3df","git_blob":"ac98bcd8fe12130091626729d64167b1c4557af9"},"full_creation_custody":{"bytes":88017,"sha256":"ebd8c2a5da99959887f70a4bc74f05f4befe1faa59d43d27985d3131d7e5e6f4","git_blob":"89ca4d0a904781af5c8636634421f87c260cbf0c"}},"current_dependency_plan":[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.Agent107FoldedTransducer.Agent107TransducerOutput","source":{"git_blob":"377db9fe9000bb12d373e543c10f0dbcbd52c2d7","bytes":7671,"sha256":"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26"},"object":{"bytes":749376,"git_blob":"d0f0c92c2e96705e6774a7e4051640fc63fe3a1b","sha256":"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b"}}]},{"source":{"bytes":6284,"sha256":"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538","git_blob":"72f84996bd55006839ad1d316733b646d7b154b0"},"module":"P196.VerticalStack.LiteralInitialTerminalGeometry","original_target_index":2,"current_target_index":2,"original_status":"UNENTERED_BLOCKED","original_blocked_by":["P196.VerticalStack.LiteralCore"],"ordered_audits":["Fusion196.VerticalStack.literal_initial_terminal_cases","Fusion196.VerticalStack.literal_initial_terminal_length","Fusion196.VerticalStack.literal_initial_terminal_not_bad"],"original_binding_pin":"original_binding_2","original_creation_custody_pin":"original_creation_custody_2","original_binding_identity":{"bytes":10907,"sha256":"e025573ed9226a0d186a0d3259d64331e011f3b3be48136a9467a8cdbddbfe58","git_blob":"29db9ef723943f5a24069404962385706d50b3f7"},"original_binding_commit":"d1dc4cb421217ccf9df317b42d73edfd45079e8f","original_binding_parent":"7ae540be69dfd433df41906994d6a1578de96929","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/72f84996bd55006839ad1d316733b646d7b154b0.json","original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53236064240\",\n  \"run_attempt\": 1,\n  \"head\": \"6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906\",\n  \"workflow_id\": 477357506,\n  \"workflow_path\": \".github/workflows/original196-literal-initialization-two-source-current4-artifact-only.yml\",\n  \"job_id\": 164860252088,\n  \"job_name\": \"Original196 literal initialization two source current4 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 48223,\n    \"sha256\": \"6dc27b894e3e866b5370220eaaf9710bc9ff4967d99c17bd069cb690fc673a1d\",\n    \"git_blob\": \"4f7b3425eafc7f4847ec145025970293e4f02b1d\"\n  },\n  \"controller\": {\n    \"bytes\": 246827,\n    \"sha256\": \"4abfdaa53f897a5e6c41590ffd3f96e9d41011078261436e0c7f55e8de39e238\",\n    \"git_blob\": \"7b365d2ac30071de9f2a1f98662816c2d1d206cf\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 27819,\n    \"sha256\": \"078f1316984804d460845971ef9884922f808377b5dc11687e8931481af15172\",\n    \"git_blob\": \"220e34aea4602db8032c5e8d3a47944818ccc818\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 153014,\n    \"sha256\": \"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b\",\n    \"git_blob\": \"b72969ec5fe9e937c337d83b5950ef6776ccb18d\"\n  },\n  \"module\": \"P196.VerticalStack.LiteralInitialTerminalGeometry\",\n  \"source\": {\n    \"bytes\": 6284,\n    \"sha256\": \"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538\",\n    \"git_blob\": \"72f84996bd55006839ad1d316733b646d7b154b0\"\n  },\n  \"ordered_audits\": [\n    \"Fusion196.VerticalStack.literal_initial_terminal_cases\",\n    \"Fusion196.VerticalStack.literal_initial_terminal_length\",\n    \"Fusion196.VerticalStack.literal_initial_terminal_not_bad\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"SAME initialized trace terminal geometry and original BadWord exclusion at this literal initialization boundary; high-budget closure remains open.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18440577488,\n  \"initial_context_artifact\": 18441025581,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.VerticalStack.LiteralCore\",\n      \"source\": {\n        \"bytes\": 9245,\n        \"sha256\": \"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63\",\n        \"git_blob\": \"6c50ae21375785baf7a50bb111901d632795f878\"\n      },\n      \"target_index\": 1,\n      \"ordered_audits\": [\n        \"Fusion196.VerticalStack.vertical_cons_iff\",\n        \"Fusion196.VerticalStack.row_actual_unique\",\n        \"Fusion196.VerticalStack.vertical_actual\",\n        \"Fusion196.VerticalStack.vertical_complete\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\n    \"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\n    \"52a20d0ab91c4eaf509007603a416f1876ab014e\",\n    \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\n    \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\n    \"8610cc84df29e818dbf7169ff52bf5093696adf1\",\n    \"4352d49a986003e9fe1dab52714233109faf099a\",\n    \"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\n    \"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\n    \"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\n    \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\n    \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\n    \"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\n    \"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\n    \"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\n    \"cec139129bd249c277312632f7dc9a6589dd71ab\",\n    \"0bbb3d636457794a2c78b871bd5b1232e62509af\",\n    \"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\n    \"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\n    \"9db953ecf6fdbe4ab107beeda095cc908102065d\",\n    \"d4345497be977509ee01f9f9fad20ac249d169c5\",\n    \"4bc0ed5e9cd28ce8f1eda68126aa948730d789e1\",\n    \"7a6c51b38ea907c087e0b225400186ec61bffb79\",\n    \"9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/72f84996bd55006839ad1d316733b646d7b154b0.json\"\n}\n","original_summary_record":{"container":{"bytes":17495,"sha256":"bab04fc63c2248df3dd26aa9ded61abb6af8dfc6f8e49df87205476a689f37ec","git_blob":"d26910ee135e82db29a86215007b5f5de5c22483"},"json_pointer":"/targets/1","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_summary_row":{"module":"P196.VerticalStack.LiteralInitialTerminalGeometry","source":{"bytes":6284,"sha256":"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538","git_blob":"72f84996bd55006839ad1d316733b646d7b154b0"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"SAME initialized trace terminal geometry and original BadWord exclusion at this literal initialization boundary; high-budget closure remains open.","expected_public_theorem_audits":3,"expected_imported_axiom_reports":3,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target002.json","blocked_by":["P196.VerticalStack.LiteralCore"],"original_entry":null},"original_adoption_record":{"module":"P196.VerticalStack.LiteralInitialTerminalGeometry","source":{"bytes":6284,"sha256":"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538","git_blob":"72f84996bd55006839ad1d316733b646d7b154b0"},"status":"UNENTERED_BLOCKED","invocations":0,"original_entry":null,"original_create_commit":"d1dc4cb421217ccf9df317b42d73edfd45079e8f","original_global_binding_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/72f84996bd55006839ad1d316733b646d7b154b0.json","original_binding_identity":{"bytes":10907,"sha256":"e025573ed9226a0d186a0d3259d64331e011f3b3be48136a9467a8cdbddbfe58","git_blob":"29db9ef723943f5a24069404962385706d50b3f7"},"full_creation_custody":{"bytes":89967,"sha256":"f606be726af16fde4b858bb412cc40e434c4d5d2477d450bb25925939c934cce","git_blob":"d56ce36471867ceb5f841f478b00b1a8a52b13cb"}},"current_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"target_index":1,"ordered_audits":["Fusion196.VerticalStack.vertical_cons_iff","Fusion196.VerticalStack.row_actual_unique","Fusion196.VerticalStack.vertical_actual","Fusion196.VerticalStack.vertical_complete"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]}],"current_source_catalog":{"bytes":30836,"sha256":"4c5fd22731765ead579195fdbd6d1f3ace17c9857f03f119403251a38bb90924","git_blob":"07e8dff5178a21a312b441e12a90139f0944cf7c"},"current_copy_base":{"bytes":153014,"sha256":"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b","git_blob":"b72969ec5fe9e937c337d83b5950ef6776ccb18d"},"current_context_count":4,"current_required_count":4,"current_unused_count":0,"current_donor_count":0,"current_same_run_edges":[{"consumer_index":2,"provider_index":1,"module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"required_status":"REQUIRE_FULL_PASS"}],"continued_target_indices":[1,2],"fresh_target_indices":[],"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Distinct control review, Root freeze and unique ACTIVATE are required. Root then creates only the two exact new continuation paths after actual probe/context; original global bindings remain held and unchanged. Target2 requires the same current-run target1 FULL PASS before local intent and each native stage.","original_terminal_statuses":["UNENTERED_INFRASTRUCTURE_STOP","UNENTERED_BLOCKED"],"original_admission_failure_stage":"WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"}''')
EXPECTED_ZERO_ENTRY_POLICY = json.loads(r'''{"schema":"P196_LITERAL_INITIALIZATION_TWO_DISTINCT_ZERO_ENTRY_POLICY_V1","status":"PREPARED_EXACT_ORIGINAL_ZERO_ENTRY_POLICY_NO_CURRENT_ENTRY_AUTHORITY","original_run_id":"53236064240","original_job_id":164860252088,"original_head":"6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906","original_workflow_id":477357506,"original_workflow_path":".github/workflows/original196-literal-initialization-two-source-current4-artifact-only.yml","original_job_name":"Original196 literal initialization two source current4 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED","original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_LITERAL_INITIALIZATION4_ZERO_ENTRY_CONTINUATION01_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"original_probe_artifact":18440577488,"original_context_artifact":18441025581,"original_artifact_count":4,"original_admission_accepted":false,"original_admission_failure":"Root source-file admission set differs","pins":{"original_controller":{"bytes":246827,"sha256":"4abfdaa53f897a5e6c41590ffd3f96e9d41011078261436e0c7f55e8de39e238","git_blob":"7b365d2ac30071de9f2a1f98662816c2d1d206cf"},"original_manifest":{"bytes":48223,"sha256":"6dc27b894e3e866b5370220eaaf9710bc9ff4967d99c17bd069cb690fc673a1d","git_blob":"4f7b3425eafc7f4847ec145025970293e4f02b1d"},"original_source_catalog":{"bytes":27819,"sha256":"078f1316984804d460845971ef9884922f808377b5dc11687e8931481af15172","git_blob":"220e34aea4602db8032c5e8d3a47944818ccc818"},"original_provider_catalog":{"bytes":153014,"sha256":"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b","git_blob":"b72969ec5fe9e937c337d83b5950ef6776ccb18d"},"terminal_summary":{"bytes":17495,"sha256":"bab04fc63c2248df3dd26aa9ded61abb6af8dfc6f8e49df87205476a689f37ec","git_blob":"d26910ee135e82db29a86215007b5f5de5c22483"},"terminal_metadata":{"bytes":21712,"sha256":"1c3bea161a4cd455c490f699f043fb8925bdfa44a1548e7032a8f42c1709a840","git_blob":"343cb276f40d7aca653968552ea7937279e5a04c"},"adoption":{"bytes":4215,"sha256":"fdfcb3f83af714ea7bd21f80fa57014d60fe0a098d4eb2415144fa6c61beb71a","git_blob":"6b77b7971c243d3fc706f8b66d3611fe28900312"},"original_creation_custody_1":{"bytes":88017,"sha256":"ebd8c2a5da99959887f70a4bc74f05f4befe1faa59d43d27985d3131d7e5e6f4","git_blob":"89ca4d0a904781af5c8636634421f87c260cbf0c"},"original_binding_1":{"bytes":10605,"sha256":"a10e192259dc141b33a57e7af0da83b7316aeeb375642d617c7939c00cd9a3df","git_blob":"ac98bcd8fe12130091626729d64167b1c4557af9"},"original_creation_custody_2":{"bytes":89967,"sha256":"f606be726af16fde4b858bb412cc40e434c4d5d2477d450bb25925939c934cce","git_blob":"d56ce36471867ceb5f841f478b00b1a8a52b13cb"},"original_binding_2":{"bytes":10907,"sha256":"e025573ed9226a0d186a0d3259d64331e011f3b3be48136a9467a8cdbddbfe58","git_blob":"29db9ef723943f5a24069404962385706d50b3f7"},"original_raw_admission":{"bytes":2167,"sha256":"a203d5d6166b58516c8466af254fcfaff77223fb9b981696126d7497b986eb6c","git_blob":"ea74992b3e30f54fe8004d3bfd5ae0729a0cc027"},"attempted_raw_admission_parsed":{"bytes":2029,"sha256":"a21ea6de3770880b49fcf74c4a4193ffb08c7f5740b54939a1eeb7a793b47322","git_blob":"ea022f1de9093f3f13cc9b35a6996199d50eb549"},"original_endpoint":{"bytes":140869,"sha256":"f5d662a2919539de508cc1d723d912db7e540bd52600d7817d2d6f1ecb67a1c3","git_blob":"d10a97df0caa2b18e1a3fe5300656ff4911af435"}},"original_entry_invariant_functions":{"main":{"start_utf8":243114,"end_utf8":246827,"identity":{"bytes":3713,"sha256":"0ead9e4551e266f4d4b902fc091ebe496f0a44d2c6cdca8ed1e89a2e4ff9f930","git_blob":"803fb3541ed1c6fb2fca6946b7c816ab62dd4e96"}},"run_cohort":{"start_utf8":215111,"end_utf8":215908,"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"}},"check_target":{"start_utf8":205984,"end_utf8":213354,"identity":{"bytes":7370,"sha256":"3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461","git_blob":"94ee712fe1f0215bfe0ec85a88837e5d5a4575e4"}},"reserve_original":{"start_utf8":242136,"end_utf8":243114,"identity":{"bytes":978,"sha256":"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480","git_blob":"02138a52d3b0fe3939e14974d9f50235f305dc5d"}},"record_unentered":{"start_utf8":213354,"end_utf8":214677,"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"}},"finish_unentered":{"start_utf8":214677,"end_utf8":215111,"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"}},"await_root_bindings":{"start_utf8":240279,"end_utf8":242136,"identity":{"bytes":1857,"sha256":"eb887e1b7d09adefba23e194f6ffbabcdfb0476d85da6be1ad0ba2fb9bda552c","git_blob":"d6e687e8c6de8a53003f7ff4611adac7a8430317"}}},"source_contracts":[{"source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"module":"P196.VerticalStack.LiteralCore","original_target_index":1,"current_target_index":1,"original_status":"UNENTERED_INFRASTRUCTURE_STOP","original_blocked_by":[],"ordered_audits":["Fusion196.VerticalStack.vertical_cons_iff","Fusion196.VerticalStack.row_actual_unique","Fusion196.VerticalStack.vertical_actual","Fusion196.VerticalStack.vertical_complete"],"original_binding_pin":"original_binding_1","original_creation_custody_pin":"original_creation_custody_1","original_binding_identity":{"bytes":10605,"sha256":"a10e192259dc141b33a57e7af0da83b7316aeeb375642d617c7939c00cd9a3df","git_blob":"ac98bcd8fe12130091626729d64167b1c4557af9"},"original_binding_commit":"1ea41bde9670d92a64387eb250e5666ab4c403e3","original_binding_parent":"3132799088956071538d9ac22e74f16c7e3eafe0","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/6c50ae21375785baf7a50bb111901d632795f878.json","original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53236064240\",\n  \"run_attempt\": 1,\n  \"head\": \"6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906\",\n  \"workflow_id\": 477357506,\n  \"workflow_path\": \".github/workflows/original196-literal-initialization-two-source-current4-artifact-only.yml\",\n  \"job_id\": 164860252088,\n  \"job_name\": \"Original196 literal initialization two source current4 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 48223,\n    \"sha256\": \"6dc27b894e3e866b5370220eaaf9710bc9ff4967d99c17bd069cb690fc673a1d\",\n    \"git_blob\": \"4f7b3425eafc7f4847ec145025970293e4f02b1d\"\n  },\n  \"controller\": {\n    \"bytes\": 246827,\n    \"sha256\": \"4abfdaa53f897a5e6c41590ffd3f96e9d41011078261436e0c7f55e8de39e238\",\n    \"git_blob\": \"7b365d2ac30071de9f2a1f98662816c2d1d206cf\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 27819,\n    \"sha256\": \"078f1316984804d460845971ef9884922f808377b5dc11687e8931481af15172\",\n    \"git_blob\": \"220e34aea4602db8032c5e8d3a47944818ccc818\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 153014,\n    \"sha256\": \"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b\",\n    \"git_blob\": \"b72969ec5fe9e937c337d83b5950ef6776ccb18d\"\n  },\n  \"module\": \"P196.VerticalStack.LiteralCore\",\n  \"source\": {\n    \"bytes\": 9245,\n    \"sha256\": \"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63\",\n    \"git_blob\": \"6c50ae21375785baf7a50bb111901d632795f878\"\n  },\n  \"ordered_audits\": [\n    \"Fusion196.VerticalStack.vertical_cons_iff\",\n    \"Fusion196.VerticalStack.row_actual_unique\",\n    \"Fusion196.VerticalStack.vertical_actual\",\n    \"Fusion196.VerticalStack.vertical_complete\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact literal vertical-stack transition contracts over the accepted Output module; no all-time safety claim.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18440577488,\n  \"initial_context_artifact\": 18441025581,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.Agent107FoldedTransducer.Agent107TransducerOutput\",\n      \"source\": {\n        \"git_blob\": \"377db9fe9000bb12d373e543c10f0dbcbd52c2d7\",\n        \"bytes\": 7671,\n        \"sha256\": \"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26\"\n      },\n      \"object\": {\n        \"bytes\": 749376,\n        \"git_blob\": \"d0f0c92c2e96705e6774a7e4051640fc63fe3a1b\",\n        \"sha256\": \"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b\"\n      }\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\n    \"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\n    \"52a20d0ab91c4eaf509007603a416f1876ab014e\",\n    \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\n    \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\n    \"8610cc84df29e818dbf7169ff52bf5093696adf1\",\n    \"4352d49a986003e9fe1dab52714233109faf099a\",\n    \"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\n    \"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\n    \"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\n    \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\n    \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\n    \"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\n    \"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\n    \"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\n    \"cec139129bd249c277312632f7dc9a6589dd71ab\",\n    \"0bbb3d636457794a2c78b871bd5b1232e62509af\",\n    \"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\n    \"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\n    \"9db953ecf6fdbe4ab107beeda095cc908102065d\",\n    \"d4345497be977509ee01f9f9fad20ac249d169c5\",\n    \"4bc0ed5e9cd28ce8f1eda68126aa948730d789e1\",\n    \"7a6c51b38ea907c087e0b225400186ec61bffb79\",\n    \"9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/6c50ae21375785baf7a50bb111901d632795f878.json\"\n}\n","original_summary_record":{"container":{"bytes":17495,"sha256":"bab04fc63c2248df3dd26aa9ded61abb6af8dfc6f8e49df87205476a689f37ec","git_blob":"d26910ee135e82db29a86215007b5f5de5c22483"},"json_pointer":"/targets/0","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_summary_row":{"module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"status":"UNENTERED_INFRASTRUCTURE_STOP","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"Exact literal vertical-stack transition contracts over the accepted Output module; no all-time safety claim.","expected_public_theorem_audits":4,"expected_imported_axiom_reports":4,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target001.json","blocked_by":[],"original_entry":null},"original_adoption_record":{"module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"status":"UNENTERED_INFRASTRUCTURE_STOP","invocations":0,"original_entry":null,"original_create_commit":"1ea41bde9670d92a64387eb250e5666ab4c403e3","original_global_binding_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/6c50ae21375785baf7a50bb111901d632795f878.json","original_binding_identity":{"bytes":10605,"sha256":"a10e192259dc141b33a57e7af0da83b7316aeeb375642d617c7939c00cd9a3df","git_blob":"ac98bcd8fe12130091626729d64167b1c4557af9"},"full_creation_custody":{"bytes":88017,"sha256":"ebd8c2a5da99959887f70a4bc74f05f4befe1faa59d43d27985d3131d7e5e6f4","git_blob":"89ca4d0a904781af5c8636634421f87c260cbf0c"}},"current_dependency_plan":[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.Agent107FoldedTransducer.Agent107TransducerOutput","source":{"git_blob":"377db9fe9000bb12d373e543c10f0dbcbd52c2d7","bytes":7671,"sha256":"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26"},"object":{"bytes":749376,"git_blob":"d0f0c92c2e96705e6774a7e4051640fc63fe3a1b","sha256":"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b"}}]},{"source":{"bytes":6284,"sha256":"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538","git_blob":"72f84996bd55006839ad1d316733b646d7b154b0"},"module":"P196.VerticalStack.LiteralInitialTerminalGeometry","original_target_index":2,"current_target_index":2,"original_status":"UNENTERED_BLOCKED","original_blocked_by":["P196.VerticalStack.LiteralCore"],"ordered_audits":["Fusion196.VerticalStack.literal_initial_terminal_cases","Fusion196.VerticalStack.literal_initial_terminal_length","Fusion196.VerticalStack.literal_initial_terminal_not_bad"],"original_binding_pin":"original_binding_2","original_creation_custody_pin":"original_creation_custody_2","original_binding_identity":{"bytes":10907,"sha256":"e025573ed9226a0d186a0d3259d64331e011f3b3be48136a9467a8cdbddbfe58","git_blob":"29db9ef723943f5a24069404962385706d50b3f7"},"original_binding_commit":"d1dc4cb421217ccf9df317b42d73edfd45079e8f","original_binding_parent":"7ae540be69dfd433df41906994d6a1578de96929","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/72f84996bd55006839ad1d316733b646d7b154b0.json","original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53236064240\",\n  \"run_attempt\": 1,\n  \"head\": \"6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906\",\n  \"workflow_id\": 477357506,\n  \"workflow_path\": \".github/workflows/original196-literal-initialization-two-source-current4-artifact-only.yml\",\n  \"job_id\": 164860252088,\n  \"job_name\": \"Original196 literal initialization two source current4 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 48223,\n    \"sha256\": \"6dc27b894e3e866b5370220eaaf9710bc9ff4967d99c17bd069cb690fc673a1d\",\n    \"git_blob\": \"4f7b3425eafc7f4847ec145025970293e4f02b1d\"\n  },\n  \"controller\": {\n    \"bytes\": 246827,\n    \"sha256\": \"4abfdaa53f897a5e6c41590ffd3f96e9d41011078261436e0c7f55e8de39e238\",\n    \"git_blob\": \"7b365d2ac30071de9f2a1f98662816c2d1d206cf\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 27819,\n    \"sha256\": \"078f1316984804d460845971ef9884922f808377b5dc11687e8931481af15172\",\n    \"git_blob\": \"220e34aea4602db8032c5e8d3a47944818ccc818\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 153014,\n    \"sha256\": \"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b\",\n    \"git_blob\": \"b72969ec5fe9e937c337d83b5950ef6776ccb18d\"\n  },\n  \"module\": \"P196.VerticalStack.LiteralInitialTerminalGeometry\",\n  \"source\": {\n    \"bytes\": 6284,\n    \"sha256\": \"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538\",\n    \"git_blob\": \"72f84996bd55006839ad1d316733b646d7b154b0\"\n  },\n  \"ordered_audits\": [\n    \"Fusion196.VerticalStack.literal_initial_terminal_cases\",\n    \"Fusion196.VerticalStack.literal_initial_terminal_length\",\n    \"Fusion196.VerticalStack.literal_initial_terminal_not_bad\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"SAME initialized trace terminal geometry and original BadWord exclusion at this literal initialization boundary; high-budget closure remains open.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18440577488,\n  \"initial_context_artifact\": 18441025581,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.VerticalStack.LiteralCore\",\n      \"source\": {\n        \"bytes\": 9245,\n        \"sha256\": \"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63\",\n        \"git_blob\": \"6c50ae21375785baf7a50bb111901d632795f878\"\n      },\n      \"target_index\": 1,\n      \"ordered_audits\": [\n        \"Fusion196.VerticalStack.vertical_cons_iff\",\n        \"Fusion196.VerticalStack.row_actual_unique\",\n        \"Fusion196.VerticalStack.vertical_actual\",\n        \"Fusion196.VerticalStack.vertical_complete\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\n    \"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\n    \"52a20d0ab91c4eaf509007603a416f1876ab014e\",\n    \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\n    \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\n    \"8610cc84df29e818dbf7169ff52bf5093696adf1\",\n    \"4352d49a986003e9fe1dab52714233109faf099a\",\n    \"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\n    \"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\n    \"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\n    \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\n    \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\n    \"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\n    \"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\n    \"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\n    \"cec139129bd249c277312632f7dc9a6589dd71ab\",\n    \"0bbb3d636457794a2c78b871bd5b1232e62509af\",\n    \"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\n    \"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\n    \"9db953ecf6fdbe4ab107beeda095cc908102065d\",\n    \"d4345497be977509ee01f9f9fad20ac249d169c5\",\n    \"4bc0ed5e9cd28ce8f1eda68126aa948730d789e1\",\n    \"7a6c51b38ea907c087e0b225400186ec61bffb79\",\n    \"9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/72f84996bd55006839ad1d316733b646d7b154b0.json\"\n}\n","original_summary_record":{"container":{"bytes":17495,"sha256":"bab04fc63c2248df3dd26aa9ded61abb6af8dfc6f8e49df87205476a689f37ec","git_blob":"d26910ee135e82db29a86215007b5f5de5c22483"},"json_pointer":"/targets/1","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"original_summary_row":{"module":"P196.VerticalStack.LiteralInitialTerminalGeometry","source":{"bytes":6284,"sha256":"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538","git_blob":"72f84996bd55006839ad1d316733b646d7b154b0"},"status":"UNENTERED_BLOCKED","verification_status":null,"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","proof_claim":"SAME initialized trace terminal geometry and original BadWord exclusion at this literal initialization boundary; high-budget closure remains open.","expected_public_theorem_audits":3,"expected_imported_axiom_reports":3,"expected_existing_api_type_checks":[],"invocations":0,"record_path":"targets/target002.json","blocked_by":["P196.VerticalStack.LiteralCore"],"original_entry":null},"original_adoption_record":{"module":"P196.VerticalStack.LiteralInitialTerminalGeometry","source":{"bytes":6284,"sha256":"f5c5d82179882e415610dc63b38647e759ef1d24b532d7fe89cd5486c5216538","git_blob":"72f84996bd55006839ad1d316733b646d7b154b0"},"status":"UNENTERED_BLOCKED","invocations":0,"original_entry":null,"original_create_commit":"d1dc4cb421217ccf9df317b42d73edfd45079e8f","original_global_binding_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/72f84996bd55006839ad1d316733b646d7b154b0.json","original_binding_identity":{"bytes":10907,"sha256":"e025573ed9226a0d186a0d3259d64331e011f3b3be48136a9467a8cdbddbfe58","git_blob":"29db9ef723943f5a24069404962385706d50b3f7"},"full_creation_custody":{"bytes":89967,"sha256":"f606be726af16fde4b858bb412cc40e434c4d5d2477d450bb25925939c934cce","git_blob":"d56ce36471867ceb5f841f478b00b1a8a52b13cb"}},"current_dependency_plan":[{"kind":"PLANNED_EARLIER_FRESH_TARGET","module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"target_index":1,"ordered_audits":["Fusion196.VerticalStack.vertical_cons_iff","Fusion196.VerticalStack.row_actual_unique","Fusion196.VerticalStack.vertical_actual","Fusion196.VerticalStack.vertical_complete"],"verification_scope":"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS","required_status":"REQUIRE_FULL_PASS","object_resolution":"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]}],"current_source_catalog":{"bytes":30836,"sha256":"4c5fd22731765ead579195fdbd6d1f3ace17c9857f03f119403251a38bb90924","git_blob":"07e8dff5178a21a312b441e12a90139f0944cf7c"},"current_copy_base":{"bytes":153014,"sha256":"a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b","git_blob":"b72969ec5fe9e937c337d83b5950ef6776ccb18d"},"current_context_count":4,"current_required_count":4,"current_unused_count":0,"current_donor_count":0,"current_same_run_edges":[{"consumer_index":2,"provider_index":1,"module":"P196.VerticalStack.LiteralCore","source":{"bytes":9245,"sha256":"7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63","git_blob":"6c50ae21375785baf7a50bb111901d632795f878"},"required_status":"REQUIRE_FULL_PASS"}],"continued_target_indices":[1,2],"fresh_target_indices":[],"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Distinct control review, Root freeze and unique ACTIVATE are required. Root then creates only the two exact new continuation paths after actual probe/context; original global bindings remain held and unchanged. Target2 requires the same current-run target1 FULL PASS before local intent and each native stage.","original_terminal_statuses":["UNENTERED_INFRASTRUCTURE_STOP","UNENTERED_BLOCKED"],"original_admission_failure_stage":"WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"}''')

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

def validate_mod11_original_pass():
    global MOD11_COPY_VALIDATED
    if (len(MOD11_ORIGINAL_PROVIDER_SPECS) != 2 or len(PROVIDER_SPECS) != 10
            or [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}
                for row in MOD11_ORIGINAL_PROVIDER_SPECS]
               != [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}
                   for row in PROVIDER_SPECS[:2]]):
        raise RuntimeError("Historical mod11 two-provider tuples differ from current canonical first two")
    policy = MOD11_COPY_POLICY
    pins = policy["pins"]
    if (M["original_full_pass_copy_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["original_FULL_PASS_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC]
            or policy["expected_provider"] != {k: MOD11_PROVIDER_SPEC[k] for k in
                                              ("module", "source", "object", "imports", "transport")}):
        raise RuntimeError("Exact accepted mod11 copied-provider authority differs")
    values, raw_inputs = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Accepted mod11 complete original controller")
                RECEIPT_CACHE[pin["git_blob"]] = (None, raw)
            raw = RECEIPT_CACHE[pin["git_blob"]][1]
            checked(raw, pin, "Accepted mod11 complete original controller")
            raw_inputs[name] = raw
        else:
            values[name], raw_inputs[name] = pinned_json(pin, "Accepted mod11 original " + name)
    provider = MOD11_PROVIDER_SPEC
    old_m, catalog = values["original_manifest"], values["original_source_catalog"]
    old_p, receipt = values["original_provider_catalog"], values["original_receipt"]
    adoption, terminal, summary = values["Root_adoption"], values["terminal_metadata"], values["terminal_summary"]
    frames, creation, admission = values["frame_index"], values["original_creation_custody"], values["original_admission_custody"]
    transport, reconstruction, physical = values["transport_receipt"], values["transport_reconstruction"], values["physical_readback"]
    def need(condition, message):
        if not condition:
            raise RuntimeError("Accepted mod11 original copy: " + message)
    def value(response):
        need(isinstance(response, dict) and response.get("isError") is not True,
             "original connector did not expose a successful response")
        structured = response.get("structuredContent")
        need(isinstance(structured, dict), "complete structured original response is absent")
        if isinstance(structured.get("content"), str):
            return json.loads(structured["content"])
        return structured
    need(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and old_m["controller_identity"] == pins["original_controller"]
         and old_m["source_catalog"] == pins["original_source_catalog"]
         and old_m["provider_catalog"] == pins["original_provider_catalog"]
         and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
         and old_m["limits"] == PINNED_LIMITS
         and old_m["allowed_axioms"] == M["allowed_axioms"]
         and old_m["standard_object_catalog"] == COPY_RUNTIME["standard_object_catalog"],
         "original frozen manifest/runtime identities differ")
    need(old_p["schema"] == "ORIGINAL196_EXACT_LEGACY_COPY_CATALOG_V1"
         and old_p["count"] == 2 and old_p["accepted_pairs"] == MOD11_ORIGINAL_PROVIDER_SPECS
         and old_p["compiled_proof_providers"] == [] and old_p["native_inline_providers"] == []
         and old_p["donors"] == [] and old_p["authorities"] == MOD11_ORIGINAL_COPY_AUTHORITIES
         and old_p["runtime"] == COPY_RUNTIME,
         "original two-provider context differs")
    old_target = catalog["sources"][0]
    need(len(catalog["sources"]) == 2 and old_target["module"] == provider["module"]
         and old_target["source_identity"] == provider["source"]
         and old_target["imports"] == provider["imports"]
         and old_target["exact_ordered_audit_names"] == policy["ordered_audits"]
         and old_target["exact_ordered_imported_audit_names"] == policy["ordered_audits"]
         and old_target["expected_audit_count"] == 6 and old_target["expected_imported_audit_count"] == 6
         and old_target["verification_scope"] == policy["verification_scope"]
         and old_target["proof_claim"] == policy["proof_claim"],
         "complete original source/audit contract differs")
    checked(old_target["full_source_utf8"].encode(), provider["source"], "Accepted mod11 complete original source")
    need(re.findall(r"^import\s+(\S+)\s*$", old_target["full_source_utf8"], re.M) == provider["imports"],
         "original literal imports differ")
    need(receipt["module"] == provider["module"] and receipt["source"] == provider["source"]
         and receipt["exact_source_utf8"] == old_target["full_source_utf8"]
         and receipt["source_after"] == provider["source"] and receipt["object"] == provider["object"]
         and receipt["source_catalog"] == pins["original_source_catalog"]
         and receipt["source_catalog_index"] == 0 and receipt["input_manifest"] == pins["original_manifest"]
         and receipt["source_commit"] == policy["original_head"]
         and receipt["imports"] == provider["imports"] and receipt["status"] == PASS
         and receipt["verification_status"] == PASS and type(receipt["invocations"]) is int
         and receipt["invocations"] == 1 and receipt["expected_public_theorem_audits"] == 6
         and receipt["expected_imported_axiom_reports"] == 6
         and receipt["expected_existing_api_type_checks"] == []
         and receipt["verification_scope"] == policy["verification_scope"]
         and receipt["proof_claim"] == policy["proof_claim"]
         and receipt["accepted_provider_compiles"] == 0 and receipt["accepted_provider_replays"] == 0
         and receipt["provider_source_objects_unchanged"] is True
         and receipt["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
         "complete original strict PASS receipt differs")
    need(receipt["source_entry_claim_created"] is True and receipt["root_original_binding_exists"] is True
         and receipt["source_entry_claim_created_by_runner"] is False
         and receipt["root_original_binding_validated"] is True and receipt["local_exclusive_intent_created"] is True
         and receipt["source_entry_claim_creation_authority"] ==
             "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT",
         "original source-entry authority differs")
    need(receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"]
         and receipt["runtime_integrity_before"]["status"] == "EXACT"
         and receipt["runtime_integrity_before"]["standard_object_count"] == 1471
         and receipt["runtime_integrity_before"]["standard_catalog"] == COPY_RUNTIME["standard_object_catalog"]
         and receipt["runtime_integrity_before"]["lean_sha256"] == COPY_RUNTIME["compiler_sha256"]
         and receipt["runtime_integrity_before"]["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
         "original runtime or same-object checker differs")
    need(len(receipt["object_versions"]) == 1
         and receipt["object_versions"][0]["stage"] == "compile"
         and receipt["object_versions"][0]["identity"] == provider["object"]
         and receipt["compile_preserved_before_checker"] is True,
         "original emitted-object preservation differs")
    need(set(receipt["stages"]) == set(policy["required_stage_names"]), "original stage set differs")
    old_root = "/home/runner/work/_temp/" + old_m["prefix"].rsplit("/", 1)[1] + "-" + policy["original_run_id"]
    expected_argv = {
        "compile": [old_root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                    old_root + "/context/" + provider["module"].replace(".", "/") + ".olean",
                    provider["module"].replace(".", "/") + ".lean"],
        "official_checker": [old_root + "/lean4checker/.lake/build/bin/lean4checker", "-v", provider["module"]],
        "imported_axiom_audit": [old_root + "/lean-4.19.0-linux/bin/lean", "-j1", old_root + "/Audit1.lean"]}
    for stage_name in policy["required_stage_names"]:
        stage = receipt["stages"][stage_name]
        need(stage["status"] == "COLLECTED" and stage["process_created"] is True
             and type(stage["exit_code"]) is int and stage["exit_code"] == 0
             and stage["wall_timeout"] is False and stage["argv"] == expected_argv[stage_name],
             "original compiler/checker/imported process differs")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode(), stage[stream + "_identity"], "Accepted mod11 original " + stage_name + " " + stream)
    need(audit_output(receipt["stages"]["compile"], policy["ordered_audits"]) == receipt["inline_axiom_audit"]
         and audit_output(receipt["stages"]["imported_axiom_audit"], policy["ordered_audits"]) == receipt["imported_axiom_audit"]
         and receipt["inline_axiom_audit"]["passed"] is True
         and receipt["imported_axiom_audit"]["passed"] is True
         and len(receipt["inline_axiom_audit"]["reports"]) == 6
         and len(receipt["imported_axiom_audit"]["reports"]) == 6
         and receipt["imported_api_type_checks"]["names"] == []
         and receipt["imported_api_type_checks"]["passed"] is True
         and receipt["imported_audit_source_utf8"] == old_target["imported_audit_source_utf8"],
         "original ordered public reports differ")
    run = terminal["run"]
    jobs = terminal["jobs"]["jobs"]
    need(type(run["id"]) is int and run["id"] == int(policy["original_run_id"])
         and run["head_sha"] == policy["original_head"] and run["run_attempt"] == 1
         and run["head_branch"] == BRANCH and run["event"] == "push"
         and run["status"] == "completed" and run["conclusion"] == "success"
         and len(jobs) == 1 and jobs[0]["id"] == policy["original_job_id"]
         and jobs[0]["run_id"] == run["id"] and jobs[0]["head_sha"] == run["head_sha"]
         and jobs[0]["status"] == "completed" and jobs[0]["conclusion"] == "success",
         "original terminal run/job differs")
    need(summary["run_id"] == policy["original_run_id"] and summary["head"] == policy["original_head"]
         and summary["status"] == "PASS" and len(summary["targets"]) == 2
         and [r["source"]["git_blob"] for r in summary["targets"]] ==
             [r["source_identity"]["git_blob"] for r in catalog["sources"]]
         and all(r["status"] == PASS and r["invocations"] == 1 for r in summary["targets"])
         and summary["usable_provider_count"] == 4 and summary["verified_public_theorem_audits"] == 10
         and summary["accepted_provider_compiles"] == 0 and summary["accepted_provider_replays"] == 0
         and summary["repository_api_mutations"] == 0,
         "original complete two-PASS outcome differs")
    need(adoption["repository"] == REPO and type(adoption["run_id"]) is int
         and adoption["run_id"] == int(policy["original_run_id"])
         and adoption["job_id"] == policy["original_job_id"] and adoption["attempt"] == 1
         and adoption["head"] == policy["original_head"] and adoption["original_log_reads"] == 1
         and adoption["terminal"] == pins["terminal_metadata"]
         and adoption["summary"] == pins["terminal_summary"] and adoption["frames"] == pins["frame_index"]
         and len(adoption["results"]) == 2,
         "complete original Root adoption differs")
    adopted = [r for r in adoption["results"] if r["source"] == provider["source"]]
    need(len(adopted) == 1 and adopted[0]["object"] == provider["object"]
         and adopted[0]["receipt"] == pins["original_receipt"] and adopted[0]["status"] == PASS
         and adopted[0]["original_source_invocations"] == 1
         and adopted[0]["inline_axiom_audit"] == receipt["inline_axiom_audit"]
         and adopted[0]["imported_axiom_audit"] == receipt["imported_axiom_audit"],
         "accepted target adoption differs")
    for field in ("compile_carrier", "final_carrier"):
        carrier = receipt[field]
        expected = policy["original_compile_carrier" if field == "compile_carrier" else "original_result_carrier"]
        need(carrier == expected and adopted[0][field] == carrier
             and carrier["run"] == policy["original_run_id"] and carrier["head"] == policy["original_head"]
             and carrier["immutable_overwrite"] is False
             and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
             and carrier["transport"]["package"] == carrier["package"],
             "original immutable carrier differs")
        matches = [a for a in terminal["artifacts"]["artifacts"] if a["id"] == carrier["artifact_id"]]
        need(len(matches) == 1 and matches[0]["name"] == carrier["artifact_name"]
             and matches[0]["workflow_run"]["id"] == int(policy["original_run_id"])
             and matches[0]["workflow_run"]["head_sha"] == policy["original_head"]
             and matches[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and matches[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and matches[0]["expired"] is False,
             "original carrier metadata differs")
    need(frames["run_id"] == int(policy["original_run_id"]) and frames["job_id"] == policy["original_job_id"]
         and frames["frame_count"] == 53 and len(frames["frames"]) == 53 and frames["unique_count"] == 30
         and adoption["original_log"] == frames["log"],
         "complete original frame inventory differs")
    for frame in frames["frames"]:
        need(frame["header"]["published"] == frame["identity"] and frame["end"]["published"] == frame["identity"]
             and frame["header"]["label"] == frame["label"] and frame["end"]["label"] == frame["label"],
             "original frame exact closure differs")
    required_frames = {"target001-complete/receipt.json": pins["original_receipt"]}
    for stage_name, stem in (("compile", "compile"), ("official_checker", "official-checker"), ("imported_axiom_audit", "imported-audit")):
        for stream in ("stdout", "stderr"):
            required_frames["target001-complete/target001-" + stem + "." + stream + ".txt"] = receipt["stages"][stage_name][stream + "_identity"]
    for label, expected in required_frames.items():
        matches = [f for f in frames["frames"] if f["label"] == label]
        need(len(matches) == 1 and matches[0]["identity"] == expected, "original complete receipt or native stream frame differs")
    arguments = creation["arguments"]
    need(creation["tool"] == "mcp__codex_apps__github_create_file"
         and creation["source_git_blob"] == provider["source"]["git_blob"]
         and set(arguments) == {"repository_full_name", "branch", "path", "message", "content"}
         and arguments["repository_full_name"] == REPO and arguments["branch"] == BRANCH
         and arguments["path"] == GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json",
         "original create-only request differs")
    binding_raw = arguments["content"].encode()
    binding = json.loads(binding_raw)
    binding_id = ident(binding_raw)
    entry = receipt["original_entry"]
    need(len(binding) == 31 and binding["schema"] == policy["original_binding_schema"]
         and binding["run_id"] == policy["original_run_id"] and binding["run_attempt"] == 1
         and binding["head"] == policy["original_head"] and binding["job_id"] == policy["original_job_id"]
         and binding["repository"] == REPO and binding["branch"] == BRANCH
         and binding["manifest"] == pins["original_manifest"] and binding["controller"] == pins["original_controller"]
         and binding["source_catalog"] == pins["original_source_catalog"]
         and binding["provider_catalog"] == pins["original_provider_catalog"]
         and binding["module"] == provider["module"] and binding["source"] == provider["source"]
         and binding["ordered_audits"] == policy["ordered_audits"]
         and binding["max_original_compiler_entries"] == 1 and binding["root_create_only_file_required"] is True
         and binding["global_entry_path"] == arguments["path"] and binding["owner_anchor"] == OWNER_ANCHOR,
         "complete original 31-field binding differs")
    expected_dependency = [{"kind": "COPIED_EXACT_PROVIDER", "module": MOD11_ORIGINAL_PROVIDER_SPECS[1]["module"],
                            "source": MOD11_ORIGINAL_PROVIDER_SPECS[1]["source"], "object": MOD11_ORIGINAL_PROVIDER_SPECS[1]["object"]}]
    need(binding["direct_project_dependency_plan"] == expected_dependency
         and binding["verification_scope"] == policy["verification_scope"]
         and binding["proof_claim"] == policy["proof_claim"]
         and binding["fresh_dependency_policy"] == old_m["fresh_dependency_policy"]
         and binding["excluded_prior_sources"] == old_m["excluded_prior_source_ids"]
         and binding["claim_marker"] == old_m["claim_marker"]
         and binding["workflow_id"] == run["workflow_id"] and binding["workflow_path"] == run["path"]
         and binding["job_name"] == jobs[0]["name"]
         and binding["prior_http403_not_resolved_or_retried"] is True,
         "original bound dependency/scope differs")
    created = value(creation["original_response"])
    commit = creation["full_creation_commit"]
    need(set(created) == {"commit_sha"} and created["commit_sha"] == commit["sha"]
         and value(creation["full_creation_commit_response"]) == commit
         and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == creation["absence_head"]
         and len(commit["files"]) == 1 and commit["files"][0]["filename"] == arguments["path"]
         and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == binding_id["git_blob"],
         "original successful sole-added commit differs")
    file_response = creation["file_readback"]
    need(value(file_response) == binding and file_response["structuredContent"]["content"] == arguments["content"]
         and file_response["structuredContent"]["sha"] == binding_id["git_blob"]
         and entry["commit"] == commit["sha"] and entry["binding_path"] == arguments["path"]
         and entry["binding_identity"] == binding_id and entry["binding"] == binding
         and entry["created_by_this_controller"] is False and entry["readback_complete"] is True
         and entry["observed_ref"] == BRANCH and entry["source_invocations"] == 0
         and entry["repository_write_by_runner"] is False
         and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
         and entry["once_only_claim_remains_held_on_any_failure"] is True,
         "original binding readback and local intent differ")
    actual = admission["actual_input"]
    need(actual["manifest"] == old_m and actual["manifest_utf8"].encode() == raw_inputs["original_manifest"]
         and actual["manifest_identity"] == pins["original_manifest"]
         and actual["catalog"] == catalog and actual["catalog_utf8"].encode() == raw_inputs["original_source_catalog"]
         and actual["providers"] == old_p and actual["provider_catalog_utf8"].encode() == raw_inputs["original_provider_catalog"]
         and len(actual["original_successes"]) == 2
         and actual["original_successes"][0] == creation,
         "original admission inputs differ")
    raw_admission = admission["rendered"]["raw_admission"]
    admitted = admission["rendered"]["admission"]
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    need(raw_admission.startswith(begin + "\n") and raw_admission.endswith("\n" + end)
         and raw_admission.count(begin) == 1 and raw_admission.count(end) == 1,
         "original rendered admission block differs")
    rendered_inner = raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()
    need(set(admitted) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
         and admitted["schema"] == policy["original_admission_schema"] and admitted["repository"] == REPO
         and admitted["run_id"] == policy["original_run_id"] and admitted["run_attempt"] == 1
         and admitted["head"] == policy["original_head"] and admitted["manifest"] == pins["original_manifest"]
         and len(admitted["entries"]) == 2 and json.loads(rendered_inner) == admitted,
         "complete original seven-field admission differs")
    expected_entry = {"source_git_blob": provider["source"]["git_blob"],
        "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": BRANCH, "path": arguments["path"],
                    "content_identity": binding_id, "sha_argument_supplied": False},
        "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": created}
    need(admitted["entries"][0] == expected_entry
         and entry["creation_authority"]["original_connector_record"] == expected_entry
         and entry["creation_authority"]["commit"] == commit["sha"]
         and entry["creation_authority"]["single_added_file_commit_verified"] is True
         and entry["creation_authority"]["HTTP_status_not_exposed_by_connector"] is True
         and summary["root_bindings"][provider["source"]["git_blob"]] == commit["sha"]
         and summary["targets"][0]["original_entry"] == entry,
         "original admission success authority differs")
    owner = value(admission["readback"])
    owner_body = owner["body"]
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    need(admission["arguments"]["repo_full_name"] == REPO
         and admission["arguments"]["comment_id"] == OWNER_ANCHOR
         and value(admission["original_response"])["id"] == OWNER_ANCHOR
         and owner["id"] == OWNER_ANCHOR and owner_body == admission["arguments"]["comment"]
         and owner_body.count(begin) == 1 and owner_body.count(end) == 1,
         "original complete owner readback differs")
    owner_raw = owner_body.split(begin, 1)[1].split(end, 1)[0].strip()
    owner_block = begin + owner_body.split(begin, 1)[1].split(end, 1)[0] + end
    need(owner_block == raw_admission and owner_raw == rendered_inner and json.loads(owner_raw) == admitted,
         "original raw admission body differs")
    need(binding["probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
         and binding["initial_context_artifact"] == summary["initial_context_carrier"]["artifact_id"]
         and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT",
         "original probe/context binding differs")
    need(transport["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and transport["source"] == provider["source"] and transport["object"] == provider["object"]
         and transport["original_run"] == int(policy["original_run_id"])
         and transport["original_head"] == policy["original_head"]
         and transport["original_full_PASS_receipt"] == pins["original_receipt"]
         and transport["Root_adoption"] == pins["Root_adoption"]
         and transport["artifact_id"] == receipt["compile_carrier"]["artifact_id"]
         and transport["outer_archive"] == receipt["compile_carrier"]["outer_archive"]
         and transport["package"] == receipt["compile_carrier"]["package"]
         and transport["package_member"] == receipt["compile_carrier"]["package_member"]
         and transport["extracted_member"] == "object/" + provider["module"].replace(".", "/") + ".olean"
         and transport["current_run"] == policy["transport_run_id"]
         and transport["current_head"] == policy["transport_head"] and transport["current_attempt"] == 1,
         "exact later transport receipt differs")
    for field in ("compiler_invocations", "checker_invocations", "source_entries", "provider_rebuilds",
                  "original_job_log_endpoint_reads", "archive_extractions_to_filesystem",
                  "non_object_tar_file_contents_read", "request_retries"):
        need(type(transport[field]) is int and transport[field] == 0, "later transport gained a proof/replay action")
    need(transport["signed_redirect_authorization_forwarded"] is False
         and [q["status"] for q in transport["requests"]] == [200, 200, 302, 200]
         and transport["requests"][-1]["authorization_attached"] is False,
         "bounded transport request/redirect policy differs")
    need(reconstruction["status"] == "EXACT_HASH_AND_ORIGINAL_CREATE_SUCCESS"
         and reconstruction["object"] == provider["object"] and reconstruction["receipt"] == pins["transport_receipt"]
         and reconstruction["original_proof_receipt"] == pins["original_receipt"]
         and reconstruction["original_transport_log_reads"] == 1
         and len(reconstruction["chunk_checks"]) == transport["chunk_count"] == 62
         and sum(v["bytes"] for v in reconstruction["chunk_checks"]) == provider["object"]["bytes"],
         "complete later transport reconstruction differs")
    offset = 0
    for index, chunk in enumerate(reconstruction["chunk_checks"], 1):
        need(chunk["index"] == index and chunk["offset"] == offset
             and 0 < chunk["bytes"] <= transport["chunk_bytes"]
             and re.fullmatch(r"[0-9a-f]{64}", chunk["sha256"]) is not None,
             "later transport chunk accounting differs")
        offset += chunk["bytes"]
    need(physical["repository"] == REPO and physical["ref"] == policy["physical_object_commit"]
         and physical["path"] == policy["physical_object_path"] and physical["encoding"] == "base64"
         and physical["object"] == provider["object"] and physical["full_exact"] is True
         and physical["complete_base64_characters"] == 4 * ((provider["object"]["bytes"] + 2) // 3)
         and physical["transport_receipt"] == pins["transport_receipt"]
         and physical["reconstruction"] == pins["transport_reconstruction"]
         and physical["source"] == provider["source"]["git_blob"]
         and physical["source_qualification"] == pins["original_receipt"]
         and physical["proof_replays"] == 0 and physical["original_proof_log_reads"] == 0
         and physical["new_transport_log_reads"] == 1
         and value(physical["original_create_response"])["sha"] == provider["object"]["git_blob"]
         and value(reconstruction["original_create_response"])["sha"] == provider["object"]["git_blob"],
         "exact physical Git object readback differs")
    MOD11_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_FULL_PASS_COPY",
            "original_receipt": pins["original_receipt"], "Root_adoption": pins["Root_adoption"],
            "physical_readback": pins["physical_readback"], "retained_transport": provider["transport"],
            "no_compile": True, "no_replay": True}

def validate_history_original_pass():
    """Validate fixed accepted 9a evidence only; perform no I/O or proof execution."""
    global HISTORY_COPY_VALIDATED
    HISTORY_COPY_VALIDATED = False
    if MOD11_COPY_VALIDATED is not True:
        raise RuntimeError("Accepted history requires the already-validated exact mod11 copy")
    p = HISTORY_PROVIDER_SPEC
    pins = HISTORY_EVIDENCE_PINS
    expected_pins = {
        "native_receipt": {
            "bytes": 77150,
            "sha256": "304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063",
            "git_blob": "e54c8bae590c1fc51a758b833af62016b989a28c"
        },
        "Root_adoption": {
            "bytes": 20553,
            "sha256": "765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96",
            "git_blob": "d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9"
        },
        "transport_receipt": {
            "bytes": 4784,
            "sha256": "a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46",
            "git_blob": "6ce9cc4122f50634c125345ef5e89ce256dd5979"
        },
        "transport_reconstruction": {
            "bytes": 2299,
            "sha256": "ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2",
            "git_blob": "381d69ca92a65b09cbc65baf28b03e628b7718c8"
        },
        "physical_readback": {
            "bytes": 1630,
            "sha256": "65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d",
            "git_blob": "c651ca507d3bbdf3b4f7e298322b3ac22ef7818d"
        }
    }
    expected_source = {"bytes":3436,"sha256":"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2","git_blob":"9a24550d2de2a7721d012966a395d3d244a88d6b"}
    expected_object = {"bytes":121080,"sha256":"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228","git_blob":"45136df57102fed7aa13504d2e114cbf6627c5a8"}
    module = "P196.Original196ModElevenHistoryDomain"
    if (set(p) != {"module", "source", "object", "imports", "transport", "qualification"}
            or p["module"] != module or p["source"] != expected_source
            or p["object"] != expected_object
            or p["imports"] != ["P196.Original196FirstCountFourModEleven"]
            or MOD11_PROVIDER_SPEC["module"] != p["imports"][0]
            or pins != expected_pins
            or PROVIDERS["accepted_history_evidence_pins"] != pins
            or PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, p, D434_PROVIDER_SPEC]
            or p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}):
        raise RuntimeError("Accepted history is not the exact additional copied provider")
    q = p["qualification"]
    if q != {
            "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
            "original_receipt": pins["native_receipt"],
            "Root_adoption": pins["Root_adoption"],
            "transport_receipt": pins["transport_receipt"],
            "transport_reconstruction": pins["transport_reconstruction"],
            "physical_readback": pins["physical_readback"],
            "original_source_invocations": 1, "raw_object_available": True,
            "compiler_invocations_in_current_context": 0,
            "checker_replays_in_current_context": 0}:
        raise RuntimeError("Accepted history qualification differs")
    evidence = PROVIDERS["accepted_history_evidence"]
    if set(evidence) != set(pins):
        raise RuntimeError("Accepted history requires exactly five complete evidence texts")
    decoded = {}
    for name, pin in pins.items():
        entry = evidence[name]
        if (set(entry) != {"identity", "full_text"} or entry["identity"] != pin
                or not isinstance(entry["full_text"], str)):
            raise RuntimeError("Accepted history evidence schema or identity differs")
        raw = entry["full_text"].encode("utf-8")
        checked(raw, pin, "Accepted history " + name)
        decoded[name] = json.loads(raw)
    r, a = decoded["native_receipt"], decoded["Root_adoption"]
    audits = [
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.canonical_after_six",
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_after_six",
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.startup_checked",
        "Agent107.FoldedTransducer.ModElevenHistoryDomain.literal_all_times",
    ]
    imported = "import " + module + "\n\n" + "\n\n".join("#print axioms " + n for n in audits) + "\n"
    passed = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
    if (r["module"] != module or r["source"] != p["source"]
            or r["source_after"] != p["source"] or r["object"] != p["object"]
            or r["imports"] != p["imports"]
            or type(r["invocations"]) is not int or r["invocations"] != 1
            or r["status"] != passed or r["verification_status"] != passed
            or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
            or r["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or r["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
            or r["expected_public_theorem_audits"] != 4
            or r["expected_imported_axiom_reports"] != 4
            or r["expected_existing_api_type_checks"] != []
            or r["imported_audit_source_utf8"] != imported
            or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
            or any(r[k] is not True for k in (
                "source_entry_claim_created", "root_original_binding_exists",
                "root_current_binding_exists", "root_original_binding_validated",
                "compile_preserved_before_checker", "provider_source_objects_unchanged"))):
        raise RuntimeError("Original history three-gate qualification differs")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Original history full source")
    if (r["entry_kind"] != "UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION"
            or r["original_run_id"] != "53149039245"
            or r["original_run_source_native_entries"] != 0
            or r["maximum_total_selected_source_native_entries"] != 1
            or r["recursive_continuation"] is not False
            or r["source_entry_claim_created_by_runner"] is not False
            or r["source_entry_claim_creation_authority"] !=
                "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY"
            or r["original_entry"]["source_invocations"] != 0
            or r["original_entry"]["repository_write_by_runner"] is not False):
        raise RuntimeError("Original history zero-entry continuation provenance differs")
    if (len(r["object_versions"]) != 1
            or r["object_versions"][0]["stage"] != "compile"
            or r["object_versions"][0]["identity"] != p["object"]
            or set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}):
        raise RuntimeError("Original history exact object or stage set differs")
    for stage in r["stages"].values():
        if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                or stage["wall_timeout"] is not False):
            raise RuntimeError("Original history stage did not pass")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode("utf-8"), stage[stream + "_identity"],
                    "Original history " + stream)
    if (r["stages"]["official_checker"]["stdout"] != "replaying " + module + "\n"
            or r["stages"]["official_checker"]["argv"][-2:] != ["-v", module]):
        raise RuntimeError("Original history same-module checker differs")
    for key, stage in (("inline_axiom_audit", "compile"),
                       ("imported_axiom_audit", "imported_axiom_audit")):
        audit = audit_output(r["stages"][stage], audits)
        if audit["passed"] is not True or audit != r[key]:
            raise RuntimeError("Original history exact ordered audits differ")
    types = r["imported_api_type_checks"]
    if (types["names"] != [] or types["passed"] is not True
            or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"):
        raise RuntimeError("Original history imported audit driver qualification differs")
    checked(imported.encode("utf-8"), types["source"], "Original history imported audit driver")
    runtime = r["runtime_integrity_before"]
    if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
            or runtime["standard_catalog"] != M["standard_object_catalog"]
            or runtime["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
            or runtime["standard_object_count"] != 1471
            or runtime["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or runtime["lean_sha256"] != COPY_RUNTIME["compiler_sha256"]
            or runtime["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Original history runtime compatibility differs")
    hits = [v for v in a["results"] if v["module"] == module]
    if (a["schema"] != "ROOT_ORIGINAL196_HISTORY_DOMAIN_CLOSURE_NATIVE_ADOPTION_V1"
            or a["status"] != "ONE_ORIGINAL_SOURCE_FULL_PASS_ONE_SOURCE_REJECTED"
            or a["run_id"] != "53176243701" or a["job_id"] != 164669413701
            or a["run_attempt"] != 1 or a["head"] != "0bc8c479a7bc681b369ef940bf08f0fe892bf572"
            or len(hits) != 1 or hits[0]["source"] != p["source"]
            or hits[0]["object"] != p["object"] or hits[0]["receipt"] != pins["native_receipt"]
            or hits[0]["status"] != passed or hits[0]["ordered_audits"] != audits
            or hits[0]["inline_axioms"] != r["inline_axiom_audit"]["reports"]
            or hits[0]["imported_axioms"] != r["imported_axiom_audit"]["reports"]
            or hits[0]["compile_carrier"] != r["compile_carrier"]
            or hits[0]["object_raw_Git_available"] is not False
            or a["accepted_rebuilds"] != 0 or a["accepted_replays"] != 0):
        raise RuntimeError("Root original history adoption differs")
    tr = decoded["transport_receipt"]
    carrier = r["compile_carrier"]
    if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            or tr["repository"] != "taco-jpg/p196-algorithm"
            or tr["source"] != p["source"] or tr["object"] != p["object"]
            or tr["original_full_PASS_receipt"] != pins["native_receipt"]
            or tr["Root_adoption"] != pins["Root_adoption"]
            or type(tr["original_run"]) is not int or tr["original_run"] != 53176243701
            or tr["original_head"] != a["head"]
            or tr["current_run"] != "53179283128" or tr["current_attempt"] != 1
            or tr["current_head"] != "0730756d114094f75f7df32edfddec3093a57e13"
            or tr["artifact_id"] != 18416622122 or tr["artifact_id"] != carrier["artifact_id"]
            or tr["artifact_name"] != carrier["artifact_name"]
            or tr["outer_archive"] != carrier["outer_archive"]
            or tr["package"] != carrier["package"] or tr["package_member"] != carrier["package_member"]
            or tr["extracted_member"] != "object/" + module.replace(".", "/") + ".olean"
            or tr["chunk_count"] != 8 or tr["chunk_bytes"] != 16384
            or any(tr[k] != 0 for k in (
                "compiler_invocations", "checker_invocations", "source_entries", "provider_rebuilds",
                "original_job_log_endpoint_reads", "repository_mutations",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"))
            or tr["signed_redirect_authorization_forwarded"] is not False):
        raise RuntimeError("Exact successful history transport custody differs")
    requests = tr["requests"]
    if (len(requests) != 4
            or [x["label"] for x in requests] != [
                "activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
            or [x["status"] for x in requests] != [200, 200, 302, 200]
            or any(x["method"] != "GET" for x in requests)
            or any(x["authorization_attached"] is not True for x in requests[:3])
            or requests[3]["authorization_attached"] is not False
            or requests[3]["bytes"] != carrier["outer_archive"]["bytes"]):
        raise RuntimeError("History transport exact request and authorization custody differs")
    meta = tr["artifact_metadata"]
    if (meta["id"] != tr["artifact_id"] or meta["name"] != tr["artifact_name"]
            or meta["size_in_bytes"] != carrier["outer_archive"]["bytes"]
            or meta["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
            or meta["workflow_run"]["id"] != tr["original_run"]
            or meta["workflow_run"]["head_sha"] != a["head"]):
        raise RuntimeError("History original archive identity differs")
    rc = decoded["transport_reconstruction"]
    if (rc["schema"] != "ROOT_EXACT_HISTORY_DOMAIN_OBJECT_RECONSTRUCTION_V1"
            or type(rc["run_id"]) is not int or rc["run_id"] != 53179283128
            or rc["job_id"] != 164679035105 or rc["head"] != tr["current_head"]
            or rc["receipt"] != pins["transport_receipt"] or rc["object"] != p["object"]
            or rc["frame_count"] != 11 or rc["original_job_log_endpoint_reads"] != 1
            or rc["original_proof_job_log_endpoint_reads"] != 0
            or rc["all_chunk_and_whole_identities_exact"] is not True
            or rc["accepted_original_source"] != p["source"]["git_blob"]
            or rc["compiler_invocations"] != 0 or rc["checker_invocations"] != 0
            or len(rc["chunks"]) != tr["chunk_count"]):
        raise RuntimeError("History exact new-transport reconstruction differs")
    offset = 0
    for i, chunk in enumerate(rc["chunks"], 1):
        size = min(tr["chunk_bytes"], p["object"]["bytes"] - offset)
        if (chunk["index"] != i or chunk["offset"] != offset or chunk["bytes"] != size
                or size <= 0 or len(chunk["sha256"]) != 64):
            raise RuntimeError("History transport chunk coverage differs")
        offset += size
    if offset != p["object"]["bytes"]:
        raise RuntimeError("History reconstructed object length differs")
    rb = decoded["physical_readback"]
    if (rb["schema"] != "ROOT_EXACT_BINARY_GIT_READBACK_V1"
            or rb["status"] != "FULL_EXACT_ORIGINAL_OBJECT_AVAILABLE"
            or rb["repository"] != "taco-jpg/p196-algorithm"
            or rb["commit"] != "2ba5c6451c1a6ff90c41d4882716276b82fc297b"
            or rb["path"] != "research/checkpoints/original196-history-domain-object-once-transport01/object/P196/Original196ModElevenHistoryDomain.olean"
            or rb["encoding"] != "base64" or rb["object"] != p["object"]
            or rb["decoded_bytes"] != p["object"]["bytes"] or rb["full_exact"] is not True
            or rb["transport_receipt"] != pins["transport_receipt"]
            or rb["reconstruction"] != pins["transport_reconstruction"]
            or rb["original_source"] != p["source"]
            or rb["original_native_receipt"] != pins["native_receipt"]
            or rb["original_Root_adoption"] != pins["Root_adoption"]
            or rb["accepted_proof_rebuilds"] != 0 or rb["original_proof_job_log_endpoint_reads"] != 0):
        raise RuntimeError("History full binary readback qualification differs")
    origin = {
        "kind": "EXACT_ORIGINAL_HISTORY_DOMAIN_FULL_PASS_COPY",
        "module": module, "source": p["source"], "object": p["object"],
        "imports": p["imports"], "original_evidence": dict(pins),
        "original_native_run": a["run_id"], "original_native_head": a["head"],
        "original_native_invocations": 1, "original_separate_official_checker": True,
        "original_entry_kind": r["entry_kind"], "original_pre_entry_source_invocations": 0,
        "original_earliest_run_id": r["original_run_id"],
        "original_earliest_run_source_invocations": 0,
        "historical_adoption_raw_object_available": False, "current_raw_object_available": True,
        "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
        "new_transport_log_reads": 1, "original_proof_log_reads_during_transport": 0,
        "retained_transport": p["transport"], "no_compile": True, "no_replay": True,
    }
    HISTORY_COPY_VALIDATED = True
    return origin

def validate_d434_original_pass():
    """Validate only immutable original acceptance, source-entry custody and physical copy."""
    global D434_COPY_VALIDATED
    D434_COPY_VALIDATED = False
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted d434 copy: " + label)
    require(MOD11_COPY_VALIDATED is True and HISTORY_COPY_VALIDATED is True,
            "canonical mod11/history prerequisites were not validated")
    policy, _ = pinned_json(D434_COPY_POLICY_PIN, "Exact d434 original copy policy")
    require(policy == D434_COPY_POLICY and M["accepted_d434_copy_authority"] == D434_COPY_POLICY_PIN
            and PROVIDERS["accepted_d434_copy_authority"] == D434_COPY_POLICY_PIN,
            "current policy binding differs")
    require(policy["pins"]["original_providers"] == D434_ORIGINAL_PROVIDER_CATALOG_PIN,
            "original canonical12 provider identity differs")
    require(PROVIDERS["count"] == 13
            and PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
            and PROVIDERS["compiled_proof_providers"] == [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC],
            "current exact13 provider tuples differ")
    p = D434_PROVIDER_SPEC
    pins = policy["pins"]
    require(set(pins) == set(policy["required_input_names"]) and len(pins) == 13,
            "complete thirteen-input evidence set differs")
    d = {}
    for name in policy["required_input_names"]:
        pin = pins[name]
        if name in ("source", "original_controller", "raw_admission"):
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "d434 original " + name)
                RECEIPT_CACHE[pin["git_blob"]] = (raw.decode("utf-8"), raw)
            d[name], raw = RECEIPT_CACHE[pin["git_blob"]]
            checked(raw, pin, "d434 original " + name)
        else:
            d[name], _ = pinned_json(pin, "d434 original " + name)
    o = policy["original"]
    r, a, s, c = d["receipt"], d["Root_adoption"], d["terminal_summary"], d["creation"]
    original_m, original_p, original_c = d["original_manifest"], d["original_providers"], d["original_source_catalog"]
    t, ph, mat = d["transport"], d["physical"], d["materialization"]
    require(p["module"] == policy["module"] and p["source"] == policy["source"]
            and p["object"] == policy["object"] and p["imports"] == policy["imports"]
            and p["transport"] == {"kind": "RAW_GIT", "payload": p["object"]},
            "provider/source/object/import/transport tuple differs")
    require(original_p["count"] == 12 and original_p["accepted_pairs"] == PROVIDER_SPECS
            and original_p["compiled_proof_providers"] == [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]
            and original_p["topological_order"] == PROVIDERS["topological_order"][:-1],
            "literal canonical12 prefix differs")
    require(original_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and original_m["repository"] == REPO and original_m["branch"] == "main"
            and original_m["controller_identity"] == pins["original_controller"]
            and original_m["source_catalog"] == pins["original_source_catalog"]
            and original_m["provider_catalog"] == pins["original_providers"]
            and original_m["runtime"] == PINNED_RUNTIME and original_m["checker"] == PINNED_CHECKER
            and original_m["limits"] == PINNED_LIMITS
            and original_m["standard_object_catalog"] == M["standard_object_catalog"],
            "original frozen runtime/catalog boundary differs")
    target = original_c["sources"][0]
    require(len(original_c["sources"]) == 4 and target["module"] == p["module"]
            and target["source_identity"] == p["source"] and target["full_source_utf8"] == d["source"]
            and target["imports"] == p["imports"] and target["exact_ordered_audit_names"] == o["ordered_audits"]
            and target["exact_ordered_imported_audit_names"] == o["ordered_audits"]
            and target["expected_audit_count"] == 17 and target["expected_imported_audit_count"] == 17,
            "original catalog source and audits differ")
    require(re.findall(r"^import\s+(\S+)\s*$", d["source"], re.M) == p["imports"]
            and [p["module"] + "." + n for n in re.findall(r"^#print axioms (\S+)\s*$", d["source"], re.M)] == o["ordered_audits"],
            "original source import/audit text differs")
    require(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            and r["module"] == p["module"] and r["source"] == p["source"] and r["source_after"] == p["source"]
            and r["exact_source_utf8"] == d["source"] and r["object"] == p["object"]
            and r["source_catalog"] == pins["original_source_catalog"]
            and r["input_manifest"] == pins["original_manifest"] and r["source_commit"] == o["head"]
            and type(r["source_catalog_index"]) is int and r["source_catalog_index"] == 0
            and r["original_catalog_sequence"] is None and r["imports"] == p["imports"],
            "original receipt source/manifest/index identity differs")
    require(r["status"] == PASS and r["verification_status"] == PASS
            and type(r["invocations"]) is int and r["invocations"] == 1
            and r["expected_public_theorem_audits"] == 17 and r["expected_imported_axiom_reports"] == 17
            and r["expected_existing_api_type_checks"] == [] and r["record_path"] == "targets/target001.json"
            and r["accepted_provider_compiles"] == 0 and r["accepted_provider_replays"] == 0
            and r["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
            and r["provider_source_objects_unchanged"] is True
            and r["runtime_integrity_before"] == o["runtime"] and r["runtime_integrity_after"] == o["runtime"],
            "original three-gate acceptance or integrity differs")
    require(o["runtime"]["status"] == "EXACT" and o["runtime"]["standard_object_count"] == 1471
            and o["runtime"]["standard_catalog"] == M["standard_object_catalog"]
            and o["runtime"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
            and o["runtime"]["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
            "original runtime qualification differs")
    require(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
            "original verification stage set differs")
    for name in ("compile", "official_checker", "imported_axiom_audit"):
        stage = r["stages"][name]
        require(type(stage["exit_code"]) is int and stage["exit_code"] == 0
                and stage["wall_timeout"] is False and stage["process_created"] is True
                and stage["status"] == "COLLECTED" and 0 <= stage["elapsed_seconds"] <= 1200,
                "original process gate differs: " + name)
        checked(stage["stdout"].encode(), stage["stdout_identity"], "d434 original " + name + " stdout")
        checked(stage["stderr"].encode(), stage["stderr_identity"], "d434 original " + name + " stderr")
        require(stage["stderr"] == "", "nonempty original accepted stderr: " + name)
    require(r["stages"]["compile"]["argv"][1:3] == ["-j1", "-o"]
            and r["stages"]["compile"]["argv"][-1] == p["module"].replace(".", "/") + ".lean"
            and r["stages"]["official_checker"]["argv"][1:] == ["-v", p["module"]]
            and r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n"
            and r["stages"]["imported_axiom_audit"]["argv"][1] == "-j1",
            "original compiler/checker/import process commands differ")
    require(len(r["object_versions"]) == 1 and r["object_versions"][0]["stage"] == "compile"
            and r["object_versions"][0]["identity"] == p["object"]
            and r["compile_preserved_before_checker"] is True,
            "same emitted object or pre-checker preservation differs")
    inline = audit_output(r["stages"]["compile"], o["ordered_audits"])
    imported = audit_output(r["stages"]["imported_axiom_audit"], o["ordered_audits"])
    require(inline["passed"] is True and imported["passed"] is True
            and inline == r["inline_axiom_audit"] and imported == r["imported_axiom_audit"]
            and inline == imported and len(inline["reports"]) == 17,
            "seventeen original inline/imported audit reports differ")
    expected_probe = "import " + p["module"] + "\n" + "".join("\n#print axioms " + n + "\n" for n in o["ordered_audits"])
    require(r["imported_audit_source_utf8"] == expected_probe
            and r["imported_api_type_checks"] == {
                "names": [], "command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",
                "passed": True, "source": ident(expected_probe.encode())},
            "original literal imported audit program differs")
    b = c["binding"]
    require(type(b) is dict and len(b) == 31 and b == o["binding"]
            and type(b["run_id"]) is str and b["run_id"] == o["run_id_string"]
            and type(b["run_attempt"]) is int and b["run_attempt"] == 1
            and type(b["job_id"]) is int and b["job_id"] == o["job_id"]
            and b["head"] == o["head"] and b["manifest"] == pins["original_manifest"]
            and b["controller"] == pins["original_controller"] and b["source_catalog"] == pins["original_source_catalog"]
            and b["provider_catalog"] == pins["original_providers"]
            and b["source"] == p["source"] and b["module"] == p["module"]
            and b["ordered_audits"] == o["ordered_audits"]
            and b["max_original_compiler_entries"] == 1,
            "exact typed original31 binding differs")
    expected_dependencies = []
    for module in p["imports"]:
        rows = [q for q in original_p["accepted_pairs"] + original_p["compiled_proof_providers"] if q["module"] == module]
        require(len(rows) == 1, "missing unique original copied dependency: " + module)
        q = rows[0]
        expected_dependencies.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                                      "source": q["source"], "object": q["object"]})
    require(b["direct_project_dependency_plan"] == expected_dependencies,
            "original two copied dependencies differ")
    require(c["tool"] == "mcp__codex_apps__github_create_file" and c["source_git_blob"] == p["source"]["git_blob"]
            and c["binding_identity"] == o["binding_identity"] and c["absence_head"] == o["absence_head"]
            and set(c["arguments"]) == {"repository_full_name", "branch", "path", "message", "content"}
            and c["arguments"]["repository_full_name"] == REPO and c["arguments"]["branch"] == "main"
            and c["arguments"]["path"] == b["global_entry_path"]
            and json.loads(c["arguments"]["content"]) == b,
            "original supported create-only request differs")
    checked(c["arguments"]["content"].encode(), o["binding_identity"], "d434 original create request full content")
    require(c["original_response"]["isError"] is False
            and c["original_response"]["structuredContent"] == {"commit_sha": o["creation_commit"]},
            "original supported create response differs")
    commit = c["full_creation_commit"]
    require(commit["sha"] == o["creation_commit"] and [x["sha"] for x in commit["parents"]] == [o["absence_head"]]
            and len(commit["files"]) == 1 and commit["files"][0]["filename"] == b["global_entry_path"]
            and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == o["binding_identity"]["git_blob"],
            "sole-added original binding commit differs")
    wrapper = c["full_commit_response"]["structuredContent"]
    require(json.loads(wrapper["content"]) == commit
            and json.loads(wrapper["structuredContent"]["content"]) == commit,
            "complete original commit wrapper projections differ")
    rb = c["full_file_readback"]["structuredContent"]
    require(rb["encoding"] == "utf-8" and rb["sha"] == o["binding_identity"]["git_blob"]
            and rb["content"] == c["arguments"]["content"] and json.loads(rb["content"]) == b,
            "complete original UTF8 file readback differs")
    checked(rb["content"].encode(), o["binding_identity"], "d434 original complete binding readback")
    raw_admission = d["raw_admission"]
    begin, end = o["admission_begin"], o["admission_end"]
    require(raw_admission.count(begin) == 1 and raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end), "original admission markers differ")
    admission = json.loads(raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip())
    require(admission == o["admission"]
            and set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "zero_entry_adoption", "entries"}
            and admission["schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and admission["repository"] == REPO
            and type(admission["run_id"]) is str and admission["run_id"] == o["run_id_string"]
            and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
            and admission["head"] == o["head"] and admission["manifest"] == pins["original_manifest"]
            and len(admission["entries"]) == 4,
            "complete historical eight-field admission differs")
    admission_rows = [x for x in admission["entries"] if x["source_git_blob"] == p["source"]["git_blob"]]
    require(len(admission_rows) == 1, "missing unique original d434 admission")
    entry = admission_rows[0]
    require(entry["tool"] == c["tool"] and entry["request"] == {
                "repository_full_name": REPO, "branch": "main", "path": b["global_entry_path"],
                "content_identity": o["binding_identity"], "sha_argument_supplied": False}
            and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            and entry["response"] == c["original_response"]["structuredContent"],
            "original admission/create request-response join differs")
    oe = r["original_entry"]
    require(oe["commit"] == o["creation_commit"] and oe["binding_path"] == b["global_entry_path"]
            and oe["binding_identity"] == o["binding_identity"] and oe["binding"] == b
            and oe["creation_authority"] == {
                "original_connector_record": entry, "commit": o["creation_commit"],
                "single_added_file_commit_verified": True,
                "creation_method_authority": "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
                "HTTP_status_not_exposed_by_connector": True}
            and oe["created_by_this_controller"] is False and oe["readback_complete"] is True
            and oe["observed_ref"] == "main" and oe["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            and type(oe["source_invocations"]) is int and oe["source_invocations"] == 0
            and oe["repository_write_by_runner"] is False
            and oe["once_only_claim_remains_held_on_any_failure"] is True,
            "original pre-Popen entry authority differs")
    require(oe["resolved_project_providers_before_entry"] == [
                dict(x, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for x in expected_dependencies]
            and r["source_entry_claim_created"] is True and r["source_entry_claim_created_by_runner"] is False
            and r["source_entry_claim_creation_authority"] == "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"
            and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True,
            "original resolved dependencies/local intent differs")
    require(type(s["run_id"]) is str and s["run_id"] == o["run_id_string"] and s["head"] == o["head"]
            and s["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and len(s["targets"]) == 4 and [x["status"] for x in s["targets"]] == o["terminal_status_vector"]
            and [x["invocations"] for x in s["targets"]] == o["terminal_invocations"]
            and s["root_bindings"][p["source"]["git_blob"]] == o["creation_commit"]
            and s["accepted_provider_compiles"] == 0 and s["accepted_provider_replays"] == 0
            and s["source_entry_claims_for_blocked_targets"] == 0 and s["repository_api_mutations"] == 0
            and s["usable_provider_count"] == 13 and s["verified_public_theorem_audits"] == 17,
            "original terminal run/count/result vector differs")
    terminal_keys = ("module", "source", "status", "verification_status", "verification_scope", "proof_claim",
                     "expected_public_theorem_audits", "expected_imported_axiom_reports",
                     "expected_existing_api_type_checks", "invocations", "record_path", "original_entry")
    terminal_row = {k: r[k] for k in terminal_keys}
    terminal_row["blocked_by"] = []
    require(s["targets"][0] == terminal_row, "complete original13-field terminal row differs")
    require(s["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and s["audit_probe"]["carrier"]["artifact_id"] == b["probe_artifact"]
            and s["initial_context_carrier"]["artifact_id"] == b["initial_context_artifact"],
            "original probe/context binding differs")
    require(a["status"] == "ONE_ACTUAL_FULL_PASS_ONE_MEASURED_OOM_TWO_UNENTERED"
            and a["repository"] == REPO and type(a["run_id"]) is int and a["run_id"] == o["run_id"]
            and type(a["job_id"]) is int and a["job_id"] == o["job_id"] and a["head"] == o["head"]
            and a["manifest"] == pins["original_manifest"] and a["source_catalog"] == pins["original_source_catalog"]
            and a["provider_catalog"] == pins["original_providers"] and a["terminal_summary"] == pins["terminal_summary"]
            and len(a["accepted"]) == 1 and a["accepted_provider_compiles"] == 0 and a["accepted_provider_replays"] == 0,
            "Root adoption original run/source boundary differs")
    accepted = a["accepted"][0]
    require(accepted["target_index"] == 1 and accepted["module"] == p["module"]
            and accepted["source"] == p["source"] and accepted["object"] == p["object"]
            and accepted["receipt"] == pins["receipt"] and accepted["status"] == PASS
            and accepted["original_compiler_invocations"] == 1
            and accepted["ordered_audits"] == o["ordered_audits"]
            and accepted["axiom_reports"] == inline["reports"]
            and accepted["inline_and_imported_reports_exactly_equal"] is True
            and accepted["public_theorem_audits"] == 17 and accepted["object_identical_through_all_stages"] is True
            and accepted["provider_sources_objects_unchanged"] is True and accepted["runtime_unchanged"] is True
            and accepted["original_binding"] == o["binding_identity"]
            and accepted["original_creation_commit"] == o["creation_commit"]
            and accepted["original_creation_custody"] == pins["creation"],
            "Root adopted target acceptance differs")
    expected_stages = [{"name": name, "exit_code": r["stages"][name]["exit_code"],
                        "wall_timeout": r["stages"][name]["wall_timeout"],
                        "elapsed_seconds": r["stages"][name]["elapsed_seconds"],
                        "stdout": r["stages"][name]["stdout_identity"],
                        "stderr": r["stages"][name]["stderr_identity"]}
                       for name in ("compile", "official_checker", "imported_axiom_audit")]
    require(accepted["stages"] == expected_stages and accepted["compile_carrier"] == r["compile_carrier"]
            and accepted["final_carrier"] == r["final_carrier"]
            and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
            "Root three-stage/carrier projection differs")
    for carrier_name in ("compile_carrier", "final_carrier"):
        carrier = r[carrier_name]
        require(type(carrier["artifact_id"]) is int and type(carrier["run"]) is str
                and carrier["run"] == o["run_id_string"] and carrier["head"] == o["head"]
                and carrier["immutable_overwrite"] is False and carrier["transport"]["exit_code"] == 0
                and carrier["transport"]["wall_timeout"] is False
                and carrier["transport"]["package"] == carrier["package"],
                "original immutable carrier differs: " + carrier_name)
    require(t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == REPO and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == pins["Root_adoption"] and t["original_full_PASS_receipt"] == pins["receipt"]
            and type(t["original_run"]) is int and t["original_run"] == o["run_id"]
            and t["original_head"] == o["head"] and type(t["current_run"]) is str
            and t["current_run"] == str(policy["physical"]["transport_run"])
            and t["current_head"] == policy["physical"]["transport_head"] and t["current_attempt"] == 1,
            "transport original and current identities differ")
    compile_carrier = r["compile_carrier"]
    require(t["artifact_id"] == compile_carrier["artifact_id"] and t["artifact_name"] == compile_carrier["artifact_name"]
            and t["outer_archive"] == compile_carrier["outer_archive"] and t["package"] == compile_carrier["package"]
            and t["package_member"] == compile_carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean"
            and t["artifact_metadata"]["workflow_run"]["id"] == o["run_id"]
            and t["artifact_metadata"]["workflow_run"]["head_sha"] == o["head"]
            and t["artifact_metadata"]["id"] == compile_carrier["artifact_id"]
            and t["artifact_metadata"]["digest"] == "sha256:" + compile_carrier["outer_archive"]["sha256"],
            "transport exact original artifact/object membership differs")
    require(all(type(t[k]) is int and t[k] == 0 for k in (
                "compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "request_retries",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False
            and len(t["requests"]) == 4 and [x["status"] for x in t["requests"]] == [200, 200, 302, 200]
            and all(x["method"] == "GET" for x in t["requests"])
            and [x["authorization_attached"] for x in t["requests"]] == [True, True, True, False],
            "transport no-replay/read-only authority differs")
    require(ph["status"] == "EXACT_FULL_BYTES_PASS" and ph["repository"] == REPO
            and ph["module"] == p["module"] and ph["source"] == p["source"]
            and ph["accepted_object"] == p["object"] and ph["payload"] == p["object"]
            and ph["carrier_kind"] == "RAW_GIT" and ph["encoding"] == "base64"
            and ph["commit"] == policy["physical"]["payload_commit"] and ph["path"] == policy["physical"]["payload_path"]
            and ph["full_base64_equal"] is True and ph["full_decoded_payload_identity_checked"] is True
            and ph["descriptor"] is None and ph["proof_replays"] == 0
            and ph["original_acceptance"] == pins["Root_adoption"] and ph["original_compile_receipt"] == pins["receipt"]
            and ph["transport_receipt"] == pins["transport"],
            "complete physical Git payload/readback differs")
    require(mat["status"] == "PHYSICAL_ORIGINAL_OBJECT_AVAILABLE" and mat["module"] == p["module"]
            and mat["source"] == p["source"] and mat["object"] == p["object"]
            and mat["original_adoption"] == pins["Root_adoption"] and mat["original_receipt"] == pins["receipt"]
            and mat["transport_receipt"] == pins["transport"] and mat["physical_receipt"] == pins["physical"]
            and mat["payload_commit"] == ph["commit"] and mat["payload_path"] == ph["path"]
            and type(mat["transport_run"]) is int and mat["transport_run"] == policy["physical"]["transport_run"]
            and type(mat["transport_job"]) is int and mat["transport_job"] == policy["physical"]["transport_job"]
            and mat["transport_head"] == policy["physical"]["transport_head"]
            and all(type(mat[k]) is int and mat[k] == 0 for k in (
                "original_proof_replays", "new_theorems", "source_entries", "original_proof_log_endpoint_recalls")),
            "Root physical materialization joins differ")
    D434_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_D434_FULL_PASS_COPY", "module": p["module"], "source": p["source"],
            "object": p["object"], "imports": p["imports"], "policy": D434_COPY_POLICY_PIN,
            "original_evidence": dict(pins), "original_native_run": o["run_id"], "original_native_head": o["head"],
            "original_native_invocations": 1, "original_pre_entry_source_invocations": 0,
            "original_separate_official_checker": True, "retained_transport": p["transport"],
            "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
            "new_official_checker_credit": False, "no_compile": True, "no_replay": True}

def validate_legacy_copy_catalog():
    if (PROVIDERS["schema"] != "ORIGINAL196_LITERAL_INITIALIZATION_FOUR_COPY_CATALOG_V1"
            or PROVIDERS["count"] != 4 or PROVIDERS["accepted_pairs"] != PROVIDER_SPECS
            or PROVIDERS["compiled_proof_providers"] != [] or PROVIDERS["native_inline_providers"] != []
            or PROVIDERS["donors"] != [] or PROVIDERS["authorities"] != COPY_AUTHORITIES
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS]
            or PROVIDERS["required_union"] != 4 or PROVIDERS["unused_providers"] != 0
            or [p["canonical_provider_index"] for p in PROVIDER_SPECS] != [1, 2, 3, 5]):
        raise RuntimeError("Only the four literal canonical indices1,2,3,5 may be copied")
    registry, _ = pinned_json(COPY_AUTHORITIES["providers528"], "Original Foundation/Defs Git routes")
    receipt, _ = pinned_json(COPY_AUTHORITIES["retiming628"], "Original Foundation/Defs and runtime receipt")
    descriptor, _ = pinned_json(COPY_AUTHORITIES["foundation_carrier_descriptor"], "Retained Foundation zlib descriptor")
    authority, _ = pinned_json(COPY_AUTHORITIES["foundation_original_authority"], "Retained original77 copy authority")
    canonical, _ = pinned_json(COPY_AUTHORITIES["current_provider_catalog"], "Exact current9074621 qualification")
    cache, _ = pinned_json(COPY_AUTHORITIES["original_guard6_cache"], "Original Guard6 restored-object qualification")
    portability, _ = pinned_json(COPY_AUTHORITIES["later_object_portability"], "Root exact six-object binary portability")
    if (receipt["status"] != "strict compile, same-object replay, imported type and axiom audit passed"
            or receipt["original_verified_checkpoint"] != "8ce9f686d30d0af455a120af59f16ee839d58f9a"
            or receipt["lean"] != COPY_RUNTIME["lean"]
            or receipt["checker_binary_sha256"] != COPY_RUNTIME["checker_sha256"]
            or receipt["checker_supplied_toolchain"] != COPY_RUNTIME["toolchain"]
            or PINNED_RUNTIME["lean_binary_sha256"] != COPY_RUNTIME["compiler_sha256"]
            or PINNED_CHECKER["commit"] != COPY_RUNTIME["checker_revision"]
            or M["standard_object_catalog"] != COPY_RUNTIME["standard_object_catalog"]):
        raise RuntimeError("Original Foundation/Defs runtime compatibility differs")
    if (canonical["schema"] != "P196_ORIGINAL_CORRELATED_PREDECESSOR_CURRENT_PROVIDER_CATALOG_V1"
            or canonical["provider_count"] != 12 or len(canonical["providers"]) != 12
            or PROVIDERS["canonical_provider_records"] != canonical["providers"]
            or len(PROVIDERS["original_first_eight_qualified_receipts"]) != 8
            or cache["schema"] != "P196_ORIGINAL_GUARD6_FRESH_CACHE_V1"
            or cache["copied_dependency_count"] != 17 or len(cache["restored_rows"]) != 17
            or cache["dependency_compiler_invocations"] != 0
            or cache["restored_provider_compiler_invocations"] != 0
            or cache["quarantined_original_proof_recompilations"] != 0
            or cache["historical_registry_or_ledger_writes"] != 0):
        raise RuntimeError("Canonical current qualification or original Guard6 custody differs")
    qualified = {}
    for entry in canonical["original_qualified_receipts"]:
        raw = entry["full_text"].encode()
        checked(raw, entry["identity"], "Complete original current qualification")
        if entry["identity"]["git_blob"] in qualified:
            raise RuntimeError("Duplicate original qualification")
        qualified[entry["identity"]["git_blob"]] = (entry, json.loads(raw))
    if len(qualified) != 4:
        raise RuntimeError("Exactly four complete current qualification overlays are required")
    available = set()
    edges = []
    for selected_index, provider in enumerate(PROVIDER_SPECS, 1):
        index = provider["canonical_provider_index"]
        module = provider["module"]
        current = canonical["providers"][index - 1]
        if (module in available or provider["canonical_provider_index"] != index
                or current["module"] != module or current["source"] != provider["source"]
                or current["object"] != provider["object"] or current["imports"] != provider["imports"]
                or current["status"] != provider["canonical_status"]):
            raise RuntimeError("Exact current canonical source/object/import/status tuple differs")
        for imported in provider["imports"]:
            if imported.startswith("P196."):
                if imported not in available:
                    raise RuntimeError("Copied provider order is not a closed current import DAG")
                edges.append({"module": module, "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external provider import")
        available.add(module)
        if index <= 10:
            matches = [r for r in cache["restored_rows"] if r["module"] == module]
            if (len(matches) != 1 or current["exact_current_evidence"] != matches[0]
                    or current["original_guard6_cache"] != COPY_AUTHORITIES["original_guard6_cache"]):
                raise RuntimeError("Complete original Guard6 restoration row differs")
            restored = matches[0]
            if (restored["status"] != "RESTORED_EXACT_PRIOR_FRESH_OBJECT"
                    or restored["source"] != provider["source"] or restored["object"] != provider["object"]
                    or restored["source_compiler_invocations"] != 0
                    or restored["provider_compiler_invocations"] != 0
                    or restored["member_pins"]["qualified_receipt"] != provider["qualified_receipt"]):
                raise RuntimeError("Original copied qualification or zero-restoration counters differ")
            if index <= 8:
                entry = PROVIDERS["original_first_eight_qualified_receipts"][index - 1]
                if entry["module"] != module or entry["identity"] != provider["qualified_receipt"]:
                    raise RuntimeError("Original isolated-cache receipt order differs")
                raw = entry["full_text"].encode()
                checked(raw, entry["identity"], "Complete original isolated-cache receipt")
                adopted = json.loads(raw)
            else:
                entry, adopted = qualified[provider["qualified_receipt"]["git_blob"]]
                overlay = current["qualification_overlay"]
                if (entry["identity"] != provider["qualified_receipt"]
                        or overlay["identity"] != entry["identity"] or overlay["full_text"] != entry["full_text"]
                        or overlay["separate_official_object_checker"] is not False):
                    raise RuntimeError("Complete Numeric/Lists legacy qualification differs")
            original = adopted["original"]
            if (adopted["module"] != module or adopted["source"] != provider["source"]
                    or adopted["status"] != "PASS" or adopted["usable_fresh_object"] is not True
                    or original["module"] != module or original["source"] != provider["source"]
                    or original["candidate_object"] != provider["object"]
                    or original["status"] != "PASS" or original["exit_code"] != 0
                    or original["adoptable_object"] is not True
                    or adopted["historical_object_reused"] is not False
                    or adopted["historical_registry_or_ledger_writes"] != 0):
                raise RuntimeError("Original qualified cache/source result differs")
            expected_counters = (0, 0, 1) if index <= 8 else (1, 1, 0)
            if (original["original_invocations"], original["new_guard_source_compiler_invocations"],
                    original["dependency_cache_compiler_invocations"]) != expected_counters:
                raise RuntimeError("Historical source-versus-cache invocation qualification differs")
            if index >= 8:
                audit = adopted["imported_type_audit"]
                if (audit["status"] != "PASS" or audit["exit_code"] != 0
                        or audit["accepted_provider_source_invocations"] != 0
                        or audit["original_subject_proof_recompilations"] != 0
                        or audit["separate_official_object_checker"] is not False):
                    raise RuntimeError("Original imported types or legacy checker qualification differs")
        elif index == 11:
            entry, adopted = qualified[provider["qualified_receipt"]["git_blob"]]
            overlay = current["qualification_overlay"]
            if (entry["identity"] != provider["qualified_receipt"]
                    or overlay["identity"] != entry["identity"] or overlay["full_text"] != entry["full_text"]
                    or overlay["original_type_failure_preserved"] is not True
                    or overlay["separate_official_object_checker"] is not False
                    or current["exact_current_evidence"] != adopted
                    or adopted != cache["quarantined_object_qualification"]
                    or current["original_guard6_cache"] != COPY_AUTHORITIES["original_guard6_cache"]
                    or adopted["module"] != module or adopted["source"] != provider["source"]
                    or adopted["object"] != provider["object"] or adopted["status"] != "PASS"
                    or adopted["ready"] is not True or adopted["origin"] != "ORIGINAL_GUARD5_SAME_OBJECT"
                    or adopted["historical_qualification_overwritten"] is not False
                    or any(adopted[k] != 0 for k in ("original_endpoint_requests", "original_proof_recompilations",
                           "proof_source_compiler_invocations", "provider_source_compiler_invocations"))):
                raise RuntimeError("Exact same-object FiniteNFA correction qualification differs")
            historical = adopted["original_qualified_receipt"]
            original = historical["original"]
            corrected = adopted["corrected_imported_type_audit"]
            if (historical["status"] != "IMPORT_TYPE_AUDIT_REJECTED"
                    or historical["usable_fresh_object"] is not False
                    or historical["imported_type_audit"]["status"] != "REJECTED"
                    or historical["imported_type_audit"]["exit_code"] != 1
                    or historical["imported_type_audit"]["separate_official_object_checker"] is not False
                    or original["status"] != "PASS" or original["exit_code"] != 0
                    or original["candidate_object"] != provider["object"] or original["source"] != provider["source"]
                    or original["original_invocations"] != 1 or original["new_guard_source_compiler_invocations"] != 1
                    or original["dependency_cache_compiler_invocations"] != 0
                    or corrected["status"] != "PASS" or corrected["exit_code"] != 0
                    or corrected["public_type_count"] != 27
                    or corrected["source"]["git_blob"] != "16f7c74f234c0d12e58848006ecef05d0499733d"
                    or corrected["accepted_provider_source_invocations"] != 0
                    or corrected["original_subject_proof_recompilations"] != 0
                    or corrected["separate_official_object_checker"] is not False):
                raise RuntimeError("FiniteNFA original failure and corrected type audit must both remain literal")
        else:
            entry, adopted = qualified[provider["qualified_receipt"]["git_blob"]]
            original = adopted["original"]
            audit = adopted["imported_type_audit"]
            if (current["original_qualified_receipt"] != entry or entry["identity"] != provider["qualified_receipt"]
                    or current["separate_official_object_checker"] is not False
                    or adopted["module"] != module or adopted["source"] != provider["source"]
                    or adopted["status"] != "PASS" or adopted["usable_fresh_object"] is not True
                    or original["module"] != module or original["source"] != provider["source"]
                    or original["candidate_object"] != provider["object"]
                    or original["status"] != "PASS" or original["exit_code"] != 0
                    or original["original_invocations"] != 1 or original["new_guard_source_compiler_invocations"] != 1
                    or original["dependency_cache_compiler_invocations"] != 0
                    or original["adoptable_object"] is not True
                    or audit["status"] != "PASS" or audit["exit_code"] != 0 or audit["public_type_count"] != 24
                    or audit["accepted_provider_source_invocations"] != 0
                    or audit["original_subject_proof_recompilations"] != 0
                    or audit["separate_official_object_checker"] is not False):
                raise RuntimeError("Original Guard8 Recognizer qualification differs")
        transport = provider["transport"]
        if transport["kind"] == "RAW_GIT":
            if transport != {"kind": "RAW_GIT", "payload": provider["object"]}:
                raise RuntimeError("Exact current raw Git transport differs")
        elif transport["kind"] != "BOUNDED_ZLIB_GIT" or module != "P196.Foundations.LychrelDigitSums":
            raise RuntimeError("Unreviewed copied-object transport")
    if len(available) != 4 or len(edges) != 3 or PROVIDERS["project_edges"] != edges:
        raise RuntimeError("Exact four-provider topology differs")
    if (portability["schema"] != "ROOT361_CURRENT_OBSERVER_BINARY_PORTABILITY_V1"
            or portability["status"] != "SIX_EXACT_ORIGINAL_OBJECTS_FULL_BINARY_READBACK_VERIFIED"
            or portability["attachment_commit"] != "bce97e6c9a7d888d32c918ff2c9f9e7cbe4c6379"
            or portability["total_raw_bytes"] != 3303552 or len(portability["rows"]) != 6
            or portability["native_processes"] != 0 or portability["source_rebuilds"] != 0
            or portability["proof_replays"] != 0):
        raise RuntimeError("Original six-object portability custody differs")
    for provider, row in zip(PROVIDER_SPECS[6:], portability["rows"]):
        if (row["module"] != provider["module"] or row["expected"] != provider["object"]
                or row["actual"] != provider["object"] or row["full_exact"] is not True
                or row["ref"] != portability["attachment_commit"]
                or row["path"] != "research/checkpoints/ffba-left-tail-verified52/original-current-observer-provider-objects01/objects/"
                                  + provider["module"].replace(".", "/") + ".olean"):
            raise RuntimeError("Original attached binary identity differs from the canonical provider")
    foundation, definitions = PROVIDER_SPECS[:2]
    transport = foundation["transport"]
    if (transport["descriptor"] != COPY_AUTHORITIES["foundation_carrier_descriptor"]
            or transport["maximum_decoded_bytes"] != foundation["object"]["bytes"] + 1
            or descriptor["schema"] != "p196-exact-zlib-object-carrier-v1"
            or descriptor["algorithm"] != "zlib" or descriptor["object"] != foundation["object"]
            or descriptor["compressed"] != transport["payload"]
            or descriptor["byte_verification"] != "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"
            or authority["status"] != "ACTUAL_COMPLETE_ORIGINAL37_PARTITION_ADOPTED"
            or len(authority["providers"]) != 77):
        raise RuntimeError("Retained bounded Foundation transport authority differs")
    for provider in (foundation, definitions):
        module = provider["module"]
        if (registry[module]["source"] != provider["source"] or registry[module]["object"] != provider["object"]
                or registry[module]["imports"] != provider["imports"]
                or receipt["dependencies"][module]["source_sha256"] != provider["source"]["sha256"]
                or receipt["dependencies"][module]["object_sha256"] != provider["object"]["sha256"]):
            raise RuntimeError("Original Foundation/Defs accepted identity differs")
        matches = [r for r in authority["providers"] if r["module"] == module]
        if len(matches) != 1:
            raise RuntimeError("Missing unique retained original copy authority")
        row = matches[0]
        carrier = row["retained_carrier"]
        if (row["status"] != "RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"
                or row["source"] != provider["source"] or row["object"] != provider["object"]
                or row["imports"] != provider["imports"]
                or carrier["source"] != provider["source"] or carrier["object"] != provider["object"]
                or carrier["module"] != provider["module"] or carrier["imports"] != provider["imports"]
                or carrier["route"] != provider["transport"]["kind"]
                or carrier["payload"] != provider["transport"]["payload"]
                or row["source_compiler_invocations"] != 0 or row["provider_compiler_invocations"] != 0):
            raise RuntimeError("Retained original source/object/carrier identity differs")
    foundation_row = next(r for r in authority["providers"] if r["module"] == foundation["module"])
    if foundation_row["retained_carrier"]["carrier_descriptor"] != transport["descriptor"]:
        raise RuntimeError("Foundation descriptor pin differs from complete original authority")
    return available

def hydrate_providers():
    validate_legacy_copy_catalog()
    restoration = []
    for provider in PROVIDER_SPECS:
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], provider["module"] + " copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], provider["module"] + " retained object payload")
        if transport["kind"] == "BOUNDED_ZLIB_GIT":
            decoder = zlib.decompressobj()
            obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
            if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail):
                raise RuntimeError("Foundation compressed stream is truncated, oversized or has trailing data")
        elif transport["kind"] == "RAW_GIT":
            obj = payload
        else:
            raise RuntimeError("Unreviewed copied-object transport")
        checked(obj, provider["object"], provider["module"] + " exact original object")
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_CURRENT9074621_QUALIFIED_COPY",
             "canonical_authority": COPY_AUTHORITIES["current_provider_catalog"],
             "canonical_provider_index": provider["canonical_provider_index"],
             "complete_original_qualification": PROVIDERS["canonical_provider_records"][provider["canonical_provider_index"] - 1],
             "original_guard6_cache": COPY_AUTHORITIES["original_guard6_cache"],
             "qualified_receipt": provider["qualified_receipt"],
             "later_six_portability": COPY_AUTHORITIES["later_object_portability"] if provider["canonical_provider_index"] >= 7 else None,
             "retained_transport": transport, "new_official_checker_credit": False,
             "no_compile": True, "no_replay": True}))
    if len(PROVIDER_PINS) != 4 or len(INITIAL_PROVIDER_MODULES) != 4:
        raise RuntimeError("Exact four canonical accepted providers are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "ORIGINAL196_LITERAL_INITIALIZATION_FOUR_CONTEXT_V1",
        "accepted": 4, "owned_actual_PASS": 0, "native_inline_only": 0, "installed": restoration,
        "original_authorities": COPY_AUTHORITIES, "archive_donor_downloads": 0,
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
            if canonical or expected in target["imported_type_check_names"]:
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
    target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120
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


def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def same(a, b):
        return json.dumps(a, sort_keys=True, separators=(",", ":")) == json.dumps(b, sort_keys=True, separators=(",", ":"))
    def require(value, message):
        if not value:
            raise RuntimeError("Literal TWO held-zero continuation: " + message)
    policy = ZERO_ENTRY_POLICY
    require(same(policy, EXPECTED_ZERO_ENTRY_POLICY) and same(policy, M["zero_entry_continuation_policy"]),
            "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
                         "original_provider_catalog", "terminal_summary", "terminal_metadata", "adoption",
                         "original_creation_custody_1", "original_binding_1",
                         "original_creation_custody_2", "original_binding_2", "original_raw_admission",
                         "attempted_raw_admission_parsed", "original_endpoint"}, "original evidence input set changed")
    values, raw_values = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, name)
        elif name == "original_raw_admission":
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, name)
                RECEIPT_CACHE[pin["git_blob"]] = (None, raw)
            _, raw = RECEIPT_CACHE[pin["git_blob"]]
            checked(raw, pin, name)
        else:
            value, raw = pinned_json(pin, "Literal TWO original zero-entry " + name)
            values[name] = value
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".txt" if name == "original_raw_admission" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    old_run, old_job, old_head = "53236064240", 164860252088, "6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906"
    source_ids = ("6c50ae21375785baf7a50bb111901d632795f878", "72f84996bd55006839ad1d316733b646d7b154b0")
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and tuple(TARGET_SOURCES) == source_ids and tuple(CONTINUED_SOURCES) == source_ids
            and len(TARGETS) == len(TARGET_SPECS) == len(policy["source_contracts"]) == 2,
            "exact original and current cohort changed")
    require(policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0
            and policy["original_terminal_statuses"] == ["UNENTERED_INFRASTRUCTURE_STOP", "UNENTERED_BLOCKED"]
            and policy["original_admission_accepted"] is False
            and policy["fresh_target_indices"] == [] and policy["continued_target_indices"] == [1, 2],
            "zero-entry status, source count, or no-replay policy changed")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, adoption = values["terminal_metadata"], values["adoption"]
    attempted = values["attempted_raw_admission_parsed"]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and same(original["controller_identity"], pins["original_controller"])
            and same(original["source_catalog"], pins["original_source_catalog"])
            and same(original["provider_catalog"], pins["original_provider_catalog"])
            and same(original["runtime"], PINNED_RUNTIME) and same(original["checker"], PINNED_CHECKER)
            and same(original["limits"], PINNED_LIMITS)
            and same(original["standard_object_catalog"], M["standard_object_catalog"])
            and original["workflow_path"] == policy["original_workflow_path"]
            and original["workflow_job_name"] == policy["original_job_name"]
            and original["owner_anchor"] == policy["original_owner_anchor"] == OWNER_ANCHOR
            and original["claim_marker"] == policy["original_claim_marker"]
            and len(old_catalog["sources"]) == 2 and old_catalog["source_count"] == 2,
            "original frozen source and runtime boundary changed")
    require(same(PROVIDERS, old_providers) and same(M["provider_catalog"], pins["original_provider_catalog"])
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and PROVIDERS["count"] == 4 and len(PROVIDERS["accepted_pairs"]) == 4
            and PROVIDERS["compiled_proof_providers"] == []
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and same(M["source_catalog"], policy["current_source_catalog"])
            and CATALOG["copied_context_count"] == 4 and CATALOG["actual_selected_required_union"] == 4
            and CATALOG["retained_unused_providers"] == 0 and CATALOG["audit_vector"] == [4, 3]
            and same(CATALOG["selected_target_dependencies"], policy["current_same_run_edges"])
            and len(policy["current_same_run_edges"]) == 1
            and policy["current_same_run_edges"][0]["consumer_index"] == 2
            and policy["current_same_run_edges"][0]["provider_index"] == 1
            and policy["current_same_run_edges"][0]["source"]["git_blob"] == source_ids[0]
            and policy["current_same_run_edges"][0]["required_status"] == "REQUIRE_FULL_PASS",
            "literal four copied providers or current source scope changed")
    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    require(set(policy["original_entry_invariant_functions"]) == {
        "main", "run_cohort", "check_target", "reserve_original", "record_unentered", "finish_unentered",
        "await_root_bindings"}, "original control-flow witness set changed")
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "original function span changed")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original source-entry control " + name)
        require(fragment.startswith(("def " + name + "(").encode()), "original function name changed")
    text = raw_controller.decode("utf-8")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
            and text.count("        run_cohort(lean, checker, env)\n") == 1
            and text.count("        await_root_bindings()\n") == 1
            and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n"),
            "original synchronous entry order changed")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    require(run["id"] == int(old_run) and type(run["id"]) is int and run["run_attempt"] == 1
            and run["head_sha"] == old_head and run["head_branch"] == BRANCH and run["event"] == "push"
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
            and jobs["total_count"] == len(jobs["jobs"]) == 1,
            "completed original run metadata changed")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
            and job["name"] == policy["original_job_name"] and job["status"] == "completed"
            and job["conclusion"] == "failure" and artifacts["total_count"] == len(artifacts["artifacts"]) == 4
            and all(a["workflow_run"]["id"] == int(old_run) and a["workflow_run"]["head_sha"] == old_head
                    and "-target001-" not in a["name"] and "-target002-" not in a["name"] for a in artifacts["artifacts"]),
            "completed original job or no-target-artifact boundary changed")
    capture = values["original_endpoint"]
    require(capture.get("isError") is False and isinstance(capture.get("structuredContent"), dict)
            and isinstance(capture["structuredContent"].get("content"), str), "original collected log capture changed")
    log = capture["structuredContent"]["content"]
    open_frames, complete = {}, {}
    for line in log.splitlines():
        match = re.search(r"FFBA_EVIDENCE_(FRAME|CHUNK|END) (\{.*\})\s*$", line)
        if match is None:
            continue
        kind, record = match.group(1), json.loads(match.group(2))
        label = record["label"]
        if kind == "FRAME":
            require(label not in open_frames and label not in complete and record["status"] == "BEGIN"
                    and record["exact"] is True and record["redactions"] == 0 and record["encoding"] == "base64"
                    and same(record["original"], record["published"]), "nonexact original evidence frame")
            open_frames[label] = (record, bytearray())
        else:
            require(label in open_frames, "unknown original evidence frame")
            descriptor, payload = open_frames[label]
            if kind == "CHUNK":
                require(type(record["offset"]) is int and record["offset"] == len(payload),
                        "original evidence chunk offset changed")
                payload.extend(base64.b64decode(record["base64"], validate=True))
            else:
                checked(bytes(payload), descriptor["published"], "Original complete frame " + label)
                checked(bytes(payload), record["published"], "Original final frame " + label)
                complete[label] = bytes(payload)
                del open_frames[label]
    require(not open_frames and len(complete) == 9
            and "cohort/final-summary.json" in complete
            and complete["cohort/final-summary.json"] == raw_values["terminal_summary"]
            and all(not label.startswith("source-entry/") and not label.startswith("target001") and not label.startswith("target002") for label in complete)
            and "FFBA_ORIGINAL_TARGET_OUTCOME " not in log and "FFBA_ROOT_BINDINGS_VALIDATED " not in log,
            "original final-summary transport or zero-entry boundary changed")
    require(summary["run_id"] == old_run and summary["head"] == old_head and summary["status"] == "INCOMPLETE"
            and summary["exception_stage"] == "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
            and summary["exception"]["type"] == "RuntimeError"
            and summary["exception"]["message"] == policy["original_admission_failure"]
            and summary["root_bindings"] == {} and summary["accepted_provider_compiles"] == 0
            and summary["accepted_provider_replays"] == 0 and summary["verified_public_theorem_audits"] == 0
            and len(summary["targets"]) == 2, "original terminal zero-entry result changed")
    require(type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job and adoption["head"] == old_head
            and adoption["native_invocations"] == 0 and adoption["source_claims_created"] == 2
            and adoption["root_bindings_accepted_by_runner"] == 0
            and adoption["source_entry_frames"] == adoption["target_outcome_frames"] == 0
            and adoption["accepted_provider_compiles"] == adoption["accepted_provider_replays"] == 0
            and adoption["original_source_code_changed"] is False and adoption["original_claims_remain_held"] is True
            and adoption["continuation_authority"] is False
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["endpoint"], pins["original_endpoint"])
            and same(adoption["terminal_metadata"], pins["terminal_metadata"])
            and same(adoption["original_raw_admission"], pins["original_raw_admission"])
            and adoption["exception_stage"] == summary["exception_stage"]
            and same(adoption["exception"], summary["exception"]) and len(adoption["targets"]) == 2,
            "Root original zero-entry adoption changed")
    raw_admission = raw_values["original_raw_admission"].decode("utf-8")
    begin = "<!-- FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1 -->"
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end), "original admission delimiters changed")
    inner = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require(same(json.loads(inner), attempted)
            and set(attempted) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and attempted["schema"] == "FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1"
            and attempted["repository"] == REPO and type(attempted["run_id"]) is str
            and attempted["run_id"] == old_run and type(attempted["run_attempt"]) is int
            and attempted["run_attempt"] == 1 and attempted["head"] == old_head
            and same(attempted["manifest"], pins["original_manifest"])
            and isinstance(attempted["entries"], list)
            and [entry["source_git_blob"] for entry in attempted["entries"]] == list(source_ids)
            and 'if len(ids) > 1 or len(ids) != len(set(ids))' in text,
            "exact rejected historical two-success admission changed")
    validated = {}
    for index, (source_id, contract, target, old_target) in enumerate(zip(
            source_ids, policy["source_contracts"], TARGETS, old_catalog["sources"]), 1):
        binding_name, custody_name = contract["original_binding_pin"], contract["original_creation_custody_pin"]
        require(binding_name == "original_binding_" + str(index)
                and custody_name == "original_creation_custody_" + str(index), "original per-source pin names changed")
        binding, custody = values[binding_name], values[custody_name]
        row, adopted = summary["targets"][index - 1], adoption["targets"][index - 1]
        require(contract["source"]["git_blob"] == source_id and same(contract["source"], target["source"])
                and same(target["source"], old_target["source_identity"])
                and target["module"] == old_target["module"] == contract["module"]
                and target["source_utf8"] == old_target["full_source_utf8"]
                and target["imports"] == old_target["imports"]
                and target["audits"] == old_target["exact_ordered_audit_names"] == contract["ordered_audits"]
                and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
                and target["verification_scope"] == old_target["verification_scope"]
                and target["proof_claim"] == old_target["proof_claim"]
                and same(target["predecessor"], old_target["predecessor"])
                and same(target["source_review"], old_target["source_review"])
                and target["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                and target["native_entries_at_preparation"] == 0
                and contract["original_target_index"] == contract["current_target_index"] == index,
                "the unchanged source, public scope, or original proof review changed")
        checked(target["source_utf8"].encode(), contract["source"], "Unchanged literal source")
        require(row["module"] == target["module"] and same(row["source"], target["source"])
                and row["status"] == contract["original_status"] == policy["original_terminal_statuses"][index - 1] and row["verification_status"] is None
                and type(row["invocations"]) is int and row["invocations"] == 0
                and row["original_entry"] is None and row["blocked_by"] == contract["original_blocked_by"]
                and same(row, contract["original_summary_row"])
                and same(adopted, contract["original_adoption_record"])
                and adopted["status"] == row["status"] and adopted["invocations"] == 0
                and adopted["original_entry"] is None
                and same(adopted["source"], row["source"]) and adopted["module"] == row["module"]
                and adopted["original_create_commit"] == contract["original_binding_commit"]
                and adopted["original_global_binding_path"] == contract["original_global_path"]
                and same(adopted["original_binding_identity"], pins[binding_name])
                and same(adopted["full_creation_custody"], pins[custody_name]),
                "zero-entry source row changed")
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        readback = custody["full_file_readback"]
        require(custody["tool"] == "mcp__codex_apps__github_create_file" and custody["source_git_blob"] == source_id
                and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
                and args["repository_full_name"] == REPO and args["branch"] == BRANCH
                and args["path"] == contract["original_global_path"]
                and args["content"] == contract["original_binding_full_utf8"] == raw_values[binding_name].decode("utf-8")
                and same(custody["binding"], binding) and same(custody["binding_identity"], pins[binding_name])
                and same(contract["original_binding_identity"], pins[binding_name]),
                "supported original create-only arguments or full binding bytes changed")
        require(response.get("isError") is False and set(response["structuredContent"]) == {"commit_sha"}
                and response["structuredContent"]["commit_sha"] == contract["original_binding_commit"] == commit["sha"]
                and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == contract["original_binding_parent"]
                and custody["absence_head"] == contract["original_binding_parent"]
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == contract["original_global_path"]
                and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == pins[binding_name]["git_blob"]
                and readback.get("isError") is False and readback["structuredContent"]["content"] == args["content"]
                and readback["structuredContent"]["sha"] == pins[binding_name]["git_blob"]
                and custody["full_commit_response"].get("isError") is False
                and same(json.loads(custody["full_commit_response"]["structuredContent"]["content"]), commit),
                "supported original success, single-added commit or complete readback changed")
        require(binding["schema"] == policy["original_binding_schema"] and type(binding["run_id"]) is str
                and binding["run_id"] == old_run and type(binding["run_attempt"]) is int and binding["run_attempt"] == 1
                and binding["head"] == old_head and binding["job_id"] == old_job
                and binding["workflow_id"] == policy["original_workflow_id"]
                and binding["workflow_path"] == policy["original_workflow_path"]
                and same(binding["manifest"], pins["original_manifest"])
                and same(binding["controller"], pins["original_controller"])
                and same(binding["source_catalog"], pins["original_source_catalog"])
                and same(binding["provider_catalog"], pins["original_provider_catalog"])
                and same(binding["source"], target["source"]) and binding["module"] == target["module"]
                and binding["ordered_audits"] == target["audits"]
                and binding["global_entry_path"] == contract["original_global_path"]
                and binding["probe_artifact"] == policy["original_probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
                and binding["initial_context_artifact"] == policy["original_context_artifact"] == summary["initial_context_carrier"]["artifact_id"],
                "original run/source/probe binding changed")
        entry = attempted["entries"][index - 1]
        require(set(entry) == {"source_git_blob", "tool", "request", "response_disposition", "response"}
                and entry["source_git_blob"] == source_id and entry["tool"] == custody["tool"]
                and same(entry["request"], {"repository_full_name": REPO, "branch": BRANCH,
                    "path": contract["original_global_path"], "content_identity": pins[binding_name],
                    "sha_argument_supplied": False})
                and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
                and same(entry["response"], response["structuredContent"]),
                "the matching original success entry changed")
        current_plan = direct_dependency_plan(target)
        require(same(current_plan, contract["current_dependency_plan"])
                and same(current_plan, binding["direct_project_dependency_plan"])
                and len(current_plan) == 1, "literal original direct dependency plan changed")
        if index == 1:
            require(current_plan[0]["kind"] == "COPIED_EXACT_PROVIDER"
                    and current_plan[0]["module"] == "P196.Agent107FoldedTransducer.Agent107TransducerOutput",
                    "original accepted Output prerequisite changed")
        else:
            parent = current_plan[0]
            require(parent["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
                    and parent["module"] == TARGETS[0]["module"] and same(parent["source"], TARGETS[0]["source"])
                    and parent["target_index"] == 1 and parent["ordered_audits"] == TARGETS[0]["audits"]
                    and parent["required_status"] == "REQUIRE_FULL_PASS"
                    and parent["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
                    "same-run prerequisite must pass before child local entry")
        authority = {
            "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
            "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
            "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": pins[binding_name], "original_binding_commit": contract["original_binding_commit"],
            "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
            "original_single_added_file_commit": {
                "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins[custody_name],
                "original_create_file_success_container": pins[custody_name]},
            "original_owner_admission": {"status": "ATTEMPTED_RAW_BLOCK_NOT_ACCEPTED_BY_ORIGINAL_RUN",
                                         "parsed_raw_block": attempted, "failure": policy["original_admission_failure"]},
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_ORIGINAL_AWAIT_BINDINGS_FAILURE_PRECEDES_SOLE_RUN_COHORT_CALL",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False}
        require(len(authority) == 25, "continuation authority shape changed")
        validated[source_id] = authority
    require(set(validated) == set(source_ids), "complete two-source authority map changed")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated
def current_entry_path(target):
    source = target["source"]["git_blob"]
    prefix = CONTINUATION_PREFIX if source in CONTINUED_SOURCES else GLOBAL_ENTRY_PREFIX
    return prefix + "/" + source + ".json"


def read_original_zero_entry_authority(target):
    source = target["source"]["git_blob"]
    authority = validate_zero_entry_evidence()[source]
    path = authority["original_binding_path"]
    content = api("/contents/" + path + "?ref=main", timeout=15)
    if (content.get("type") != "file" or content.get("path") != path
            or content.get("encoding") != "base64"
            or content.get("sha") != authority["original_binding_identity"]["git_blob"]
            or content.get("size") != authority["original_binding_identity"]["bytes"]):
        raise RuntimeError("The preserved original source-binding file is missing or changed")
    raw = base64.b64decode(re.sub(r"\s+", "", content["content"]), validate=True)
    checked(raw, authority["original_binding_identity"], "Live preserved original source binding")
    if json.loads(raw) != authority["original_binding"]:
        raise RuntimeError("The original run authority was rewritten")
    return authority


def assert_continuation_paths_absent():
    for target in TARGETS:
        path = current_entry_path(target)
        try:
            api("/contents/" + path + "?ref=main", timeout=15)
        except urllib.error.HTTPError as exc:
            if exc.code == 404 and NETWORK_BLOCKED is None:
                continue
            raise
        raise RuntimeError("A globally fixed first-entry claim already exists; no overwrite or recursive continuation")
    SUMMARY["continuation_paths_absent_before_probe"] = list(CONTINUED_SOURCES)
    SUMMARY["current_claim_paths_absent_before_probe"] = [current_entry_path(t) for t in TARGETS]


def revalidate_continuation_before_process(target, record, label, stage):
    global HTTP_METADATA_DEADLINE
    if target["source"]["git_blob"] not in CONTINUED_SOURCES:
        return
    if stage not in ("compile", "official_checker", "imported_audit"):
        raise RuntimeError("Unplanned target native stage")
    if label in CREATED_PROCESSES:
        raise RuntimeError("A target native stage was already created")
    if STOP_SIGNAL is not None:
        raise RuntimeError("Stop signal prevents a target process")
    network_allowed()
    prior_deadline = HTTP_METADATA_DEADLINE
    guard_deadline = time.monotonic() + ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"]
    if prior_deadline is not None:
        guard_deadline = min(guard_deadline, prior_deadline)
    HTTP_METADATA_DEADLINE = guard_deadline
    try:
        live_claim()
        original = read_original_zero_entry_authority(target)
        current = read_root_binding(target)
    finally:
        HTTP_METADATA_DEADLINE = prior_deadline
    if time.monotonic() >= guard_deadline:
        raise RuntimeError("Finite continuation authority revalidation budget exhausted")
    entry = record["original_entry"]
    source = target["source"]["git_blob"]
    local = EVIDENCE / "local_source_entries" / (source + ".json")
    if (not local.is_file() or local.is_symlink() or json.loads(local.read_bytes()) != entry
            or entry["schema"] != ZERO_ENTRY_POLICY["continuation_entry_schema"]
            or entry["readback_schema"] != current["schema"]
            or entry["original_run_authority"] != original
            or entry["source_invocations"] != 0 or entry["original_run_source_invocations"] != 0
            or entry["maximum_total_selected_source_native_entries"] != 1
            or entry["recursive_continuation"] is not False):
        raise RuntimeError("Exclusive local continuation intent or original zero-entry authority differs")
    for key in ("commit", "binding_path", "binding_identity", "binding", "creation_authority", "original_run_authority"):
        if entry[key] != current[key]:
            raise RuntimeError("A continuation authority changed immediately before native entry")
    check_file(module_path(target["module"], ".lean"), target["source"], "Exact continued source")
    assert_provider_integrity()
    runtime = assert_runtime_integrity()
    direct = direct_dependency_plan(target)
    resolved = resolve_direct_dependencies(target)
    if (direct != current["binding"]["direct_project_dependency_plan"]
            or direct != original["current_dependency_plan"]
            or resolved != entry["resolved_project_providers_before_entry"]):
        raise RuntimeError("Current selected-parent plan, original authority or resolved objects differ")
    if stage == "compile":
        if record["invocations"] != 0 or record["stages"]:
            raise RuntimeError("The adopted first compiler entry was already used")
        require_entry_budget()
    else:
        compiled = record["stages"].get("compile", {})
        if (record["invocations"] != 1 or compiled.get("exit_code") != 0 or compiled.get("wall_timeout")
                or not record.get("inline_axiom_audit", {}).get("passed")
                or not record.get("compile_preserved_before_checker")):
            raise RuntimeError("Later native gate requires the same original compiler PASS and durable carrier")
        check_file(module_path(target["module"], ".olean"), record["object"], "Same original emitted object")
        if stage == "imported_audit":
            checked_stage = record["stages"].get("official_checker", {})
            if (checked_stage.get("exit_code") != 0 or checked_stage.get("wall_timeout")
                    or ("replaying " + target["module"]) not in checked_stage.get("stdout", "")):
                raise RuntimeError("Imported audit requires the same object's official checker PASS")
    record.setdefault("continuation_authority_revalidations", {})[stage] = {
        "source": target["source"], "original_binding": original["original_binding_identity"],
        "original_binding_commit": original["original_binding_commit"],
        "zero_entry_adoption": ZERO_ENTRY_POLICY["pins"]["adoption"],
        "continuation_binding": current["binding_identity"], "continuation_commit": current["commit"],
        "runtime": runtime, "providers_unchanged": True, "local_exclusive_intent_unchanged": True,
        "current_run_id": RUN, "current_head": HEAD, "native_stage_label": label,
        "process_not_created_before_this_guard": True}
    write_json(record["record_path"], record)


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
            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX
            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY
            or M["prior_source_current_disposition"] != "TWO_UNCHANGED_LITERAL_INITIALIZATION_HELD_ZERO_ENTRY_CONTINUATIONS"):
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact two-source literal initialization catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact four canonical accepted copied providers")
    if CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 2 or len(TARGET_SPECS) != 2:
        raise RuntimeError("Exactly two unchanged zero-entry literal initialization sources are selected")
    if M["current_snapshots"] != {"original_providers528": COPY_AUTHORITIES["providers528"],
                                   "original_retiming628": COPY_AUTHORITIES["retiming628"]}:
        raise RuntimeError("Exact original196 exclusion authorities differ")
    available = validate_legacy_copy_catalog()
    all_providers = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]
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
        contract = ZERO_ENTRY_POLICY["source_contracts"][index - 1]
        if (CONTINUED_SOURCES != TARGET_SOURCES
                or contract["original_target_index"] != index or contract["current_target_index"] != index
                or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                or target["native_entries_at_preparation"] != 0
                or target["original_zero_entry"]["original_status"] != contract["original_status"]
                or target["original_zero_entry"]["original_native_entries"] != 0
                or target["original_zero_entry"]["original_global_binding"]["identity"] != contract["original_binding_identity"]):
            raise RuntimeError("Exact held source, distinct original status or original binding differs")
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
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != specification["type_checks"]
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
    expected_edges = []
    for consumer_index, target in enumerate(TARGETS, 1):
        for provider_index, parent in enumerate(TARGETS[:consumer_index - 1], 1):
            if parent["module"] in target["imports"]:
                expected_edges.append({"consumer_index": consumer_index, "provider_index": provider_index,
                                       "module": parent["module"], "source": parent["source"],
                                       "required_status": "REQUIRE_FULL_PASS"})
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [4, 3]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact single selected-edge policy or ordered audit vector differs")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    validate_zero_entry_evidence()
    for target in TARGETS:
        read_original_zero_entry_authority(target)
    assert_continuation_paths_absent()
    configure_deadline()
    SUMMARY["continued_source_ids"] = list(CONTINUED_SOURCES)
    SUMMARY["original_global_source_files_preserved"] = True
    SUMMARY["recursive_continuation"] = False
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 2, "inline_audits": 7, "imported_audits": 7,
        "accepted": 4, "owned_PASS": 0, "native_inline_only": 0,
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
    name = "original196-literal-initialization-two-source-current4-continuation01-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_LITERAL_INITIALIZATION_FOUR_COPY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 4, "original_FULL_PASS_providers": 0,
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
    record = {"schema": (ZERO_ENTRY_POLICY["continuation_receipt_schema"] if target["source"]["git_blob"] in CONTINUED_SOURCES
                         else "FFBA_ROOT361_ORIGINAL_TARGET_V1"), "module": target["module"],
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
    continued = target["source"]["git_blob"] in CONTINUED_SOURCES
    record["entry_kind"] = target["entry_kind"]
    record["root_original_binding_exists"] = (target["source"]["git_blob"] in ZERO_ENTRY_AUTHORITIES
                                               if continued else target["source"]["git_blob"] in ROOT_BINDINGS)
    record["root_current_binding_exists"] = target["source"]["git_blob"] in ROOT_BINDINGS
    if continued:
        record["intended_continuation_file"] = current_entry_path(target)
        record["original_zero_entry_adoption"] = ZERO_ENTRY_POLICY["pins"]["adoption"]
        record["original_run_id"] = ZERO_ENTRY_POLICY["original_run_id"]
        record["original_run_source_native_entries"] = 0
        record["maximum_total_selected_source_native_entries"] = 1
        record["recursive_continuation"] = False
    record["intended_source_entry_file"] = GLOBAL_ENTRY_PREFIX + "/" + target["source"]["git_blob"] + ".json"
    record["original_entry"] = reserve_original(target)
    record["source_entry_claim_created"] = True
    record["source_entry_claim_created_by_runner"] = False
    record["source_entry_claim_creation_authority"] = ("ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY"
                                                        if continued else "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT")
    record["root_original_binding_validated"] = True
    record["local_exclusive_intent_created"] = True
    record["status"] = ("FIRST_NATIVE_ENTRY_CONTINUATION_CLAIMED_RESULT_UNCOLLECTED"
                        if continued else "ORIGINAL_ENTRY_CLAIMED_RESULT_UNCOLLECTED")
    write_json(name + ".json", record)
    revalidate_continuation_before_process(target, record, name + "-compile", "compile")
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
        revalidate_continuation_before_process(target, record, name + "-official-checker", "official_checker")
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
            revalidate_continuation_before_process(target, record, name + "-imported-audit", "imported_audit")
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
        if continued:
            PROVIDER_PINS[target["module"]]["origin"].update({
                "entry_schema": ZERO_ENTRY_POLICY["continuation_entry_schema"],
                "original_binding_commit": record["original_entry"]["original_run_authority"]["original_binding_commit"],
                "original_zero_entry_adoption": ZERO_ENTRY_POLICY["pins"]["adoption"]})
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
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/6c50ae21375785baf7a50bb111901d632795f878.json?ref=main"
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/72f84996bd55006839ad1d316733b646d7b154b0.json?ref=main"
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
    source = target["source"]["git_blob"]
    expected = {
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
        "root_create_only_file_required": True, "global_entry_path": current_entry_path(target),
    }
    if source in CONTINUED_SOURCES:
        authority = validate_zero_entry_evidence()[source]
        expected.update({
            "schema": ZERO_ENTRY_POLICY["current_binding_schema"],
            "status": "ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "maximum_total_selected_source_native_entries": 1,
            "original_run_authority": {
                "run_id": ZERO_ENTRY_POLICY["original_run_id"], "run_attempt": 1,
                "head": ZERO_ENTRY_POLICY["original_head"], "job_id": ZERO_ENTRY_POLICY["original_job_id"],
                "binding_path": authority["original_binding_path"],
                "binding_identity": authority["original_binding_identity"],
                "binding_commit": authority["original_binding_commit"],
                "binding_schema": ZERO_ENTRY_POLICY["original_binding_schema"],
                "summary_record": authority["original_summary_record"],
                "evidence": ZERO_ENTRY_POLICY["pins"], "original_native_entries": 0,
                "status": authority["original_summary_row"]["status"]},
            "recursive_continuation": False,
            "original_global_entry_path": authority["original_binding_path"],
            "continuation_entry_path": current_entry_path(target)})
    return expected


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
            or set(block) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "zero_entry_adoption", "entries"}
            or type(block["run_id"]) is not str or type(block["run_attempt"]) is not int
            or not isinstance(block["entries"], list)):
        raise RuntimeError("Root admission must match the exact typed eight-field cohort manifest template")
    if (block.get("schema") != "FFBA_ROOT_LITERAL_INITIALIZATION4_ZERO_ENTRY_CONTINUATION01_ADMISSIONS_V1"
            or block.get("repository") != REPO or block.get("run_id") != RUN
            or block.get("run_attempt") != 1 or block.get("head") != HEAD
            or block.get("manifest") != ident(MANIFEST_PATH.read_bytes())
            or block.get("zero_entry_adoption") != ZERO_ENTRY_POLICY["pins"]["adoption"]):
        raise RuntimeError("Root creation admission belongs to a different original run")
    entries = block.get("entries", [])
    ids = [entry.get("source_git_blob") for entry in entries]
    if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
        raise RuntimeError("Root source-file admission set differs")
    matches = [entry for entry in entries if entry["source_git_blob"] == target["source"]["git_blob"]]
    if not matches and allow_absent:
        return None
    if len(matches) != 1:
        raise RuntimeError("Missing exact Root create-file response")
    entry = matches[0]
    path = current_entry_path(target)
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
    path = current_entry_path(target)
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
        raise RuntimeError("Global first-entry path is not the expected bounded ordinary file")
    raw = base64.b64decode(re.sub(r"\s+", "", content["content"]), validate=True)
    identity = checked(raw, {"bytes": content["size"], "git_blob": content["sha"]}, "Current first-entry binding")
    binding = json.loads(raw)
    if type(binding.get("run_id")) is not str or binding != root_binding_expected(target):
        raise RuntimeError("Current global file is already bound differently; no overwrite or recursive entry")
    authority = root_file_creation_authority(target, identity, allow_absent=allow_absent)
    if authority is None:
        return None
    result = {"commit": authority["commit"], "binding_path": path,
              "binding_identity": identity, "binding": binding,
              "creation_authority": authority, "created_by_this_controller": False,
              "readback_complete": True, "observed_ref": BRANCH}
    if source in CONTINUED_SOURCES:
        result.update(schema="FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_READBACK_V1",
                      original_run_authority=validate_zero_entry_evidence()[source])
    prior = ROOT_BINDINGS.get(source)
    if prior is not None and (prior["commit"] != result["commit"]
                              or prior["binding_identity"] != result["binding_identity"]
                              or prior.get("original_run_authority") != result.get("original_run_authority")):
        raise RuntimeError("An original or current authority changed; no process entry is authorized")
    write_json("root_bindings/" + source + ".json", result)
    return result


def await_root_bindings():
    global HTTP_METADATA_DEADLINE
    if SUMMARY.get("audit_probe", {}).get("status") != "PROBE_PASS_NO_P196_CREDIT":
        raise RuntimeError("Root source-binding wait requires a validated nonproject probe")
    if len(INITIAL_PROVIDER_MODULES) != 4:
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
        raise RuntimeError("No exact current Root first-entry binding exists")
    original = read_original_zero_entry_authority(target) if source in CONTINUED_SOURCES else None
    binding = read_root_binding(target)
    resolved = resolve_direct_dependencies(target)
    if original is not None:
        if (binding["original_run_authority"] != original
                or binding["binding"]["direct_project_dependency_plan"] != original["current_dependency_plan"]):
            raise RuntimeError("Current continuation does not preserve the exact original authority and reviewed dependency overlay")
    require_entry_budget()
    path = EVIDENCE / "local_source_entries" / (source + ".json")
    path.parent.mkdir(parents=True, exist_ok=True)
    entry = {**binding, "local_status": "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN",
             "source_invocations": 0, "repository_write_by_runner": False,
             "resolved_project_providers_before_entry": resolved,
             "once_only_claim_remains_held_on_any_failure": True}
    if original is not None:
        entry.update(schema=ZERO_ENTRY_POLICY["continuation_entry_schema"], readback_schema=binding["schema"],
                     original_run_source_invocations=0, maximum_total_selected_source_native_entries=1,
                     recursive_continuation=False)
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
        CONTROL_STAGE = "EXACT_FOUR_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_TWO_UNCHANGED_LITERAL_INITIALIZATION_CONTINUATION_CHECK"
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
