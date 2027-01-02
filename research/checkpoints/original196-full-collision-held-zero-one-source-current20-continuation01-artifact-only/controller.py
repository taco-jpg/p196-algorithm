#!/usr/bin/env python3
"""One unchanged collision source with exact preserved infrastructure-zero custody and twenty copied providers.
INERT_PREPARATION_REQUIRES_DISTINCT_ROOT_CONTROL. Root alone freezes, activates and creates authority.
The consumed bb74, ca2 and f3a sources remain excluded; no accepted provider is rebuilt or replayed.
Only the exact 34 reviewed diagnostic #check lines of the selected repair are permitted.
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
PREFIX = "research/checkpoints/original196-full-collision-held-zero-one-source-current20-continuation01-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original196-full-collision-held-zero-one-source-current20-continuation01-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8211901373
CLAIM_MARKER = "ORIGINAL196_FULL_COLLISION_HELD_ZERO_ONE_SOURCE_CURRENT20_CONTINUATION01_ARTIFACT_ONLY_HOSTED_RESERVED"
TARGET_SOURCES = ("11f662e83c3c16df27b27e6f4b54f593f7ec8532",)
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

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df", "f3a427d6ce67df47a97ba017262a57f2b4ae0703")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_FULL_COLLISION_HELD_ZERO_CONTINUATION01_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_FULL_COLLISION_HELD_ZERO_CONTINUATION01_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0

TARGET_SPECS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.FullDepthTwoCarryCollision",
    "source": {
      "bytes": 166824,
      "sha256": "2708c0af6997e8fa068c1f9d42d9659a647a40cdfaebaea2c9b44c180e9d9202",
      "git_blob": "11f662e83c3c16df27b27e6f4b54f593f7ec8532"
    },
    "imports": [
      "P196.OriginalCountObserver.WeightedPrefixComputation",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection",
      "P196.OriginalCountObserver.FullDepthTwoCountTenObstruction"
    ],
    "audits": [
      "P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts",
      "P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates",
      "P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision",
      "P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor"
    ],
    "type_checks": [],
    "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
    "proof_claim": "Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.",
    "predecessor": {
      "source": {
        "bytes": 119644,
        "sha256": "b9d64df8df683025e34984c065a068a022ca458be4dea35edec9989b081c9703",
        "git_blob": "f3a427d6ce67df47a97ba017262a57f2b4ae0703"
      },
      "receipt": {
        "bytes": 148388,
        "sha256": "3407114cf88d572f5fabe9b6e7dc03bbc2560c4f0f4bc2e5d39504f53ca5b9e4",
        "git_blob": "5825242eeb7eaa4eadfdc0ae128dbb0e57587368"
      },
      "status": "COMPILE_OR_INLINE_AUDIT_REJECTED",
      "invocations": 1,
      "wall_timeout": true,
      "elapsed_seconds": 1200.019295133,
      "exit_code": -9,
      "stdout_identity": {
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
      },
      "stderr_identity": {
        "bytes": 0,
        "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
      },
      "accepted_object": false,
      "proof_site_location": "UNLOCATED_EMPTY_ORIGINAL_STREAMS",
      "original_run": {
        "run_id": "53221508621",
        "job_id": 164813036890,
        "head": "ba178a5e0462593b57ffd8af986d8a1376394d73",
        "run_attempt": 1
      },
      "original_global_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/f3a427d6ce67df47a97ba017262a57f2b4ae0703.json",
      "consumed_current_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/f3a427d6ce67df47a97ba017262a57f2b4ae0703.json",
      "original_binding_identity": {
        "bytes": 11052,
        "sha256": "385a89131a3e1860e3d0416c7df4af292b47424e77c74eb357858ae9ad9da7cf",
        "git_blob": "98e30c9aea328d48c9d8766a75828d82cdf35042"
      },
      "original_creation_commit": "d74fcc4026ec384609827604484afb12252ce453",
      "unchanged_source_reentry": false,
      "prior_consumed_history": {
        "source": {
          "bytes": 92630,
          "sha256": "1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742",
          "git_blob": "bb74ce90df3360b483ac3db167bcdabd4175ba3e"
        },
        "receipt": {
          "bytes": 192435,
          "sha256": "1ded4e10a793a5ac2c1f53cb9662c460542dda23bca3bb69efd667b8e8302fa6",
          "git_blob": "0122fd5253bc5cb6041d81fd6e6b982ec12a3e12"
        },
        "status": "COMPILE_OR_INLINE_AUDIT_REJECTED",
        "invocations": 1,
        "wall_timeout": true,
        "elapsed_seconds": 1200.0291354600001,
        "exit_code": -9,
        "stdout_identity": {
          "bytes": 0,
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
        },
        "stderr_identity": {
          "bytes": 0,
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
          "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
        },
        "accepted_object": false,
        "proof_site_location": "UNLOCATED_EMPTY_ORIGINAL_STREAMS",
        "original_global_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json",
        "consumed_current_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json",
        "unchanged_source_reentry": false,
        "subsequent_consumed_repair": {
          "source": {
            "bytes": 117421,
            "sha256": "18b237c805d79bf3ccd27a47698603fa75a1983e29de06f9f483419e18ac0c19",
            "git_blob": "ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df"
          },
          "receipt": {
            "bytes": 150229,
            "sha256": "91720d6457842b071fd36421198014570bd55ba9802c4a71f355102d7fae1592",
            "git_blob": "e5e7613db09351373f8b88d46df9ba0b1d99c3f6"
          },
          "status": "COMPILE_OR_INLINE_AUDIT_REJECTED",
          "invocations": 1,
          "wall_timeout": true,
          "elapsed_seconds": 1200.037799206,
          "exit_code": -9,
          "stdout_identity": {
            "bytes": 4096,
            "sha256": "3b6bc05e857ef37c799716b34ace43fea8c938b87a1bdee37d9dbd9832cbc3ff",
            "git_blob": "fb7a759034c54f403d498807a24391ffde452539"
          },
          "stderr_identity": {
            "bytes": 0,
            "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "git_blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
          },
          "accepted_object": false,
          "proof_site_location": "MEASURED_ONE_0_16_1740_60_UNSOLVED_FALSE_DISJUNCTION_PARTIAL_4096_BYTE_STREAM",
          "original_global_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df.json",
          "consumed_current_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df.json",
          "unchanged_source_reentry": false
        }
      }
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
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerInput",
    "source": {
      "git_blob": "3d8a1f4a7d7b6c28a82c800b622e1dfec2bbced2",
      "bytes": 6323,
      "sha256": "2f0b66f70930d2a8550bded0ff38ae0749d03e40d9a296d9ab2cc6d3a581d687"
    },
    "object": {
      "bytes": 415656,
      "git_blob": "645a320cfdedfe1fd4b727122841439215fbaa7a",
      "sha256": "a58b2b08e7ba48f2c1a5440ec24a32060e177e64ffb94b0eb1fde539166d798b"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerPath"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 415656,
        "git_blob": "645a320cfdedfe1fd4b727122841439215fbaa7a",
        "sha256": "a58b2b08e7ba48f2c1a5440ec24a32060e177e64ffb94b0eb1fde539166d798b"
      }
    },
    "canonical_provider_index": 4,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 4197,
      "git_blob": "ee85de0d406fa602ff9a4ddf805bfa6bf104f936",
      "sha256": "d3c6819dcc43a85bae8564e03227e87e51868d3b6b10bda35fafdee3d84dbbc5"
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
  },
  {
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerTablesData",
    "source": {
      "git_blob": "a6a89976186fb34f7082d3cf6e5549f718216f6e",
      "bytes": 47385,
      "sha256": "5b8809a97a6257d4eb692b40dd49927afb7483c1f7fcd87a3fbb2dffe3762b35"
    },
    "object": {
      "bytes": 2103728,
      "git_blob": "7b2dc138bda36021346b5bc2236f75ccb672b9f1",
      "sha256": "1b75111632baaf905d54461ee4eae86c5a74b07abc4dfdbf373452a258ddd6c8"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 2103728,
        "git_blob": "7b2dc138bda36021346b5bc2236f75ccb672b9f1",
        "sha256": "1b75111632baaf905d54461ee4eae86c5a74b07abc4dfdbf373452a258ddd6c8"
      }
    },
    "canonical_provider_index": 6,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 2085,
      "git_blob": "6e5af862d1f4e56d39df58715c6e177887862902",
      "sha256": "0f6a306858ef3cb207b7438ac1ba731eac483fbd1fb6a7952fe2b085e35a73a0"
    }
  },
  {
    "module": "P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA",
    "source": {
      "git_blob": "7754304e87fa3d9c6741827abca2c1e10de7c838",
      "bytes": 2794,
      "sha256": "61e9e59e42027e4557a9a5a2d3fffad05320c30865766cd3fca277c27037260a"
    },
    "object": {
      "bytes": 107344,
      "git_blob": "eb5b35027aee50b3e1c285bd969b392d79603970",
      "sha256": "f95815059a1c284bdead6685ab108f0c07eb6d55c01aa54fd0db60f021517d08"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerOutput",
      "P196.Agent107FoldedTransducer.Agent107TransducerTablesData"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 107344,
        "git_blob": "eb5b35027aee50b3e1c285bd969b392d79603970",
        "sha256": "f95815059a1c284bdead6685ab108f0c07eb6d55c01aa54fd0db60f021517d08"
      }
    },
    "canonical_provider_index": 7,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 2687,
      "git_blob": "824715dde3e8fea88fd5685a8cb227bafd137e7f",
      "sha256": "e581d842ebaec051cc5b698b2f9ca834e7fa05cad48ccc6394e1fd7317e05d1a"
    }
  },
  {
    "module": "P196.FoldedDFAMonitor.FinitePrefixCertificate.Core",
    "source": {
      "git_blob": "e2f8778a589af0f6ff302d2490cbb5a00c8d3ade",
      "bytes": 8142,
      "sha256": "b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150"
    },
    "object": {
      "bytes": 280296,
      "git_blob": "991117fb8acf87706cff0ff42e7723cde178c480",
      "sha256": "ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63"
    },
    "imports": [
      "P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 280296,
        "git_blob": "991117fb8acf87706cff0ff42e7723cde178c480",
        "sha256": "ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63"
      }
    },
    "canonical_provider_index": 8,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 6906,
      "git_blob": "ba10f948cd4b50e44cd1cd006d2781bea64f2013",
      "sha256": "6b092bbb5cc85e99836e0071c318d9825f4a782d102a97ffb4962965332edf90"
    }
  },
  {
    "module": "P196.OriginalArithmeticGuard.Numeric",
    "source": {
      "git_blob": "fc28b55eeba930a908f10acdf017c1641eb97929",
      "bytes": 16068,
      "sha256": "500bf1455fc15f64879ea199c5313662287d62ac51b4752935843d9cc4e6d69a"
    },
    "object": {
      "bytes": 1707016,
      "git_blob": "14a29757ad4c914a4e344d8d19abb9880d16544b",
      "sha256": "9c8c23dd6f2f28b261b1c55a5d6490f37f233c1132483700a9f4a766bcb13b12"
    },
    "imports": [
      "P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 1707016,
        "git_blob": "14a29757ad4c914a4e344d8d19abb9880d16544b",
        "sha256": "9c8c23dd6f2f28b261b1c55a5d6490f37f233c1132483700a9f4a766bcb13b12"
      }
    },
    "canonical_provider_index": 9,
    "canonical_status": "EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 7245,
      "git_blob": "c326e97a838def2901e1a0dd794b72895e6764b8",
      "sha256": "172f99e3cdbc47f70127604b2e979bcf48dea92b6f0134430eecbda77d7eb141"
    }
  },
  {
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
    },
    "imports": [
      "P196.OriginalArithmeticGuard.Numeric",
      "P196.Agent107FoldedTransducer.Agent107TransducerInput"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 470864,
        "git_blob": "f764590cf6e6ce840c620a326e0f0ebc9ef6aa7c",
        "sha256": "b5952dc7720e29a897ace5fa6ff14ebe9912c938fafed1e9dcf4c4d371459d10"
      }
    },
    "canonical_provider_index": 10,
    "canonical_status": "EXACT_ORIGINAL_GUARD4_PASS_RESTORED_ORIGINAL_GUARD6",
    "qualified_receipt": {
      "bytes": 6154,
      "git_blob": "7a63aa07858dfeda69b45fb2d5dfbc7c9e436eff",
      "sha256": "be55758166e6bea60c9e6624e2c48a87a87a58b29ab03fc8d8a183152c8a9bac"
    }
  },
  {
    "module": "P196.OriginalForwardImage.FiniteNFA",
    "source": {
      "git_blob": "17176b4bdfd78391adb319c1f1188b84f23479ec",
      "bytes": 7935,
      "sha256": "fb56c4cdfcc1922b932a388e40c9599301e81ec0194d6cb42a851ba8e3322f3e"
    },
    "object": {
      "bytes": 293552,
      "git_blob": "f61e716a7151fae22bf64666023254f5606672d4",
      "sha256": "8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d"
    },
    "imports": [
      "P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 293552,
        "git_blob": "f61e716a7151fae22bf64666023254f5606672d4",
        "sha256": "8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d"
      }
    },
    "canonical_provider_index": 11,
    "canonical_status": "ORIGINAL_GUARD5_SOURCE_PASS_SAME_OBJECT_GUARD6_CORRECTED_IMPORTED_TYPES_PASS",
    "qualified_receipt": {
      "bytes": 8164,
      "sha256": "c0319841948888a009f1849baaa39adf38b5239de2d66cd671af328241a46ed0",
      "git_blob": "3719249ed96bb85169782ec939e2d8b607e8cb1c"
    }
  },
  {
    "module": "P196.OriginalForwardImage.Recognizer",
    "source": {
      "bytes": 10559,
      "sha256": "0ae33208fc15a97436d77adedcc785f73903a7434cba92a0be2d41dbcdc0efcd",
      "git_blob": "fc449d9439d46150ef53831c387c9193625c0b7a"
    },
    "object": {
      "bytes": 444480,
      "git_blob": "2def6d446b163c7b7e7bd3e2821e42cde89f759f",
      "sha256": "44646efd1b8de7604b53fc0333670f63057739d5783a7883488cd17a8d8aa3b5"
    },
    "imports": [
      "P196.OriginalForwardImage.FiniteNFA",
      "P196.OriginalForwardImage.TransducerLists"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 444480,
        "git_blob": "2def6d446b163c7b7e7bd3e2821e42cde89f759f",
        "sha256": "44646efd1b8de7604b53fc0333670f63057739d5783a7883488cd17a8d8aa3b5"
      }
    },
    "canonical_provider_index": 12,
    "canonical_status": "ORIGINAL_GUARD8_SOURCE_AND_IMPORTED_TYPES_PASS",
    "qualified_receipt": {
      "bytes": 6331,
      "sha256": "3554dfc57302bdf29bfc051bd661e892917584e7c78aa353cc06c43042e6bc3a",
      "git_blob": "c91627b312da1a4e141b2609a3f21abe1775d7ef"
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

WEIGHTED_PROVIDER_SPECS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.CorrelatedPredecessors",
    "source": {
      "bytes": 26819,
      "sha256": "f21347feef6db387e813c157d4cfe819e4a726f7eeec7de28337eb44d77a24b0",
      "git_blob": "d27f9d79fb4526557efda01c6de45736e71461f2"
    },
    "object": {
      "bytes": 931088,
      "sha256": "c59aaed2944132a58a389156927e7d9ae913b85f7dd2ca2c38eb4f9a09b8f30a",
      "git_blob": "3b423b99f20914948c500779ee4a817144b742b6"
    },
    "imports": [
      "P196.OriginalForwardImage.Recognizer"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 931088,
        "sha256": "c59aaed2944132a58a389156927e7d9ae913b85f7dd2ca2c38eb4f9a09b8f30a",
        "git_blob": "3b423b99f20914948c500779ee4a817144b742b6"
      }
    },
    "status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
    "qualified_receipt": {
      "bytes": 64346,
      "sha256": "7869c1b4f7107ac7f12f4a4f9a03755e3551446c5b270d1ac510d84c37f5ca66",
      "git_blob": "5c42677dbe629f1243390df9a643399abea0a1cd"
    },
    "root_adoption": {
      "bytes": 17577,
      "sha256": "64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df",
      "git_blob": "d0d8b5dab46ea481adba287b530ef0f0c7099ac5"
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff",
      "P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one",
      "P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base",
      "P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor",
      "P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read",
      "P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor",
      "P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff",
      "P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor",
      "P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer",
      "P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.CorrelatedPredecessors\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer\n",
    "original_run": 53166572244,
    "original_head": "63fc96f137a9ee4fa837b4d1bc541a48d05b684a",
    "original_job": 164638862245,
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "FRESH_MEASURED_SOURCE_REPAIR_FIRST_COMPILATION",
    "original_binding_identity": {
      "bytes": 10093,
      "sha256": "e0044672973f091d566bd67f169b647ee0b777f2f313d9f9057104503bfaca55",
      "git_blob": "e3cff6b7fd3d05d0bc70f99b157bfa43dc09649d"
    },
    "original_binding_commit": "79ce72ef46e3f1667ae9544f73d2a547236fa991",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/d27f9d79fb4526557efda01c6de45736e71461f2.json",
    "source_catalog_index": 0,
    "no_compile": true,
    "no_replay": true
  },
  {
    "module": "P196.OriginalCountObserver.CorrelatedPredecessorEquality",
    "source": {
      "bytes": 10648,
      "sha256": "23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3",
      "git_blob": "4574ec3d8d3a86efc5210b19c3714c761f57d780"
    },
    "object": {
      "bytes": 215656,
      "sha256": "27f40fc565dffc730b296ad568378b9c5a296b4028aabd62c5b900e195e5e0e1",
      "git_blob": "40a98f2de2c4d7cf2ad7f5116a29da50b0eb6428"
    },
    "imports": [
      "P196.OriginalCountObserver.CorrelatedPredecessors"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 215656,
        "sha256": "27f40fc565dffc730b296ad568378b9c5a296b4028aabd62c5b900e195e5e0e1",
        "git_blob": "40a98f2de2c4d7cf2ad7f5116a29da50b0eb6428"
      }
    },
    "status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
    "qualified_receipt": {
      "bytes": 99434,
      "sha256": "2757e7659dd461de6ac7f99ff3f758e9415a22e1a2436e8c2e5d414454ee78c5",
      "git_blob": "1ee619999266305ef55d506df6cbaf518b62f5b5"
    },
    "root_adoption": {
      "bytes": 17577,
      "sha256": "64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df",
      "git_blob": "d0d8b5dab46ea481adba287b530ef0f0c7099ac5"
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq",
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path",
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates",
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates",
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates",
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.CorrelatedPredecessorEquality\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates\n\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates\n",
    "original_run": 53166572244,
    "original_head": "63fc96f137a9ee4fa837b4d1bc541a48d05b684a",
    "original_job": 164638862245,
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION",
    "original_binding_identity": {
      "bytes": 15336,
      "sha256": "50baad13ec79398e4a9c5c59becea9147fd13f6519a497490364f15607bf0e48",
      "git_blob": "c19696a8b8d55c42d515bcd056d28b4238ee05ce"
    },
    "original_binding_commit": "4567b10ead04edfa70f62dfee75d85d49f17d89e",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4574ec3d8d3a86efc5210b19c3714c761f57d780.json",
    "source_catalog_index": 1,
    "no_compile": true,
    "no_replay": true
  }
]''')
WEIGHTED_NATIVE_EVIDENCE_PINS = json.loads(r'''{
  "parent_receipt": {
    "bytes": 64346,
    "sha256": "7869c1b4f7107ac7f12f4a4f9a03755e3551446c5b270d1ac510d84c37f5ca66",
    "git_blob": "5c42677dbe629f1243390df9a643399abea0a1cd"
  },
  "child_receipt": {
    "bytes": 99434,
    "sha256": "2757e7659dd461de6ac7f99ff3f758e9415a22e1a2436e8c2e5d414454ee78c5",
    "git_blob": "1ee619999266305ef55d506df6cbaf518b62f5b5"
  },
  "root_adoption": {
    "bytes": 17577,
    "sha256": "64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df",
    "git_blob": "d0d8b5dab46ea481adba287b530ef0f0c7099ac5"
  }
}''')
WEIGHTED_TRANSPORT_EVIDENCE_PINS = json.loads(r'''{
  "parent_transport": {
    "bytes": 4854,
    "sha256": "793b2902c39b0d09afb9017cc129cd7329e75de19f890e18a5831a984daed2df",
    "git_blob": "0d5e84dcb8dc3d18cd8da00cc80f747140641617"
  },
  "parent_physical": {
    "bytes": 1773,
    "sha256": "eb8547aab5eaf94f9d1fe2fa3b8113f361b5fbf20d3b7846d023b04e66466f78",
    "git_blob": "4117710c6d72eef6763e2a41a44b065b86cfe91d"
  },
  "parent_reconstruction": {
    "bytes": 3144,
    "sha256": "22dd743f78a4392d882c9c4430c33bbe1cc911c70fd0b43de50c0cca324647a5",
    "git_blob": "2cb5c901f27dc7ed2086d6119675970d6d604a18"
  },
  "child_transport": {
    "bytes": 4868,
    "sha256": "5b07b13de55aae1dd6ac5a202fe692df10df9dbced6de99a5c1a7d69ebc1afbd",
    "git_blob": "52cac8ba0e8e70f89c63ce1a39eb1cd1700ae6f7"
  },
  "child_physical": {
    "bytes": 1802,
    "sha256": "f8145f111d81e09a8acb1285309a48ec5d0c1d171c810718dbfd5107f8aa185d",
    "git_blob": "287cfc21b512017dad2933bce07e66702b9f3e53"
  },
  "child_reconstruction": {
    "bytes": 3158,
    "sha256": "8863db21e0bdbff3527368c8076f3f1cfbe3b96e2f47b9437e255963e3890cc5",
    "git_blob": "d67c88d8f3789cf6b1aab051778bbb6ad16109b4"
  }
}''')
WEIGHTED_TRANSPORT_EXPECTATIONS = json.loads(r'''[
  {
    "provider_index": 0,
    "stem": "parent",
    "native_receipt_key": "parent_receipt",
    "controller": {
      "bytes": 18619,
      "git_blob": "a876da4617f0f6363fed04b30ff0c5ab83443087",
      "sha256": "d06d136b9549bf2be995294f68d8c82331e04401c58a4fe38fd0d6e0cb7fc7a0"
    },
    "frozen_manifest": {
      "bytes": 2936,
      "git_blob": "5aebd7bc63e9ad56f9820fe1111edbc1f91e5210",
      "sha256": "52175a5010c847c397cc97fb928b8b27e94034ea7a5554393c9f2081067009b4"
    },
    "transport_run": "53186598164",
    "transport_job": 164702173188,
    "transport_attempt": 1,
    "transport_head": "ded28b0bbae621ef5f7338c8daf547d8073f15bc",
    "chunk_count": 57,
    "publication": "cef443816ee14f06c177c1cc138dc16ee882cd5c",
    "publication_parent": "495af665e4f5b04bb7c58eded62b55b9e8db634a",
    "path": "research/checkpoints/original196-correlated-predecessors-object-once-transport01/object/P196/OriginalCountObserver/CorrelatedPredecessors.olean",
    "original_transport_log": {
      "bytes": 1278560,
      "sha256": "5a51c83978c2f067880f0d8477d23e0d1660a790ddf052c875b7e213789bff76",
      "git_blob": "f61e73b11da6942750684d30313e2b5e1da5ceba"
    },
    "limits": {
      "address_space_bytes": 536870912,
      "chunk_bytes": 16384,
      "cpu_seconds": 60,
      "http_requests": 4,
      "http_seconds": 20,
      "maximum_chunks": 64,
      "members": 16,
      "metadata_bytes": 1048576,
      "signed_redirects": 1,
      "tar_bytes": 4194304,
      "wall_seconds": 180
    }
  },
  {
    "provider_index": 1,
    "stem": "child",
    "native_receipt_key": "child_receipt",
    "controller": {
      "bytes": 18647,
      "git_blob": "489ea415d522556c478e3f014932b10d8df63848",
      "sha256": "3dbd005f349cb1e533e493d5192192dcbfcee239ebbb6f7c675c68e9668315e9"
    },
    "frozen_manifest": {
      "bytes": 2971,
      "git_blob": "67f6aa18561a6ea55e116af6d17424dfb88cdea9",
      "sha256": "beadd52af31831dbe72e34e80286af2fb33f92b410a8472f83fe926051f9190b"
    },
    "transport_run": "53186638903",
    "transport_job": 164702303598,
    "transport_attempt": 1,
    "transport_head": "5ebc7db2d58a13dd64f4b54ac232b0de71b4c51c",
    "chunk_count": 14,
    "publication": "cef443816ee14f06c177c1cc138dc16ee882cd5c",
    "publication_parent": "495af665e4f5b04bb7c58eded62b55b9e8db634a",
    "path": "research/checkpoints/original196-correlated-predecessor-equality-object-once-transport01/object/P196/OriginalCountObserver/CorrelatedPredecessorEquality.olean",
    "original_transport_log": {
      "bytes": 310780,
      "sha256": "ffc6440664a9ebb8b67d8c6a77ad4f16d3b431f7fea94ca9cf2fe87643403632",
      "git_blob": "bd8daa057de93cff4b4330232ebd66d47b22543e"
    },
    "limits": {
      "address_space_bytes": 536870912,
      "chunk_bytes": 16384,
      "cpu_seconds": 60,
      "http_requests": 4,
      "http_seconds": 20,
      "maximum_chunks": 64,
      "members": 16,
      "metadata_bytes": 1048576,
      "signed_redirects": 1,
      "tar_bytes": 4194304,
      "wall_seconds": 180
    }
  }
]''')
FACTOR_PROVIDER = json.loads(r'''{
  "module": "P196.OriginalCountObserver.CarryParityFactor",
  "source": {
    "bytes": 2632,
    "sha256": "fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e",
    "git_blob": "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3"
  },
  "object": {
    "bytes": 138056,
    "sha256": "da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4",
    "git_blob": "69282c4052d645096897003ce845112d5831c234"
  },
  "imports": [
    "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
  ],
  "transport": {
    "kind": "RAW_GIT",
    "payload": {
      "bytes": 138056,
      "sha256": "da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4",
      "git_blob": "69282c4052d645096897003ce845112d5831c234"
    }
  },
  "status": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
  "qualified_receipt": {
    "bytes": 30712,
    "sha256": "1d3c6de3f20c121c279a6383a27411c5209ba833dcb7048a0a77d1a130c73d11",
    "git_blob": "78ad3b0fbd2f9df75135c1c31da6701ce7b91073"
  },
  "root_adoption": {
    "bytes": 5504,
    "sha256": "dea93594455bbc5a566b0ddb3558ce755df48da58b763fc153034559232135be",
    "git_blob": "c3627a0e905a39d44c826a5e6b9c657f623be31b"
  },
  "ordered_audits": [
    "Agent107.FoldedTransducer.CarryParityFactor.fixed_original_carry_counts",
    "Agent107.FoldedTransducer.CarryParityFactor.fixed_prefix_states",
    "Agent107.FoldedTransducer.CarryParityFactor.fixed_switch_separation"
  ],
  "imported_audit_source_utf8": "import P196.OriginalCountObserver.CarryParityFactor\n\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_original_carry_counts\n\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_prefix_states\n\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_switch_separation\n",
  "original_run": 53162851845,
  "original_head": "ed9444218e44558b3b67f83d81f4a1795b22e2b4",
  "original_attempt": 1,
  "original_invocations": 1,
  "no_compile": true,
  "no_replay": true,
  "exact_transport_receipt": {
    "bytes": 4783,
    "sha256": "bba3485bbc018666e82eb6e34d0edd5b1477cdb07e2b8a613d8aa6095b91608c",
    "git_blob": "a2f579ff85d6df61aaa385354939188c0edc2409"
  },
  "full_binary_readback": {
    "bytes": 1418,
    "sha256": "328ea5d0161df203f8517392e3fccdfe394ae5ece81cdc09bc6e5a32d507d5d6",
    "git_blob": "0e1d6f9eb3aac1c9a71074ec35f47daf51209e4d"
  },
  "raw_object_publication": "674365b576d4d96377f90caad768185ae1cc5ab7"
}''')
FACTOR_EVIDENCE_PINS = json.loads(r'''{
  "native_receipt": {
    "bytes": 30712,
    "sha256": "1d3c6de3f20c121c279a6383a27411c5209ba833dcb7048a0a77d1a130c73d11",
    "git_blob": "78ad3b0fbd2f9df75135c1c31da6701ce7b91073"
  },
  "root_adoption": {
    "bytes": 5504,
    "sha256": "dea93594455bbc5a566b0ddb3558ce755df48da58b763fc153034559232135be",
    "git_blob": "c3627a0e905a39d44c826a5e6b9c657f623be31b"
  },
  "transport_receipt": {
    "bytes": 4783,
    "sha256": "bba3485bbc018666e82eb6e34d0edd5b1477cdb07e2b8a613d8aa6095b91608c",
    "git_blob": "a2f579ff85d6df61aaa385354939188c0edc2409"
  },
  "full_binary_readback": {
    "bytes": 1418,
    "sha256": "328ea5d0161df203f8517392e3fccdfe394ae5ece81cdc09bc6e5a32d507d5d6",
    "git_blob": "0e1d6f9eb3aac1c9a71074ec35f47daf51209e4d"
  }
}''')
FACTOR_TRANSPORT_CONTROLLER = json.loads(r'''{
  "bytes": 18532,
  "git_blob": "3038a384da370e0b632c790753fdd90c6cbfd9ea",
  "sha256": "73bd8b271d490a42f1d4fe467ae4ddaf3ed77e58b783acdd5edbcf5f7c9e236b"
}''')

COLLISION_PROVIDER_SPECS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.FixedDepthTwoBase",
    "source": {
      "bytes": 80732,
      "sha256": "820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25",
      "git_blob": "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"
    },
    "object": {
      "bytes": 10125696,
      "sha256": "957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73",
      "git_blob": "c5631b30a3d4e70335f256831aae951725ce3140"
    },
    "imports": [
      "P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA"
    ],
    "original_target_index": 2,
    "original_receipt": {
      "bytes": 108479,
      "sha256": "66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7",
      "git_blob": "85c58868786132c25f2b0c821902bd7820fd2c9b"
    }
  },
  {
    "module": "P196.OriginalCountObserver.FullDepthTwoCountTenObstruction",
    "source": {
      "bytes": 10488,
      "sha256": "2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d",
      "git_blob": "8610cc84df29e818dbf7169ff52bf5093696adf1"
    },
    "object": {
      "bytes": 426408,
      "sha256": "da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be",
      "git_blob": "6f138d29e306b10a1a5e416f5945fd0877570d18"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
    ],
    "original_target_index": 5,
    "original_receipt": {
      "bytes": 40354,
      "sha256": "af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155",
      "git_blob": "816f76d34d6667324c2bd916462c8c51f78bfec9"
    }
  }
]''')
COLLISION_COPIED_PROVIDERS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.FixedDepthTwoBase",
    "source": {
      "bytes": 80732,
      "sha256": "820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25",
      "git_blob": "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"
    },
    "object": {
      "bytes": 10125696,
      "sha256": "957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73",
      "git_blob": "c5631b30a3d4e70335f256831aae951725ce3140"
    },
    "imports": [
      "P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA"
    ],
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "descriptor": {
        "bytes": 1062,
        "sha256": "073f8b15f929fe27ac1f13e2bc165faa7ccff013dd75c1e5fd8de949a28328d6",
        "git_blob": "c6bcd3fb5c3f2265cef0f496a7fe22a25a041703"
      },
      "payload": {
        "bytes": 2337224,
        "git_blob": "fe130bd858902d5220a9199959874dad510237e6",
        "sha256": "292832590f2093d244d6ab2b8c9e30efc932dc7147c5c65c0eddf269db63cd00"
      },
      "maximum_decoded_bytes": 10125697
    },
    "status": "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY",
    "qualified_receipt": {
      "bytes": 108479,
      "sha256": "66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7",
      "git_blob": "85c58868786132c25f2b0c821902bd7820fd2c9b"
    },
    "original_receipt": {
      "bytes": 108479,
      "sha256": "66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7",
      "git_blob": "85c58868786132c25f2b0c821902bd7820fd2c9b"
    },
    "root_adoption": {
      "bytes": 21275,
      "sha256": "d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e",
      "git_blob": "cfdf42434a16571024baa7395ce68ef7ea2ff844"
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.FixedDepthTwoBase.observer"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.FixedDepthTwoBase\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoBase.observer\n",
    "original_run": "53192185183",
    "original_head": "63bde8be6331babdc23a702813b3567f464e534c",
    "original_job": "164719864448",
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_binding_identity": {
      "bytes": 9367,
      "sha256": "846d4c08c097c34f4f7b16bef78e9f800a516c118622cc6e4a5f9c8d31b33d7f",
      "git_blob": "fbe76938ff7a0d0b1f4d89486eb9da81ff742fcb"
    },
    "original_binding_commit": "d869115f6e264e489775b71a73ed6ea73043b293",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/19bfc1854a431c69ebbdcf9b2ad136c38cacedc4.json",
    "source_catalog_index": 2,
    "no_compile": true,
    "no_replay": true,
    "exact_transport_receipt": {
      "bytes": 5446,
      "sha256": "67e9609ef12427ea6e78b7540d97c6216e163ecaacfbe5607253db76c7aef239",
      "git_blob": "67b5c794ca91c6cf188d9677b471c9c2ef0c957b"
    },
    "full_binary_readback": {
      "bytes": 1420,
      "sha256": "591b49bf145962e72494b10f94d22799ed39e50e89ef1a61fcb620474a01df10",
      "git_blob": "0119f92aa7958cc2d9e03bc8bda049e30606ef40"
    },
    "raw_object_publication": {
      "ref": "dc040f517ef9564f4b63f8b52bface369bff57ad",
      "path": "research/checkpoints/original196-fixed-depth-two-base-object-once-zlib-transport01/object/c5631b30a3d4e70335f256831aae951725ce3140.olean.zlib",
      "transport_kind": "BOUNDED_ZLIB_GIT",
      "raw_Git_available": false
    }
  },
  {
    "module": "P196.OriginalCountObserver.FullDepthTwoCountTenObstruction",
    "source": {
      "bytes": 10488,
      "sha256": "2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d",
      "git_blob": "8610cc84df29e818dbf7169ff52bf5093696adf1"
    },
    "object": {
      "bytes": 426408,
      "sha256": "da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be",
      "git_blob": "6f138d29e306b10a1a5e416f5945fd0877570d18"
    },
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 426408,
        "sha256": "da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be",
        "git_blob": "6f138d29e306b10a1a5e416f5945fd0877570d18"
      }
    },
    "status": "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY",
    "qualified_receipt": {
      "bytes": 40354,
      "sha256": "af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155",
      "git_blob": "816f76d34d6667324c2bd916462c8c51f78bfec9"
    },
    "original_receipt": {
      "bytes": 40354,
      "sha256": "af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155",
      "git_blob": "816f76d34d6667324c2bd916462c8c51f78bfec9"
    },
    "root_adoption": {
      "bytes": 21275,
      "sha256": "d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e",
      "git_blob": "cfdf42434a16571024baa7395ce68ef7ea2ff844"
    },
    "ordered_audits": [
      "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.seed_is_original196",
      "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.terminal_is_original_bad",
      "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.one_switch_impossible",
      "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.necessary_switch_separation"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.FullDepthTwoCountTenObstruction\n\n#print axioms Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.seed_is_original196\n\n#print axioms Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.terminal_is_original_bad\n\n#print axioms Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.one_switch_impossible\n\n#print axioms Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.necessary_switch_separation\n",
    "original_run": "53192185183",
    "original_head": "63bde8be6331babdc23a702813b3567f464e534c",
    "original_job": "164719864448",
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_binding_identity": {
      "bytes": 9732,
      "sha256": "4d948692cba6462cea1f1de8e78c8c5d7e5fdadbfd7fa95c9781584dc79fe657",
      "git_blob": "58f3264f5ffa0597433c79044ef50ebbbba7a74f"
    },
    "original_binding_commit": "c6b10383cd8087fe2945a795e3a7c2be85415281",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/8610cc84df29e818dbf7169ff52bf5093696adf1.json",
    "source_catalog_index": 5,
    "no_compile": true,
    "no_replay": true,
    "exact_transport_receipt": {
      "bytes": 4857,
      "sha256": "5d67d375a81a9fce2b5459044ffc4f40c5c7215bccb791665ad136efc515a831",
      "git_blob": "4420647be2311d0b360f7c4317fc669b4d200b61"
    },
    "full_binary_readback": {
      "bytes": 1428,
      "sha256": "dc35f0dd73137aab9ad04872b8fab530a8a6ea9c5e0574e4b48321666b50ec99",
      "git_blob": "69e9e4f152ef24df320cece38bc92d7295fb2a6c"
    },
    "raw_object_publication": {
      "ref": "dc040f517ef9564f4b63f8b52bface369bff57ad",
      "path": "research/checkpoints/original196-full-depth-two-count-ten-object-once-transport01/object/P196/OriginalCountObserver/FullDepthTwoCountTenObstruction.olean",
      "transport_kind": "RAW_GIT",
      "raw_Git_available": true
    }
  }
]''')
CURRENT17_COPIED_PROVIDERS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.WeightedPrefixComputation",
    "source": {
      "bytes": 11044,
      "sha256": "fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c",
      "git_blob": "48e519de0dbdbcdeb43144a855bc56de75e0bb3e"
    },
    "object": {
      "bytes": 604192,
      "sha256": "8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259",
      "git_blob": "edf1bb711d6d28fb99224d5562a08e1cece3c9f8"
    },
    "imports": [
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 604192,
        "sha256": "8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259",
        "git_blob": "edf1bb711d6d28fb99224d5562a08e1cece3c9f8"
      }
    },
    "status": "ORIGINAL_PASS_COPIED_BYTE_EXACT",
    "qualified_receipt": {
      "bytes": 42712,
      "sha256": "da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235",
      "git_blob": "63d149cd78843efadd2b8181eac667a66970acd3"
    },
    "original_receipt": {
      "bytes": 42712,
      "sha256": "da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235",
      "git_blob": "63d149cd78843efadd2b8181eac667a66970acd3"
    },
    "root_adoption": {
      "bytes": 26258,
      "sha256": "37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f",
      "git_blob": "94f6af947e7a7fed298d424a60060d2d989df0ef"
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode",
      "P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact",
      "P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact",
      "P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask",
      "P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.WeightedPrefixComputation\n\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\n\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\n\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\n\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\n\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\n",
    "original_run": "53201141309",
    "original_head": "01e404d03941df37e7bced42de7004e15fc095a2",
    "original_job": 164748337072,
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_binding_identity": {
      "bytes": 9966,
      "sha256": "8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9",
      "git_blob": "f61b5473d5b93fc60add7d9cbf44f0174b17555c"
    },
    "original_binding_commit": "bfb95cd75a411493b9e0b5ee2e012fd3a5e35fda",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/48e519de0dbdbcdeb43144a855bc56de75e0bb3e.json",
    "source_catalog_index": 0,
    "no_compile": true,
    "no_replay": true,
    "exact_transport_receipt": {
      "bytes": 4872,
      "sha256": "35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce",
      "git_blob": "ae9dd8980c6016d29c4f31698214bd9ab1f360bc"
    },
    "full_binary_readback": {
      "bytes": 1809,
      "sha256": "16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a",
      "git_blob": "3c838e6753da4173017dd616386478b8a9ef0645"
    },
    "raw_object_publication": {
      "commit": "9467d3918ac88b95debd7e5b9c8a1e8907beea09",
      "path": "research/checkpoints/original196-current17-three-object-transports01/recovered/weighted_prefix/object/edf1bb711d6d28fb99224d5562a08e1cece3c9f8.olean",
      "payload": {
        "bytes": 604192,
        "sha256": "8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259",
        "git_blob": "edf1bb711d6d28fb99224d5562a08e1cece3c9f8"
      }
    },
    "evidence_key": "weighted_prefix"
  },
  {
    "module": "P196.OriginalCountObserver.RawPrefixProjection",
    "source": {
      "bytes": 15270,
      "sha256": "7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8",
      "git_blob": "ebc1388c7ac2776911ea7f8224180d89d18bf9fb"
    },
    "object": {
      "bytes": 723960,
      "sha256": "c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361",
      "git_blob": "3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2"
    },
    "imports": [
      "P196.OriginalCountObserver.CorrelatedPredecessorEquality"
    ],
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 723960,
        "sha256": "c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361",
        "git_blob": "3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2"
      }
    },
    "status": "ORIGINAL_PASS_COPIED_BYTE_EXACT",
    "qualified_receipt": {
      "bytes": 46401,
      "sha256": "f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08",
      "git_blob": "0b5c7edd9fb19532cfd13589b4e440b2de9dbee1"
    },
    "original_receipt": {
      "bytes": 46401,
      "sha256": "f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08",
      "git_blob": "0b5c7edd9fb19532cfd13589b4e440b2de9dbee1"
    },
    "root_adoption": {
      "bytes": 26258,
      "sha256": "37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f",
      "git_blob": "94f6af947e7a7fed298d424a60060d2d989df0ef"
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection",
      "P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base",
      "P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection",
      "P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.RawPrefixProjection\n\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\n\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\n\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\n\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\n",
    "original_run": "53201141309",
    "original_head": "01e404d03941df37e7bced42de7004e15fc095a2",
    "original_job": 164748337072,
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_binding_identity": {
      "bytes": 9869,
      "sha256": "b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678",
      "git_blob": "b4deb5a471529211f263bcc0ad2d8468b0cecbf2"
    },
    "original_binding_commit": "ab6ec3595307e98fad1fc2295c7cb64d1c3185ec",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/ebc1388c7ac2776911ea7f8224180d89d18bf9fb.json",
    "source_catalog_index": 1,
    "no_compile": true,
    "no_replay": true,
    "exact_transport_receipt": {
      "bytes": 4855,
      "sha256": "254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d",
      "git_blob": "ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b"
    },
    "full_binary_readback": {
      "bytes": 1802,
      "sha256": "1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a",
      "git_blob": "3adfe438f2f960f3c86f9e96ef0fecee70323688"
    },
    "raw_object_publication": {
      "commit": "9467d3918ac88b95debd7e5b9c8a1e8907beea09",
      "path": "research/checkpoints/original196-current17-three-object-transports01/recovered/raw_projection/object/3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2.olean",
      "payload": {
        "bytes": 723960,
        "sha256": "c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361",
        "git_blob": "3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2"
      }
    },
    "evidence_key": "raw_projection"
  },
  {
    "module": "P196.OriginalCountObserver.FixedDepthTwoImageProjection",
    "source": {
      "bytes": 48078,
      "sha256": "4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396",
      "git_blob": "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"
    },
    "object": {
      "bytes": 5414912,
      "sha256": "5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c",
      "git_blob": "6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb"
    },
    "imports": [
      "P196.OriginalCountObserver.RawPrefixProjection",
      "P196.OriginalCountObserver.FixedDepthTwoBase",
      "P196.OriginalCountObserver.CarryParityFactor"
    ],
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "descriptor": {
        "bytes": 1072,
        "sha256": "6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42",
        "git_blob": "0c6dbbabc5538c5f3dc65d7db1341ef82d11686e"
      },
      "payload": {
        "bytes": 1241827,
        "sha256": "512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6",
        "git_blob": "5853b497609c1f4a5b0a177aaccf84c6ffdc568f"
      },
      "maximum_decoded_bytes": 5414913
    },
    "status": "ORIGINAL_PASS_COPIED_BYTE_EXACT",
    "qualified_receipt": {
      "bytes": 151409,
      "sha256": "26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90",
      "git_blob": "a2efa29df139919e0c8c463ce57c071377bda70b"
    },
    "original_receipt": {
      "bytes": 151409,
      "sha256": "26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90",
      "git_blob": "a2efa29df139919e0c8c463ce57c071377bda70b"
    },
    "root_adoption": {
      "bytes": 26258,
      "sha256": "37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f",
      "git_blob": "94f6af947e7a7fed298d424a60060d2d989df0ef"
    },
    "ordered_audits": [
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection",
      "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.FixedDepthTwoImageProjection\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\n\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\n",
    "original_run": "53201141309",
    "original_head": "01e404d03941df37e7bced42de7004e15fc095a2",
    "original_job": 164748337072,
    "original_attempt": 1,
    "original_invocations": 1,
    "original_entry_kind": "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION",
    "original_binding_identity": {
      "bytes": 18605,
      "sha256": "b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252",
      "git_blob": "0c4100818d42d0c65e29e207373818a7d8a00267"
    },
    "original_binding_commit": "6f173fe1f31ceba760c43f0ef612bcb0a8bc45ed",
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json",
    "source_catalog_index": 2,
    "no_compile": true,
    "no_replay": true,
    "exact_transport_receipt": {
      "bytes": 5512,
      "sha256": "83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d",
      "git_blob": "20b3c77f405f71005e059885b7dc43dc1dd3156b"
    },
    "full_binary_readback": {
      "bytes": 2149,
      "sha256": "c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7",
      "git_blob": "6168115d83c5df27e73c7d776bfbe00493696243"
    },
    "raw_object_publication": {
      "commit": "9467d3918ac88b95debd7e5b9c8a1e8907beea09",
      "path": "research/checkpoints/original196-current17-three-object-transports01/recovered/image_projection/object/6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb.olean.zlib",
      "payload": {
        "bytes": 1241827,
        "sha256": "512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6",
        "git_blob": "5853b497609c1f4a5b0a177aaccf84c6ffdc568f"
      }
    },
    "evidence_key": "image_projection"
  }
]''')

CURRENT17_EVIDENCE_PINS = json.loads(r'''{
  "root_adoption": {
    "bytes": 26258,
    "sha256": "37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f",
    "git_blob": "94f6af947e7a7fed298d424a60060d2d989df0ef"
  },
  "materialization": {
    "bytes": 5910,
    "sha256": "23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0",
    "git_blob": "42624eae79dbc75234fdf40b324f9bacff27176a"
  },
  "timeout_receipt": {
    "bytes": 192435,
    "sha256": "1ded4e10a793a5ac2c1f53cb9662c460542dda23bca3bb69efd667b8e8302fa6",
    "git_blob": "0122fd5253bc5cb6041d81fd6e6b982ec12a3e12"
  },
  "weighted_prefix_native": {
    "bytes": 42712,
    "sha256": "da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235",
    "git_blob": "63d149cd78843efadd2b8181eac667a66970acd3"
  },
  "weighted_prefix_transport": {
    "bytes": 4872,
    "sha256": "35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce",
    "git_blob": "ae9dd8980c6016d29c4f31698214bd9ab1f360bc"
  },
  "weighted_prefix_physical": {
    "bytes": 1809,
    "sha256": "16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a",
    "git_blob": "3c838e6753da4173017dd616386478b8a9ef0645"
  },
  "raw_projection_native": {
    "bytes": 46401,
    "sha256": "f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08",
    "git_blob": "0b5c7edd9fb19532cfd13589b4e440b2de9dbee1"
  },
  "raw_projection_transport": {
    "bytes": 4855,
    "sha256": "254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d",
    "git_blob": "ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b"
  },
  "raw_projection_physical": {
    "bytes": 1802,
    "sha256": "1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a",
    "git_blob": "3adfe438f2f960f3c86f9e96ef0fecee70323688"
  },
  "image_projection_native": {
    "bytes": 151409,
    "sha256": "26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90",
    "git_blob": "a2efa29df139919e0c8c463ce57c071377bda70b"
  },
  "image_projection_transport": {
    "bytes": 5512,
    "sha256": "83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d",
    "git_blob": "20b3c77f405f71005e059885b7dc43dc1dd3156b"
  },
  "image_projection_physical": {
    "bytes": 2149,
    "sha256": "c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7",
    "git_blob": "6168115d83c5df27e73c7d776bfbe00493696243"
  },
  "image_projection_descriptor": {
    "bytes": 1072,
    "sha256": "6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42",
    "git_blob": "0c6dbbabc5538c5f3dc65d7db1341ef82d11686e"
  }
}''')

CURRENT17_NATIVE_EXPECTATIONS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.WeightedPrefixComputation",
    "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_entry_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
    "source_catalog": {
      "bytes": 255571,
      "sha256": "00101d7bfeb733107642cb25a505c00aaab3af72b37eb0471d4c4f1ef96c522e",
      "git_blob": "f6f6aaf1a4908c71e6b39ccd07c8102e56438b5e"
    },
    "input_manifest": {
      "bytes": 199012,
      "sha256": "2931e6288fe29befde7983098d6fc84f3390a3f072bd09ae1a7ef41ea2f988bc",
      "git_blob": "c542cdb0707b80d885b142215f21753b43200983"
    },
    "source_catalog_index": 0,
    "source_commit": "01e404d03941df37e7bced42de7004e15fc095a2",
    "original_catalog_sequence": null,
    "stage_argv": {
      "compile": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/context/P196/OriginalCountObserver/WeightedPrefixComputation.olean",
        "P196/OriginalCountObserver/WeightedPrefixComputation.lean"
      ],
      "official_checker": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean4checker/.lake/build/bin/lean4checker",
        "-v",
        "P196.OriginalCountObserver.WeightedPrefixComputation"
      ],
      "imported_axiom_audit": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean-4.19.0-linux/bin/lean",
        "-j1",
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/Audit1.lean"
      ]
    },
    "compile_carrier": {
      "artifact_id": 18426760239,
      "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target001-compile",
      "run": "53201141309",
      "head": "01e404d03941df37e7bced42de7004e15fc095a2",
      "outer_archive": {
        "bytes": 211685,
        "sha256": "f32e9ee8766e974cf4f9fade0b1d08a882ba3df4537223ee2e962dea597ba85b"
      },
      "package": {
        "bytes": 211523,
        "sha256": "0b1655348796e385318be13843e50e4cace28f598ae7e18dc6eb0cb539a7e81f",
        "git_blob": "3b82b73098077794a6bf0ab6f483950926310d24"
      },
      "package_member": "target001-compile.tar.gz",
      "transport": {
        "label": "target001-compile",
        "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target001-compile",
        "package": {
          "bytes": 211523,
          "sha256": "0b1655348796e385318be13843e50e4cace28f598ae7e18dc6eb0cb539a7e81f",
          "git_blob": "3b82b73098077794a6bf0ab6f483950926310d24"
        },
        "exit_code": 0,
        "wall_timeout": false,
        "elapsed_seconds": 0.7170859240000027,
        "logs": {
          "stdout": {
            "original_identity": {
              "bytes": 4075,
              "sha256": "1e700f378b6f68522b3941201e06d2e4b7b4cadf2e7aa0ac8615da89d73bfbbe",
              "git_blob": "0cd9bb7f53d9b59a88abb899a645047e8ab92a2b"
            },
            "published_identity": {
              "bytes": 3540,
              "sha256": "fb63b505fcd8cbfb480ebbd26bfe12af3e3b4e7b639f1815d63000d5776acfd0",
              "git_blob": "a15008a1e119764460835a3a3bfb7cc4f9b8f056"
            },
            "redactions": 1,
            "published_path": "transport/target001-compile.stdout.txt"
          },
          "stderr": {
            "original_identity": {
              "bytes": 422,
              "sha256": "9acb61f16539419cb3e72ac780eb18c2cc92c2516aaf2052b6540476c150df2e",
              "git_blob": "a5339e9e4647a8d0fc97fe5df19cbd7b9bab1dbe"
            },
            "published_identity": {
              "bytes": 422,
              "sha256": "9acb61f16539419cb3e72ac780eb18c2cc92c2516aaf2052b6540476c150df2e",
              "git_blob": "a5339e9e4647a8d0fc97fe5df19cbd7b9bab1dbe"
            },
            "redactions": 0,
            "published_path": "transport/target001-compile.stderr.txt"
          }
        }
      },
      "immutable_overwrite": false
    },
    "final_carrier": {
      "artifact_id": 18424909284,
      "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target001-result",
      "run": "53201141309",
      "head": "01e404d03941df37e7bced42de7004e15fc095a2",
      "outer_archive": {
        "bytes": 12216,
        "sha256": "499db03ce16a323f8e978b7fe3c17b1f9e7265416229256dcf30c1a88737be6f"
      },
      "package": {
        "bytes": 12056,
        "sha256": "a2d965677958a1e62a9db9a6e84a31f66814c587b4902a60241fee5811304feb",
        "git_blob": "ca3ef0671f3f7d52ca3ad2d2cfb98ecc6f9b241f"
      },
      "package_member": "target001-result.tar.gz",
      "transport": {
        "label": "target001-result",
        "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target001-result",
        "package": {
          "bytes": 12056,
          "sha256": "a2d965677958a1e62a9db9a6e84a31f66814c587b4902a60241fee5811304feb",
          "git_blob": "ca3ef0671f3f7d52ca3ad2d2cfb98ecc6f9b241f"
        },
        "exit_code": 0,
        "wall_timeout": false,
        "elapsed_seconds": 0.7166617719999806,
        "logs": {
          "stdout": {
            "original_identity": {
              "bytes": 4075,
              "sha256": "991e035bd4358466be12b436e204f4a5d3f71ad4348cf8e2e60a016000ebbd04",
              "git_blob": "75ad51f2e9697f56cce6972680e9c1ff1d6e4ea6"
            },
            "published_identity": {
              "bytes": 3536,
              "sha256": "da1cb2218dcd3ea96d4ca3ef01f83fffffb9e9d1bd3d90951fbe5ec844e8d322",
              "git_blob": "624e279159c915bfade8fd8cd978d0f1884ee27f"
            },
            "redactions": 1,
            "published_path": "transport/target001-result.stdout.txt"
          },
          "stderr": {
            "original_identity": {
              "bytes": 422,
              "sha256": "99944f75429b92566efdc14e240d66c8412793d476d54f16a5553c7b999aa670",
              "git_blob": "48df08038dbd8c27069ecb9dc52a57971a503af5"
            },
            "published_identity": {
              "bytes": 422,
              "sha256": "99944f75429b92566efdc14e240d66c8412793d476d54f16a5553c7b999aa670",
              "git_blob": "48df08038dbd8c27069ecb9dc52a57971a503af5"
            },
            "redactions": 0,
            "published_path": "transport/target001-result.stderr.txt"
          }
        }
      },
      "immutable_overwrite": false
    },
    "original_entry_identity": {
      "bytes": 9966,
      "sha256": "8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9",
      "git_blob": "f61b5473d5b93fc60add7d9cbf44f0174b17555c"
    },
    "original_entry_commit": "bfb95cd75a411493b9e0b5ee2e012fd3a5e35fda",
    "original_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/48e519de0dbdbcdeb43144a855bc56de75e0bb3e.json",
    "original_run_authority": null,
    "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1"
  },
  {
    "module": "P196.OriginalCountObserver.RawPrefixProjection",
    "entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_entry_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
    "source_catalog": {
      "bytes": 255571,
      "sha256": "00101d7bfeb733107642cb25a505c00aaab3af72b37eb0471d4c4f1ef96c522e",
      "git_blob": "f6f6aaf1a4908c71e6b39ccd07c8102e56438b5e"
    },
    "input_manifest": {
      "bytes": 199012,
      "sha256": "2931e6288fe29befde7983098d6fc84f3390a3f072bd09ae1a7ef41ea2f988bc",
      "git_blob": "c542cdb0707b80d885b142215f21753b43200983"
    },
    "source_catalog_index": 1,
    "source_commit": "01e404d03941df37e7bced42de7004e15fc095a2",
    "original_catalog_sequence": null,
    "stage_argv": {
      "compile": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/context/P196/OriginalCountObserver/RawPrefixProjection.olean",
        "P196/OriginalCountObserver/RawPrefixProjection.lean"
      ],
      "official_checker": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean4checker/.lake/build/bin/lean4checker",
        "-v",
        "P196.OriginalCountObserver.RawPrefixProjection"
      ],
      "imported_axiom_audit": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean-4.19.0-linux/bin/lean",
        "-j1",
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/Audit2.lean"
      ]
    },
    "compile_carrier": {
      "artifact_id": 18424819396,
      "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target002-compile",
      "run": "53201141309",
      "head": "01e404d03941df37e7bced42de7004e15fc095a2",
      "outer_archive": {
        "bytes": 252351,
        "sha256": "a5a23acd0643178c9ea7c5e6a68f1a1694543eb227602575da7b66bc3c2ef7e0"
      },
      "package": {
        "bytes": 252189,
        "sha256": "77a3a47b67d1de7ee581196267010d8a34ee5fa140774c7fb13dc149486479bd",
        "git_blob": "13a32ccb2d9877d9c558814ed17eb609b8fb36c4"
      },
      "package_member": "target002-compile.tar.gz",
      "transport": {
        "label": "target002-compile",
        "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target002-compile",
        "package": {
          "bytes": 252189,
          "sha256": "77a3a47b67d1de7ee581196267010d8a34ee5fa140774c7fb13dc149486479bd",
          "git_blob": "13a32ccb2d9877d9c558814ed17eb609b8fb36c4"
        },
        "exit_code": 0,
        "wall_timeout": false,
        "elapsed_seconds": 0.7179071390000047,
        "logs": {
          "stdout": {
            "original_identity": {
              "bytes": 4083,
              "sha256": "f41ab35653af9aba81f11224bbff39091df8818f3588c0a8284950b3d6a6e183",
              "git_blob": "8535408d2c2d7154e7ab439fbc8bcbafdcb55d76"
            },
            "published_identity": {
              "bytes": 3544,
              "sha256": "69953c920e5c13cb347920d6aa64059964e2f6a51254920f036f53a4299cc9af",
              "git_blob": "64cb31ebf72ec7f397332a2eb5a61c9f6d2ef55d"
            },
            "redactions": 1,
            "published_path": "transport/target002-compile.stdout.txt"
          },
          "stderr": {
            "original_identity": {
              "bytes": 422,
              "sha256": "40f26da0ad6ce3831d6a55500bd970b89606c08d86e8a2437ad82d2a0670bd43",
              "git_blob": "0582425ba4ea294eb7bf08a541adfcf9c533dac9"
            },
            "published_identity": {
              "bytes": 422,
              "sha256": "40f26da0ad6ce3831d6a55500bd970b89606c08d86e8a2437ad82d2a0670bd43",
              "git_blob": "0582425ba4ea294eb7bf08a541adfcf9c533dac9"
            },
            "redactions": 0,
            "published_path": "transport/target002-compile.stderr.txt"
          }
        }
      },
      "immutable_overwrite": false
    },
    "final_carrier": {
      "artifact_id": 18425468212,
      "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target002-result",
      "run": "53201141309",
      "head": "01e404d03941df37e7bced42de7004e15fc095a2",
      "outer_archive": {
        "bytes": 13418,
        "sha256": "3e9ffaac4359a8acc459007fc5f26673a4fa3db5891f01cd695640c0c45238e8"
      },
      "package": {
        "bytes": 13258,
        "sha256": "994ff1bbe1cd0651f500c94380576fa198668b43538cad7287589edb921d593b",
        "git_blob": "2067741a66531b20e8dfdb2015cebe1580a21c06"
      },
      "package_member": "target002-result.tar.gz",
      "transport": {
        "label": "target002-result",
        "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target002-result",
        "package": {
          "bytes": 13258,
          "sha256": "994ff1bbe1cd0651f500c94380576fa198668b43538cad7287589edb921d593b",
          "git_blob": "2067741a66531b20e8dfdb2015cebe1580a21c06"
        },
        "exit_code": 0,
        "wall_timeout": false,
        "elapsed_seconds": 0.7178271640000276,
        "logs": {
          "stdout": {
            "original_identity": {
              "bytes": 4059,
              "sha256": "e2a55e725e3b9f1fd40c928da849cee462394e60668e04b0653d6c5c497dfaea",
              "git_blob": "783d748277f4436b1a141eec775bdcd7aeeead4a"
            },
            "published_identity": {
              "bytes": 3528,
              "sha256": "1413fab5b0bd4d7a3f6fc7d28b5632a08dce60e35d8a1ac193887af9c3e237a0",
              "git_blob": "ed1055a85bd976b915b8b75855bf00aa15c7d562"
            },
            "redactions": 1,
            "published_path": "transport/target002-result.stdout.txt"
          },
          "stderr": {
            "original_identity": {
              "bytes": 422,
              "sha256": "800ab3487f542e01c9788a32039cb1a3be2cc02edd6a8e0afab1b33391b752f6",
              "git_blob": "44b2f58336f24807e4b9d782ec780fc4c14255e6"
            },
            "published_identity": {
              "bytes": 422,
              "sha256": "800ab3487f542e01c9788a32039cb1a3be2cc02edd6a8e0afab1b33391b752f6",
              "git_blob": "44b2f58336f24807e4b9d782ec780fc4c14255e6"
            },
            "redactions": 0,
            "published_path": "transport/target002-result.stderr.txt"
          }
        }
      },
      "immutable_overwrite": false
    },
    "original_entry_identity": {
      "bytes": 9869,
      "sha256": "b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678",
      "git_blob": "b4deb5a471529211f263bcc0ad2d8468b0cecbf2"
    },
    "original_entry_commit": "ab6ec3595307e98fad1fc2295c7cb64d1c3185ec",
    "original_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/ebc1388c7ac2776911ea7f8224180d89d18bf9fb.json",
    "original_run_authority": null,
    "receipt_schema": "FFBA_ROOT361_ORIGINAL_TARGET_V1"
  },
  {
    "module": "P196.OriginalCountObserver.FixedDepthTwoImageProjection",
    "entry_kind": "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION",
    "original_entry_schema": "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1",
    "source_catalog": {
      "bytes": 255571,
      "sha256": "00101d7bfeb733107642cb25a505c00aaab3af72b37eb0471d4c4f1ef96c522e",
      "git_blob": "f6f6aaf1a4908c71e6b39ccd07c8102e56438b5e"
    },
    "input_manifest": {
      "bytes": 199012,
      "sha256": "2931e6288fe29befde7983098d6fc84f3390a3f072bd09ae1a7ef41ea2f988bc",
      "git_blob": "c542cdb0707b80d885b142215f21753b43200983"
    },
    "source_catalog_index": 2,
    "source_commit": "01e404d03941df37e7bced42de7004e15fc095a2",
    "original_catalog_sequence": null,
    "stage_argv": {
      "compile": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-o",
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/context/P196/OriginalCountObserver/FixedDepthTwoImageProjection.olean",
        "P196/OriginalCountObserver/FixedDepthTwoImageProjection.lean"
      ],
      "official_checker": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean4checker/.lake/build/bin/lean4checker",
        "-v",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection"
      ],
      "imported_axiom_audit": [
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/lean-4.19.0-linux/bin/lean",
        "-j1",
        "/home/runner/work/_temp/original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309/Audit3.lean"
      ]
    },
    "compile_carrier": {
      "artifact_id": 18425499199,
      "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target003-compile",
      "run": "53201141309",
      "head": "01e404d03941df37e7bced42de7004e15fc095a2",
      "outer_archive": {
        "bytes": 1278544,
        "sha256": "00887e601269518fa18c77cc546b8aa7f9c7cf2658608fce8322329e7d1365d3"
      },
      "package": {
        "bytes": 1278382,
        "sha256": "09650fb80437473021a227195b6565aa411a68b08a76211f99b42dafd6f789d9",
        "git_blob": "248e0fda54b0799e2ad1820c806329f745b6ecd3"
      },
      "package_member": "target003-compile.tar.gz",
      "transport": {
        "label": "target003-compile",
        "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target003-compile",
        "package": {
          "bytes": 1278382,
          "sha256": "09650fb80437473021a227195b6565aa411a68b08a76211f99b42dafd6f789d9",
          "git_blob": "248e0fda54b0799e2ad1820c806329f745b6ecd3"
        },
        "exit_code": 0,
        "wall_timeout": false,
        "elapsed_seconds": 0.8172273769999947,
        "logs": {
          "stdout": {
            "original_identity": {
              "bytes": 4079,
              "sha256": "e7a51a1d0798da108abff80a74c87565ba752ef28b0a5091b2739372aa81998d",
              "git_blob": "d2d6a35c5e50aaf8d80df925547a7a5a451b5f95"
            },
            "published_identity": {
              "bytes": 3544,
              "sha256": "e396f3ac9312715fad9ca1e0334000f0b719738a159c63f5af50aa44fff5e26e",
              "git_blob": "43a3db7c135d85d1da817e8e0ecaf7249bf7e928"
            },
            "redactions": 1,
            "published_path": "transport/target003-compile.stdout.txt"
          },
          "stderr": {
            "original_identity": {
              "bytes": 422,
              "sha256": "0c81455afdc6dfdf171cef79593b0e3350867ae248fe63df5df63b19c08b5432",
              "git_blob": "984f8cfab1fc61ddeb76dccf013e9fb77b89b8e4"
            },
            "published_identity": {
              "bytes": 422,
              "sha256": "0c81455afdc6dfdf171cef79593b0e3350867ae248fe63df5df63b19c08b5432",
              "git_blob": "984f8cfab1fc61ddeb76dccf013e9fb77b89b8e4"
            },
            "redactions": 0,
            "published_path": "transport/target003-compile.stderr.txt"
          }
        }
      },
      "immutable_overwrite": false
    },
    "final_carrier": {
      "artifact_id": 18426690760,
      "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target003-result",
      "run": "53201141309",
      "head": "01e404d03941df37e7bced42de7004e15fc095a2",
      "outer_archive": {
        "bytes": 28404,
        "sha256": "d0c2bab2a018dbc0ceb5ce93c410c32c27e0fa20d8ec714abe54e5df40a3d196"
      },
      "package": {
        "bytes": 28244,
        "sha256": "70403a1bb65686cc294f5efd58b4d08eb33851aedf345ccb2fc424c4d0a3dd01",
        "git_blob": "f259fa7326c3f59237bc02f72b9ed114820d7af1"
      },
      "package_member": "target003-result.tar.gz",
      "transport": {
        "label": "target003-result",
        "artifact_name": "original196-full-collision-repairs-two-continuations-four-source-current17-artifact-only-53201141309-target003-result",
        "package": {
          "bytes": 28244,
          "sha256": "70403a1bb65686cc294f5efd58b4d08eb33851aedf345ccb2fc424c4d0a3dd01",
          "git_blob": "f259fa7326c3f59237bc02f72b9ed114820d7af1"
        },
        "exit_code": 0,
        "wall_timeout": false,
        "elapsed_seconds": 0.8672331810000173,
        "logs": {
          "stdout": {
            "original_identity": {
              "bytes": 4063,
              "sha256": "adba1e449782bb8025aecf22f29a4361cb2c427759872c0a7ea39184058662c6",
              "git_blob": "ef8ccfe01fdd13745d73701d33259ef089fa1ef8"
            },
            "published_identity": {
              "bytes": 3532,
              "sha256": "295cfebba3ef331e3a54f09da4167a79e731b1d33cf4da65792e41e66a132bdf",
              "git_blob": "de59dc46188a78ecd9338d328122f6b4f59b17b0"
            },
            "redactions": 1,
            "published_path": "transport/target003-result.stdout.txt"
          },
          "stderr": {
            "original_identity": {
              "bytes": 422,
              "sha256": "29fbced1cd700d9804462e88d48670c1dcbff6c70490e1ea354870226eb34c0d",
              "git_blob": "a9365442b94529bf97c247f00634e31c6ebbc0df"
            },
            "published_identity": {
              "bytes": 422,
              "sha256": "29fbced1cd700d9804462e88d48670c1dcbff6c70490e1ea354870226eb34c0d",
              "git_blob": "a9365442b94529bf97c247f00634e31c6ebbc0df"
            },
            "redactions": 0,
            "published_path": "transport/target003-result.stderr.txt"
          }
        }
      },
      "immutable_overwrite": false
    },
    "original_entry_identity": {
      "bytes": 18605,
      "sha256": "b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252",
      "git_blob": "0c4100818d42d0c65e29e207373818a7d8a00267"
    },
    "original_entry_commit": "6f173fe1f31ceba760c43f0ef612bcb0a8bc45ed",
    "original_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json",
    "original_run_authority": {
      "schema": "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",
      "source": {
        "bytes": 48078,
        "sha256": "4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396",
        "git_blob": "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"
      },
      "module": "P196.OriginalCountObserver.FixedDepthTwoImageProjection",
      "ordered_audits": [
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection",
        "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection"
      ],
      "original_run_id": "53192185183",
      "original_job_id": 164719864448,
      "original_head": "63bde8be6331babdc23a702813b3567f464e534c",
      "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json",
      "original_binding_identity": {
        "bytes": 11544,
        "sha256": "e7926ebb6d2be7e8a9b54ccce76be78b5b6a53fcd511ad8aef7d89b75a5ba53a",
        "git_blob": "df9bec1cfd45cf91b184a3ad0309493dfd62b00b"
      },
      "original_binding_commit": "c21f012d371c67b2642ce08bdd78ab5060ae1243",
      "original_binding": {
        "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
        "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
        "repository": "taco-jpg/p196-algorithm",
        "branch": "main",
        "run_id": "53192185183",
        "run_attempt": 1,
        "head": "63bde8be6331babdc23a702813b3567f464e534c",
        "workflow_id": 477074464,
        "workflow_path": ".github/workflows/original196-full-depth-two-collision-six-source-current15-artifact-only.yml",
        "job_id": 164719864448,
        "job_name": "Original196 full depth two collision six-source current15 artifact-only",
        "owner_anchor": 8211901373,
        "claim_marker": "ORIGINAL196_FULL_DEPTH_TWO_COLLISION_SIX_SOURCE_CURRENT15_ARTIFACT_ONLY_HOSTED_RESERVED",
        "manifest": {
          "bytes": 81150,
          "sha256": "927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4",
          "git_blob": "fa5a91ea59feab0254c427f200eab2c1a71c7bfa"
        },
        "controller": {
          "bytes": 194848,
          "sha256": "6d7666ab9df5d86e9b725842dfc51d433d4ba23d9d85c94ee59ed57a0a59f741",
          "git_blob": "64f691e888977ee038a6db8becdbe14b49e26dac"
        },
        "source_catalog": {
          "bytes": 359129,
          "sha256": "f7916e489cf9169b6041b8cd64f263600bca0f24889a65bcbf51de43c909023e",
          "git_blob": "3fead928ce23a2031233c5222e468dbba4a94551"
        },
        "provider_catalog": {
          "bytes": 442246,
          "sha256": "27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874",
          "git_blob": "69052cf61af3ccf5f7b2190c52276b410b74c92d"
        },
        "module": "P196.OriginalCountObserver.FixedDepthTwoImageProjection",
        "source": {
          "bytes": 48078,
          "sha256": "4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396",
          "git_blob": "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"
        },
        "ordered_audits": [
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first",
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image",
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image",
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image",
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection",
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection",
          "P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection"
        ],
        "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
        "proof_claim": "Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.",
        "max_original_compiler_entries": 1,
        "probe_artifact": 18423196096,
        "initial_context_artifact": 18422731505,
        "direct_project_dependency_plan": [
          {
            "kind": "PLANNED_EARLIER_FRESH_TARGET",
            "module": "P196.OriginalCountObserver.RawPrefixProjection",
            "source": {
              "bytes": 15106,
              "sha256": "e9ac88fa4fe3915dcc13d430cd00569610a7c26d0b275fa75df5080820c0e6f7",
              "git_blob": "595341b060a99fa758a1d9ccd1f08f0e79ccc003"
            },
            "target_index": 3,
            "ordered_audits": [
              "P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection",
              "P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base",
              "P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection",
              "P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq"
            ],
            "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
            "required_status": "REQUIRE_FULL_PASS",
            "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
          },
          {
            "kind": "PLANNED_EARLIER_FRESH_TARGET",
            "module": "P196.OriginalCountObserver.FixedDepthTwoBase",
            "source": {
              "bytes": 80732,
              "sha256": "820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25",
              "git_blob": "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"
            },
            "target_index": 2,
            "ordered_audits": [
              "P196.OriginalCountObserver.FixedDepthTwoBase.observer"
            ],
            "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
            "required_status": "REQUIRE_FULL_PASS",
            "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
          },
          {
            "kind": "COPIED_EXACT_PROVIDER",
            "module": "P196.OriginalCountObserver.CarryParityFactor",
            "source": {
              "bytes": 2632,
              "sha256": "fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e",
              "git_blob": "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3"
            },
            "object": {
              "bytes": 138056,
              "sha256": "da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4",
              "git_blob": "69282c4052d645096897003ce845112d5831c234"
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
          "358afe43829f10bb0a64179c2eb3875e44a39f61",
          "d27f9d79fb4526557efda01c6de45736e71461f2",
          "4574ec3d8d3a86efc5210b19c3714c761f57d780"
        ],
        "prior_http403_not_resolved_or_retried": true,
        "root_create_only_file_required": true,
        "global_entry_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json"
      },
      "original_create_file_arguments": {
        "repository_full_name": "taco-jpg/p196-algorithm",
        "branch": "main",
        "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json",
        "message": "P196 Root361: bind exact original native6 target 4 to its actual run",
        "content": "{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53192185183\",\n  \"run_attempt\": 1,\n  \"head\": \"63bde8be6331babdc23a702813b3567f464e534c\",\n  \"workflow_id\": 477074464,\n  \"workflow_path\": \".github/workflows/original196-full-depth-two-collision-six-source-current15-artifact-only.yml\",\n  \"job_id\": 164719864448,\n  \"job_name\": \"Original196 full depth two collision six-source current15 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_FULL_DEPTH_TWO_COLLISION_SIX_SOURCE_CURRENT15_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 81150,\n    \"sha256\": \"927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4\",\n    \"git_blob\": \"fa5a91ea59feab0254c427f200eab2c1a71c7bfa\"\n  },\n  \"controller\": {\n    \"bytes\": 194848,\n    \"sha256\": \"6d7666ab9df5d86e9b725842dfc51d433d4ba23d9d85c94ee59ed57a0a59f741\",\n    \"git_blob\": \"64f691e888977ee038a6db8becdbe14b49e26dac\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 359129,\n    \"sha256\": \"f7916e489cf9169b6041b8cd64f263600bca0f24889a65bcbf51de43c909023e\",\n    \"git_blob\": \"3fead928ce23a2031233c5222e468dbba4a94551\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 442246,\n    \"sha256\": \"27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874\",\n    \"git_blob\": \"69052cf61af3ccf5f7b2190c52276b410b74c92d\"\n  },\n  \"module\": \"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\n  \"source\": {\n    \"bytes\": 48078,\n    \"sha256\": \"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\n    \"git_blob\": \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"\n  },\n  \"ordered_audits\": [\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\n    \"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18423196096,\n  \"initial_context_artifact\": 18422731505,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.RawPrefixProjection\",\n      \"source\": {\n        \"bytes\": 15106,\n        \"sha256\": \"e9ac88fa4fe3915dcc13d430cd00569610a7c26d0b275fa75df5080820c0e6f7\",\n        \"git_blob\": \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\"\n      },\n      \"target_index\": 3,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\",\n        \"P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\",\n        \"P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\",\n        \"P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    },\n    {\n      \"kind\": \"PLANNED_EARLIER_FRESH_TARGET\",\n      \"module\": \"P196.OriginalCountObserver.FixedDepthTwoBase\",\n      \"source\": {\n        \"bytes\": 80732,\n        \"sha256\": \"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25\",\n        \"git_blob\": \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\"\n      },\n      \"target_index\": 2,\n      \"ordered_audits\": [\n        \"P196.OriginalCountObserver.FixedDepthTwoBase.observer\"\n      ],\n      \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n      \"required_status\": \"REQUIRE_FULL_PASS\",\n      \"object_resolution\": \"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"\n    },\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.CarryParityFactor\",\n      \"source\": {\n        \"bytes\": 2632,\n        \"sha256\": \"fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e\",\n        \"git_blob\": \"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\"\n      },\n      \"object\": {\n        \"bytes\": 138056,\n        \"sha256\": \"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4\",\n        \"git_blob\": \"69282c4052d645096897003ce845112d5831c234\"\n      }\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json\"\n}\n"
      },
      "original_create_file_response": {
        "content": [
          {
            "type": "text",
            "text": "Action completed."
          }
        ],
        "structuredContent": {
          "commit_sha": "c21f012d371c67b2642ce08bdd78ab5060ae1243"
        },
        "isError": false
      },
      "original_single_added_file_commit": {
        "sha": "c21f012d371c67b2642ce08bdd78ab5060ae1243",
        "parents": [
          "74d82bf97a7db0e3064ffd7553454e80f6518a42"
        ],
        "file": {
          "filename": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json",
          "status": "added",
          "sha": "df9bec1cfd45cf91b184a3ad0309493dfd62b00b"
        }
      },
      "original_commit_verification_provenance": {
        "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",
        "container": {
          "bytes": 94135,
          "sha256": "ab02d1c8f167381ff9aef9f872ac91b849b5c9fbe0dff46ffa88345a622c3183",
          "git_blob": "d9059c427a1d8fecea0a96c9abeb6f901bb11368"
        },
        "original_create_file_success_container": {
          "bytes": 94135,
          "sha256": "ab02d1c8f167381ff9aef9f872ac91b849b5c9fbe0dff46ffa88345a622c3183",
          "git_blob": "d9059c427a1d8fecea0a96c9abeb6f901bb11368"
        }
      },
      "original_owner_admission": {
        "schema": "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",
        "repository": "taco-jpg/p196-algorithm",
        "run_id": "53192185183",
        "run_attempt": 1,
        "head": "63bde8be6331babdc23a702813b3567f464e534c",
        "manifest": {
          "bytes": 81150,
          "sha256": "927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4",
          "git_blob": "fa5a91ea59feab0254c427f200eab2c1a71c7bfa"
        },
        "entries": [
          {
            "source_git_blob": "52a20d0ab91c4eaf509007603a416f1876ab014e",
            "tool": "mcp__codex_apps__github_create_file",
            "request": {
              "repository_full_name": "taco-jpg/p196-algorithm",
              "branch": "main",
              "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/52a20d0ab91c4eaf509007603a416f1876ab014e.json",
              "content_identity": {
                "bytes": 9722,
                "sha256": "5c03a43f6095b41ced5e3f6639dc4aebada391c94490976d851eb5b24e4d8a8a",
                "git_blob": "b91ff5b888387548c9ecbf077db0091881901ca6"
              },
              "sha_argument_supplied": false
            },
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {
              "commit_sha": "5d80b47596e8cdc8f1a62f6316e5af5b2b5c0dc6"
            }
          },
          {
            "source_git_blob": "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4",
            "tool": "mcp__codex_apps__github_create_file",
            "request": {
              "repository_full_name": "taco-jpg/p196-algorithm",
              "branch": "main",
              "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/19bfc1854a431c69ebbdcf9b2ad136c38cacedc4.json",
              "content_identity": {
                "bytes": 9367,
                "sha256": "846d4c08c097c34f4f7b16bef78e9f800a516c118622cc6e4a5f9c8d31b33d7f",
                "git_blob": "fbe76938ff7a0d0b1f4d89486eb9da81ff742fcb"
              },
              "sha_argument_supplied": false
            },
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {
              "commit_sha": "d869115f6e264e489775b71a73ed6ea73043b293"
            }
          },
          {
            "source_git_blob": "595341b060a99fa758a1d9ccd1f08f0e79ccc003",
            "tool": "mcp__codex_apps__github_create_file",
            "request": {
              "repository_full_name": "taco-jpg/p196-algorithm",
              "branch": "main",
              "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/595341b060a99fa758a1d9ccd1f08f0e79ccc003.json",
              "content_identity": {
                "bytes": 9625,
                "sha256": "8a27b591da7befb04d8d535160f7ad742e8f2f75a2ec7c1bfdfd6c90ee787fc3",
                "git_blob": "323c6b18b18e7f2b062498a5cd8b0f9c11bbe258"
              },
              "sha_argument_supplied": false
            },
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {
              "commit_sha": "74d82bf97a7db0e3064ffd7553454e80f6518a42"
            }
          },
          {
            "source_git_blob": "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c",
            "tool": "mcp__codex_apps__github_create_file",
            "request": {
              "repository_full_name": "taco-jpg/p196-algorithm",
              "branch": "main",
              "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json",
              "content_identity": {
                "bytes": 11544,
                "sha256": "e7926ebb6d2be7e8a9b54ccce76be78b5b6a53fcd511ad8aef7d89b75a5ba53a",
                "git_blob": "df9bec1cfd45cf91b184a3ad0309493dfd62b00b"
              },
              "sha_argument_supplied": false
            },
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {
              "commit_sha": "c21f012d371c67b2642ce08bdd78ab5060ae1243"
            }
          },
          {
            "source_git_blob": "8610cc84df29e818dbf7169ff52bf5093696adf1",
            "tool": "mcp__codex_apps__github_create_file",
            "request": {
              "repository_full_name": "taco-jpg/p196-algorithm",
              "branch": "main",
              "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/8610cc84df29e818dbf7169ff52bf5093696adf1.json",
              "content_identity": {
                "bytes": 9732,
                "sha256": "4d948692cba6462cea1f1de8e78c8c5d7e5fdadbfd7fa95c9781584dc79fe657",
                "git_blob": "58f3264f5ffa0597433c79044ef50ebbbba7a74f"
              },
              "sha_argument_supplied": false
            },
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {
              "commit_sha": "c6b10383cd8087fe2945a795e3a7c2be85415281"
            }
          },
          {
            "source_git_blob": "bb74ce90df3360b483ac3db167bcdabd4175ba3e",
            "tool": "mcp__codex_apps__github_create_file",
            "request": {
              "repository_full_name": "taco-jpg/p196-algorithm",
              "branch": "main",
              "path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json",
              "content_identity": {
                "bytes": 12410,
                "sha256": "1661c06cd5c8620a327a07a15695aa223a98d15c43d7d35324dc5c4012b288a6",
                "git_blob": "3dbc1d77605110a4ebcd89426931d77bbbe50dc1"
              },
              "sha_argument_supplied": false
            },
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {
              "commit_sha": "61b10b30b1136d982e6e91a23eaa9ff921cefe14"
            }
          }
        ]
      },
      "original_summary_record": {
        "container": {
          "bytes": 76667,
          "sha256": "0b1a179eb3ada8650b3c8517b168dbfa510f1599e1cd1cc18deeb02ba77f3fdc",
          "git_blob": "e9fb970ffaa64fd0d04c734152e03fb0b0ce20a9"
        },
        "json_pointer": "/targets/3",
        "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"
      },
      "original_summary_row": {
        "module": "P196.OriginalCountObserver.FixedDepthTwoImageProjection",
        "source": {
          "bytes": 48078,
          "sha256": "4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396",
          "git_blob": "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"
        },
        "status": "UNENTERED_BLOCKED",
        "verification_status": null,
        "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
        "proof_claim": "Exact full-depth-two counted carry projections to strong-image, first-image and depth-one observations; no literal196 impossibility claim.",
        "expected_public_theorem_audits": 7,
        "expected_imported_axiom_reports": 7,
        "expected_existing_api_type_checks": [],
        "invocations": 0,
        "record_path": "targets/target004.json",
        "blocked_by": [
          "P196.OriginalCountObserver.RawPrefixProjection"
        ],
        "original_entry": null
      },
      "original_native_entries": 0,
      "zero_entry_evidence": {
        "original_manifest": {
          "bytes": 81150,
          "sha256": "927f2047b3964da0c13e4b88badda0e76b1acde8e325d8b5a557a6c1e0fd81a4",
          "git_blob": "fa5a91ea59feab0254c427f200eab2c1a71c7bfa"
        },
        "original_controller": {
          "bytes": 194848,
          "sha256": "6d7666ab9df5d86e9b725842dfc51d433d4ba23d9d85c94ee59ed57a0a59f741",
          "git_blob": "64f691e888977ee038a6db8becdbe14b49e26dac"
        },
        "original_source_catalog": {
          "bytes": 359129,
          "sha256": "f7916e489cf9169b6041b8cd64f263600bca0f24889a65bcbf51de43c909023e",
          "git_blob": "3fead928ce23a2031233c5222e468dbba4a94551"
        },
        "original_provider_catalog": {
          "bytes": 442246,
          "sha256": "27cc717a22580bb94da4596eef60910abdf270c055cbbc1cb842d30ce4c35874",
          "git_blob": "69052cf61af3ccf5f7b2190c52276b410b74c92d"
        },
        "terminal_summary": {
          "bytes": 76667,
          "sha256": "0b1a179eb3ada8650b3c8517b168dbfa510f1599e1cd1cc18deeb02ba77f3fdc",
          "git_blob": "e9fb970ffaa64fd0d04c734152e03fb0b0ce20a9"
        },
        "terminal_metadata": {
          "bytes": 110968,
          "sha256": "9317005aa55b02a257ea862a58228d91fa17f99764e1c44bcad084d1e1d9a677",
          "git_blob": "46d9a038c9522f117af111cbc7945f92891c7500"
        },
        "adoption": {
          "bytes": 21275,
          "sha256": "d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e",
          "git_blob": "cfdf42434a16571024baa7395ce68ef7ea2ff844"
        },
        "frame_index": {
          "bytes": 16588,
          "sha256": "7485b35116bca2de58eb21cd50ac70a9efad8ac52c2b6bb8173aa3aa47e45f26",
          "git_blob": "57325f58ea93177f27a50268d39382a254e6ffd1"
        },
        "original_admission": {
          "bytes": 5213,
          "sha256": "d85e918b5e27d5f1a06b5e6f2b03775685b026a2fde56887571c86e3e308255a",
          "git_blob": "056c4d70b08deab304227bafd4fc9edb9f75d8f9"
        },
        "original_admission_custody": {
          "bytes": 32526,
          "sha256": "59749df7c28954ef33c6542330cd10d533fa663e86c5f2e87b770ca433459c75",
          "git_blob": "8e3a292169ca4ba1dce5a45f9d61fd37d3911246"
        },
        "original_preentry": {
          "bytes": 76389,
          "sha256": "7921f2044eefd7028b512d532de2d154765c17eac0b85fc762fbd9083d36442d",
          "git_blob": "86a94f86e7aaf4fae4d8d9af57d028e3bc19c5ee"
        },
        "original_failed_weighted_receipt": {
          "bytes": 41873,
          "sha256": "6883c620fb97f751c132ecd012d57a70bb364433cc31fc410e88899910358da2",
          "git_blob": "6e64152dfe00aee890082d5d07a070055768fb26"
        },
        "original_base_receipt": {
          "bytes": 108479,
          "sha256": "66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7",
          "git_blob": "85c58868786132c25f2b0c821902bd7820fd2c9b"
        },
        "original_failed_projection_receipt": {
          "bytes": 40692,
          "sha256": "7f067243338647d144b8f60b2ae9c5d027f65ff28cc6f4ce7f1f739323a8fc26",
          "git_blob": "1329b54e9675e011c3082bbe23bc505fd0c04445"
        },
        "original_physical_receipt": {
          "bytes": 40354,
          "sha256": "af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155",
          "git_blob": "816f76d34d6667324c2bd916462c8c51f78bfec9"
        },
        "selected_weighted_delta": {
          "bytes": 5552,
          "sha256": "83f2d64ea05a9bd3addb34bc111decf34de70c30b255d335ef02d465aa2fba8b",
          "git_blob": "9b44ca1f03efa3273fc59d47ac40dad7eb65258a"
        },
        "selected_projection_delta": {
          "bytes": 2766,
          "sha256": "2b130affa143345baba4a0dc552ddc90b01ff3364ef1de624dc7b4778407a1dd",
          "git_blob": "5002114f5e4a0665c187d2153cd333d1de0766ae"
        },
        "original_fffd_binding": {
          "bytes": 11544,
          "sha256": "e7926ebb6d2be7e8a9b54ccce76be78b5b6a53fcd511ad8aef7d89b75a5ba53a",
          "git_blob": "df9bec1cfd45cf91b184a3ad0309493dfd62b00b"
        },
        "original_bb74_binding": {
          "bytes": 12410,
          "sha256": "1661c06cd5c8620a327a07a15695aa223a98d15c43d7d35324dc5c4012b288a6",
          "git_blob": "3dbc1d77605110a4ebcd89426931d77bbbe50dc1"
        },
        "original_target_1_custody": {
          "bytes": 81984,
          "sha256": "b6cb2273fdc6553c958bb2ad858b859b23926e91edac206f895dae970a51c3aa",
          "git_blob": "a9a614b29a61f993f428f289d99baa98972d3368"
        },
        "original_target_2_custody": {
          "bytes": 79734,
          "sha256": "efa64e29e1965f0b406d22e9c78c586053ce743678caf6ddf20003adf6203c16",
          "git_blob": "251295f0c0f2994709d7805fb74d5321a64d9b6b"
        },
        "original_target_3_custody": {
          "bytes": 81372,
          "sha256": "f61e0145488f7e4f3eafc2411578038cacf3ee7a3de660a1a650301a69d5e574",
          "git_blob": "e3613fd2157e2ec7cce7b0159708446d9b87cc64"
        },
        "original_target_4_custody": {
          "bytes": 94135,
          "sha256": "ab02d1c8f167381ff9aef9f872ac91b849b5c9fbe0dff46ffa88345a622c3183",
          "git_blob": "d9059c427a1d8fecea0a96c9abeb6f901bb11368"
        },
        "original_target_5_custody": {
          "bytes": 82014,
          "sha256": "25de18d84f556da5a63d3ac533504599418b5d5b9b7a67fc70fe8234c6fa9126",
          "git_blob": "0321cf05557a8bdbfb5fc1737bd4440ccec2a22b"
        },
        "original_target_6_custody": {
          "bytes": 99619,
          "sha256": "0c0510dd3aeab835d97a67b10674e21cd6b127073a897d9d7a05c174b5ffb000",
          "git_blob": "6581018e0c8e1a88ea265907b7ec8ed61768f13a"
        }
      },
      "zero_entry_control_flow": "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
      "original_binding_run_id_preserved_as_string": true,
      "original_failure_status_preserved": true,
      "current_dependency_plan": [
        {
          "kind": "PLANNED_EARLIER_FRESH_TARGET",
          "module": "P196.OriginalCountObserver.RawPrefixProjection",
          "source": {
            "bytes": 15270,
            "sha256": "7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8",
            "git_blob": "ebc1388c7ac2776911ea7f8224180d89d18bf9fb"
          },
          "target_index": 2,
          "ordered_audits": [
            "P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection",
            "P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base",
            "P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection",
            "P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq"
          ],
          "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
          "required_status": "REQUIRE_FULL_PASS",
          "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
        },
        {
          "kind": "COPIED_EXACT_PROVIDER",
          "module": "P196.OriginalCountObserver.FixedDepthTwoBase",
          "source": {
            "bytes": 80732,
            "sha256": "820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25",
            "git_blob": "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4"
          },
          "object": {
            "bytes": 10125696,
            "sha256": "957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73",
            "git_blob": "c5631b30a3d4e70335f256831aae951725ce3140"
          }
        },
        {
          "kind": "COPIED_EXACT_PROVIDER",
          "module": "P196.OriginalCountObserver.CarryParityFactor",
          "source": {
            "bytes": 2632,
            "sha256": "fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e",
            "git_blob": "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3"
          },
          "object": {
            "bytes": 138056,
            "sha256": "da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4",
            "git_blob": "69282c4052d645096897003ce845112d5831c234"
          }
        }
      ],
      "recursive_continuation": false
    },
    "receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"
  }
]''')

CURRENT17_EXPECTED_RUNTIME = json.loads(r'''{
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
}''')

CURRENT17_BASE_PROVIDER_IDENTITY = json.loads(r'''{
  "bytes": 646222,
  "sha256": "d35790e3b4e333746b106e4c51c55f7c5a60d4fa5972a94087dc67a4e233cb7e",
  "git_blob": "a037b6f10a2d1dd7f961cd69cfe40276bd3e19f0"
}''')

SOURCE_DIAGNOSTICS = json.loads(r'''{
  "manifest": {
    "bytes": 4210,
    "sha256": "e7e69e1fd605add757b6c422d1e17bb1f979c7265a9ea6c48b7e93510a104ded",
    "git_blob": "c4ee169062df716e20cef303c90da31237c93796"
  },
  "source": {
    "bytes": 166824,
    "sha256": "2708c0af6997e8fa068c1f9d42d9659a647a40cdfaebaea2c9b44c180e9d9202",
    "git_blob": "11f662e83c3c16df27b27e6f4b54f593f7ec8532"
  },
  "lines": [
    "#check BaseSize",
    "#check concrete_base_11",
    "#check concrete_base_23",
    "#check concrete_base_35",
    "#check concrete_base_47",
    "#check concrete_base_59",
    "#check concrete_base_71",
    "#check concrete_base_83",
    "#check concrete_base_95",
    "#check concrete_base_107",
    "#check concrete_base_116",
    "#check concrete_base_facts",
    "#check base_116",
    "#check live_45_9",
    "#check one_11_6",
    "#check one_16_3",
    "#check one_30_18",
    "#check symbolic_two_3_13",
    "#check symbolic_two_7_7",
    "#check symbolic_two_11_4",
    "#check symbolic_two_15_7",
    "#check one_38_13",
    "#check child_decoded",
    "#check child_7_7",
    "#check child_15_0",
    "#check child_30_18",
    "#check child_38_13",
    "#check savedLayerTwo_initial",
    "#check two_3_13",
    "#check two_7_7",
    "#check two_11_4",
    "#check two_15_7",
    "#check alias_prefix_certificates",
    "#check full_raw_collision"
  ],
  "positions": [
    {
      "line": 37,
      "text": "#check BaseSize"
    },
    {
      "line": 212,
      "text": "#check concrete_base_11"
    },
    {
      "line": 262,
      "text": "#check concrete_base_23"
    },
    {
      "line": 312,
      "text": "#check concrete_base_35"
    },
    {
      "line": 362,
      "text": "#check concrete_base_47"
    },
    {
      "line": 412,
      "text": "#check concrete_base_59"
    },
    {
      "line": 462,
      "text": "#check concrete_base_71"
    },
    {
      "line": 512,
      "text": "#check concrete_base_83"
    },
    {
      "line": 562,
      "text": "#check concrete_base_95"
    },
    {
      "line": 612,
      "text": "#check concrete_base_107"
    },
    {
      "line": 650,
      "text": "#check concrete_base_116"
    },
    {
      "line": 774,
      "text": "#check concrete_base_facts"
    },
    {
      "line": 1244,
      "text": "#check base_116"
    },
    {
      "line": 1691,
      "text": "#check live_45_9"
    },
    {
      "line": 2235,
      "text": "#check one_11_6"
    },
    {
      "line": 2368,
      "text": "#check one_16_3"
    },
    {
      "line": 2526,
      "text": "#check one_30_18"
    },
    {
      "line": 2675,
      "text": "#check symbolic_two_3_13"
    },
    {
      "line": 2731,
      "text": "#check symbolic_two_7_7"
    },
    {
      "line": 2790,
      "text": "#check symbolic_two_11_4"
    },
    {
      "line": 2846,
      "text": "#check symbolic_two_15_7"
    },
    {
      "line": 2848,
      "text": "#check one_38_13"
    },
    {
      "line": 2861,
      "text": "#check child_decoded"
    },
    {
      "line": 2919,
      "text": "#check child_7_7"
    },
    {
      "line": 2984,
      "text": "#check child_15_0"
    },
    {
      "line": 3098,
      "text": "#check child_30_18"
    },
    {
      "line": 3156,
      "text": "#check child_38_13"
    },
    {
      "line": 3182,
      "text": "#check savedLayerTwo_initial"
    },
    {
      "line": 3208,
      "text": "#check two_3_13"
    },
    {
      "line": 3237,
      "text": "#check two_7_7"
    },
    {
      "line": 3266,
      "text": "#check two_11_4"
    },
    {
      "line": 3295,
      "text": "#check two_15_7"
    },
    {
      "line": 3318,
      "text": "#check alias_prefix_certificates"
    },
    {
      "line": 3347,
      "text": "#check full_raw_collision"
    }
  ],
  "allowed_commands": [
    "check"
  ],
  "excluded_commands": [
    "eval",
    "reduce"
  ]
}''')

COMPILED_PROVIDER_SPECS = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS + CURRENT17_COPIED_PROVIDERS
COLLISION_EVIDENCE_PINS = json.loads(r'''{
  "base_receipt": {
    "bytes": 108479,
    "sha256": "66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7",
    "git_blob": "85c58868786132c25f2b0c821902bd7820fd2c9b"
  },
  "physical_receipt": {
    "bytes": 40354,
    "sha256": "af6b87e3410b13625343524b4ad5797fd0f9eb6416c38625488e1f6d6d236155",
    "git_blob": "816f76d34d6667324c2bd916462c8c51f78bfec9"
  },
  "root_adoption": {
    "bytes": 21275,
    "sha256": "d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e",
    "git_blob": "cfdf42434a16571024baa7395ce68ef7ea2ff844"
  }
}''')
COLLISION_TRANSPORT_EVIDENCE_PINS = json.loads(r'''{
  "base_descriptor": {
    "bytes": 1062,
    "sha256": "073f8b15f929fe27ac1f13e2bc165faa7ccff013dd75c1e5fd8de949a28328d6",
    "git_blob": "c6bcd3fb5c3f2265cef0f496a7fe22a25a041703"
  },
  "base_transport": {
    "bytes": 5446,
    "sha256": "67e9609ef12427ea6e78b7540d97c6216e163ecaacfbe5607253db76c7aef239",
    "git_blob": "67b5c794ca91c6cf188d9677b471c9c2ef0c957b"
  },
  "base_physical": {
    "bytes": 1420,
    "sha256": "591b49bf145962e72494b10f94d22799ed39e50e89ef1a61fcb620474a01df10",
    "git_blob": "0119f92aa7958cc2d9e03bc8bda049e30606ef40"
  },
  "physical_transport": {
    "bytes": 4857,
    "sha256": "5d67d375a81a9fce2b5459044ffc4f40c5c7215bccb791665ad136efc515a831",
    "git_blob": "4420647be2311d0b360f7c4317fc669b4d200b61"
  },
  "physical_physical": {
    "bytes": 1428,
    "sha256": "dc35f0dd73137aab9ad04872b8fab530a8a6ea9c5e0574e4b48321666b50ec99",
    "git_blob": "69e9e4f152ef24df320cece38bc92d7295fb2a6c"
  }
}''')
COLLISION_TRANSPORT_EXPECTATIONS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.FixedDepthTwoBase",
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "descriptor": {
        "bytes": 1062,
        "sha256": "073f8b15f929fe27ac1f13e2bc165faa7ccff013dd75c1e5fd8de949a28328d6",
        "git_blob": "c6bcd3fb5c3f2265cef0f496a7fe22a25a041703"
      },
      "payload": {
        "bytes": 2337224,
        "git_blob": "fe130bd858902d5220a9199959874dad510237e6",
        "sha256": "292832590f2093d244d6ab2b8c9e30efc932dc7147c5c65c0eddf269db63cd00"
      },
      "maximum_decoded_bytes": 10125697
    },
    "receipt_key": "base_transport",
    "physical_key": "base_physical",
    "receipt": {
      "bytes": 5446,
      "sha256": "67e9609ef12427ea6e78b7540d97c6216e163ecaacfbe5607253db76c7aef239",
      "git_blob": "67b5c794ca91c6cf188d9677b471c9c2ef0c957b"
    },
    "physical": {
      "bytes": 1420,
      "sha256": "591b49bf145962e72494b10f94d22799ed39e50e89ef1a61fcb620474a01df10",
      "git_blob": "0119f92aa7958cc2d9e03bc8bda049e30606ef40"
    },
    "current_run": "53196636377",
    "current_head": "05623ca0825dd5d87ec4961d96e783e017bcc8a6",
    "current_attempt": 1,
    "controller": {
      "bytes": 20790,
      "git_blob": "47e7900642019d9c5833bde144e0b2fb8985b907",
      "sha256": "8f22b5c19e62ed4b45d78c82c1454f7d8e3ab5fd748c250dc039f405a9aea50f"
    },
    "manifest": {
      "bytes": 3121,
      "git_blob": "c2c8be905fcd7e46305b1fb54313fd00ad1140da",
      "sha256": "c8c9ffcef6852e9612eddf21f64166118654a0f9fe527091d5b536b53c68d5de"
    },
    "limits": {
      "address_space_bytes": 536870912,
      "chunk_bytes": 16384,
      "cpu_seconds": 60,
      "http_requests": 4,
      "http_seconds": 20,
      "maximum_chunks": 256,
      "members": 16,
      "metadata_bytes": 1048576,
      "signed_redirects": 1,
      "tar_bytes": 16777216,
      "wall_seconds": 180
    },
    "artifact_id": 18422738114,
    "artifact_name": "original196-full-depth-two-collision-six-source-current15-artifact-only-53192185183-target002-compile",
    "outer_archive": {
      "bytes": 2367966,
      "sha256": "3ddd54899e326703030b3e2d9bb3d4f8870a7a215fdde7ebaa6887b347355f03"
    },
    "package": {
      "bytes": 2367804,
      "git_blob": "72dca4fabb851cfa341a6dfa7285519a567d4104",
      "sha256": "bc256dc3d90b94934b8c576d3e5faf944f2ff95c6fbcf1db670b7100a4f0001d"
    },
    "package_member": "target002-compile.tar.gz",
    "extracted_member": "object/P196/OriginalCountObserver/FixedDepthTwoBase.olean",
    "physical_ref": "dc040f517ef9564f4b63f8b52bface369bff57ad",
    "physical_path": "research/checkpoints/original196-fixed-depth-two-base-object-once-zlib-transport01/object/c5631b30a3d4e70335f256831aae951725ce3140.olean.zlib"
  },
  {
    "module": "P196.OriginalCountObserver.FullDepthTwoCountTenObstruction",
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 426408,
        "sha256": "da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be",
        "git_blob": "6f138d29e306b10a1a5e416f5945fd0877570d18"
      }
    },
    "receipt_key": "physical_transport",
    "physical_key": "physical_physical",
    "receipt": {
      "bytes": 4857,
      "sha256": "5d67d375a81a9fce2b5459044ffc4f40c5c7215bccb791665ad136efc515a831",
      "git_blob": "4420647be2311d0b360f7c4317fc669b4d200b61"
    },
    "physical": {
      "bytes": 1428,
      "sha256": "dc35f0dd73137aab9ad04872b8fab530a8a6ea9c5e0574e4b48321666b50ec99",
      "git_blob": "69e9e4f152ef24df320cece38bc92d7295fb2a6c"
    },
    "current_run": "53196657150",
    "current_head": "23dd436b31b007476ed64a27569f6031f78ca7dd",
    "current_attempt": 1,
    "controller": {
      "bytes": 18579,
      "git_blob": "b641e2d323e139825b5aeb7ea5fbf19abe4b8d85",
      "sha256": "04959a89bb76fb34de4c217ef694f861203b4e9f587fc9dd2a2b15ee14273ea8"
    },
    "manifest": {
      "bytes": 2954,
      "git_blob": "b0f150c9cbc9a0c94b29f292e9116a074eab6701",
      "sha256": "7a7219d7a844f342ebc26701049cdd35e9f56f56b33b8efb460d0f6d63996073"
    },
    "limits": {
      "address_space_bytes": 536870912,
      "chunk_bytes": 16384,
      "cpu_seconds": 60,
      "http_requests": 4,
      "http_seconds": 20,
      "maximum_chunks": 64,
      "members": 16,
      "metadata_bytes": 1048576,
      "signed_redirects": 1,
      "tar_bytes": 4194304,
      "wall_seconds": 180
    },
    "artifact_id": 18422881582,
    "artifact_name": "original196-full-depth-two-collision-six-source-current15-artifact-only-53192185183-target005-compile",
    "outer_archive": {
      "bytes": 129946,
      "sha256": "d82a24458f6727eabbab76120aa8505bf99a08bbabaf91d6ba01957dc682ddfe"
    },
    "package": {
      "bytes": 129784,
      "git_blob": "96d4bc6ec84fb4f67615e5e2b92b51bd62f9c202",
      "sha256": "432cd29fbda31087f01abd54ce78a292b479f22a64d44999e6a3658419827051"
    },
    "package_member": "target005-compile.tar.gz",
    "extracted_member": "object/P196/OriginalCountObserver/FullDepthTwoCountTenObstruction.olean",
    "physical_ref": "dc040f517ef9564f4b63f8b52bface369bff57ad",
    "physical_path": "research/checkpoints/original196-full-depth-two-count-ten-object-once-transport01/object/P196/OriginalCountObserver/FullDepthTwoCountTenObstruction.olean"
  }
]''')
CONTINUED_SOURCES = TARGET_SOURCES
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_CONTROLLER_BYTES = None
ZERO_ENTRY_POLICY = json.loads(r'''{"schema":"P196_COLLISION_HELD_INFRASTRUCTURE_ZERO_ENTRY_POLICY_V1","status":"PREPARED_EXACT_ORIGINAL_ZERO_ENTRY_POLICY_NO_CURRENT_ENTRY_AUTHORITY","original_run_id":"53231315841","original_job_id":164844842802,"original_head":"d26fe088bb4e83c4966cb6eb60e4be6f45ed73a3","original_workflow_id":477326613,"original_workflow_path":".github/workflows/original196-full-collision-routing-repair-one-source-current20-repair01-artifact-only.yml","original_job_name":"Original196 full collision routing repair one-source current20 repair01 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED","original_terminal_status":"UNENTERED_INFRASTRUCTURE_STOP","original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_FULL_COLLISION_HELD_ZERO_CONTINUATION01_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"original_probe_artifact":18437793128,"original_context_artifact":18437747521,"original_artifact_count":4,"original_admission_accepted":false,"original_admission_failure":"No unique Root create-file admission block exists","pins":{"original_controller":{"bytes":355786,"sha256":"245e4978bf425223d5d9044d0d6250b188e1874925f019aa666b53356a196d26","git_blob":"cb0ab2b1b8467f470a3421e93e719bf371859d93"},"original_manifest":{"bytes":85760,"sha256":"5d8227afbf4ffd3a1cc2a73ea23ab3e74d8620dfbfd86ec8941a17e2b97cee81","git_blob":"a2796f6cc50a04fab831e6695f7b890b610e9f05"},"original_source_catalog":{"bytes":206918,"sha256":"eadb16f87629f07c216f909be711bfb3c253b881c066bc5bb532575313423b66","git_blob":"185282d31638c86b849f1dda9065cf3ed0b44981"},"original_provider_catalog":{"bytes":1181581,"sha256":"ca00efc22b14a3c22cacab6689971232be0ea70f73a2729abbb01fc0d0fe8bb4","git_blob":"47781ddb0fbf9c0f42140bb1ab085ad078574ce2"},"terminal_summary":{"bytes":16739,"sha256":"c35f3e6a2a6a45f6d2d21365d57d4ebd6379be34c58a9281e8bf607cc6bbccbe","git_blob":"771b56109fa31d7d031b115f674a63de3090b8d8"},"terminal_metadata":{"bytes":22106,"sha256":"8a02363cafc2fc10ffba3cac2f0ed5fec7bde82ce61a24633cad76d78c157c13","git_blob":"a9cc670354ccb410f341c57d5a60e5816f99d4e6"},"adoption":{"bytes":1961,"sha256":"13db33bd817069a36f3605070fe91cc5abe3eaf0a6af318d2868112cdade6780","git_blob":"bed93e169accb65977acbd8ebcdb862465e61b22"},"original_creation_custody":{"bytes":91659,"sha256":"b44d40832a0f0b92bdbc3415ebe5d46c38d59ae5f3c38a10c3d92c2492b614aa","git_blob":"3c5d4c37821e7017c8c9c7fb7a10c51c4a841de8"},"original_binding":{"bytes":11145,"sha256":"fcb92f116a3d223b7b4084e686eee349468d2f636b2d50f118e02cb5b40198a5","git_blob":"4aa183a3d99a5a0a3f0f781a04647485cab1c646"},"attempted_raw_admission_parsed":{"bytes":1233,"sha256":"8daf1c695236a2418b16abea0122b4fdc90e9e1134af51d9f001af9919ce1afc","git_blob":"6d0df7cc35542ab70004e4b494065c5161e49a39"},"original_endpoint":{"bytes":126600,"sha256":"81051d1226deeed50f40f7147f154171fecf04466fb7ef227d3590ca2b7dedb9","git_blob":"650b3043033f912e2a63dc30d119087e1d27928e"}},"original_entry_invariant_functions":{"main":{"start_utf8":352063,"end_utf8":355786,"identity":{"bytes":3723,"sha256":"19e9ad6371d9b828f3a6953ed457aee788bc13c9677fc59a36db936b136e2e4a","git_blob":"0ac2ad16e815c65e4436175797510d733f600b99"}},"run_cohort":{"start_utf8":321424,"end_utf8":322221,"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"}},"check_target":{"start_utf8":310463,"end_utf8":319667,"identity":{"bytes":9204,"sha256":"27ecaa612d8f4c201676b02c45980ffe2df510ae47fdab151a89249f29107c5f","git_blob":"cef67a7f6fd55df2ce4f1e4aba487936ec7ff1ca"}},"reserve_original":{"start_utf8":350349,"end_utf8":352063,"identity":{"bytes":1714,"sha256":"c876ef279f5a8df71650acf7032cd2b56735be65243a864326ae251519ee283a","git_blob":"09dc1781b477e9ce743e9d41c3e3f4304907f40d"}},"record_unentered":{"start_utf8":319667,"end_utf8":320990,"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"}},"finish_unentered":{"start_utf8":320990,"end_utf8":321424,"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"}},"await_root_bindings":{"start_utf8":348491,"end_utf8":350349,"identity":{"bytes":1858,"sha256":"4458cfb7cac90411f51a8113a055a616f4c2bdfe289f85fb5699426ccd10174d","git_blob":"37fb7456e489b8c32dff455cc5d35994014ee9ea"}}},"source_contracts":[{"source":{"bytes":166824,"sha256":"2708c0af6997e8fa068c1f9d42d9659a647a40cdfaebaea2c9b44c180e9d9202","git_blob":"11f662e83c3c16df27b27e6f4b54f593f7ec8532"},"module":"P196.OriginalCountObserver.FullDepthTwoCarryCollision","original_target_index":1,"current_target_index":1,"ordered_audits":["P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts","P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates","P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision","P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor"],"original_binding_identity":{"bytes":11145,"sha256":"fcb92f116a3d223b7b4084e686eee349468d2f636b2d50f118e02cb5b40198a5","git_blob":"4aa183a3d99a5a0a3f0f781a04647485cab1c646"},"original_binding_commit":"1db80945ec3c0f86b906018f8dd616fff37bc56a","original_binding_parent":"35e51e93458b7c47a0c38972c09e88fd33b629b3","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/11f662e83c3c16df27b27e6f4b54f593f7ec8532.json","original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53231315841\",\n  \"run_attempt\": 1,\n  \"head\": \"d26fe088bb4e83c4966cb6eb60e4be6f45ed73a3\",\n  \"workflow_id\": 477326613,\n  \"workflow_path\": \".github/workflows/original196-full-collision-routing-repair-one-source-current20-repair01-artifact-only.yml\",\n  \"job_id\": 164844842802,\n  \"job_name\": \"Original196 full collision routing repair one-source current20 repair01 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 85760,\n    \"sha256\": \"5d8227afbf4ffd3a1cc2a73ea23ab3e74d8620dfbfd86ec8941a17e2b97cee81\",\n    \"git_blob\": \"a2796f6cc50a04fab831e6695f7b890b610e9f05\"\n  },\n  \"controller\": {\n    \"bytes\": 355786,\n    \"sha256\": \"245e4978bf425223d5d9044d0d6250b188e1874925f019aa666b53356a196d26\",\n    \"git_blob\": \"cb0ab2b1b8467f470a3421e93e719bf371859d93\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 206918,\n    \"sha256\": \"eadb16f87629f07c216f909be711bfb3c253b881c066bc5bb532575313423b66\",\n    \"git_blob\": \"185282d31638c86b849f1dda9065cf3ed0b44981\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 1181581,\n    \"sha256\": \"ca00efc22b14a3c22cacab6689971232be0ea70f73a2729abbb01fc0d0fe8bb4\",\n    \"git_blob\": \"47781ddb0fbf9c0f42140bb1ab085ad078574ce2\"\n  },\n  \"module\": \"P196.OriginalCountObserver.FullDepthTwoCarryCollision\",\n  \"source\": {\n    \"bytes\": 166824,\n    \"sha256\": \"2708c0af6997e8fa068c1f9d42d9659a647a40cdfaebaea2c9b44c180e9d9202\",\n    \"git_blob\": \"11f662e83c3c16df27b27e6f4b54f593f7ec8532\"\n  },\n  \"ordered_audits\": [\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18437793128,\n  \"initial_context_artifact\": 18437747521,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.WeightedPrefixComputation\",\n      \"source\": {\n        \"bytes\": 11044,\n        \"sha256\": \"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c\",\n        \"git_blob\": \"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\"\n      },\n      \"object\": {\n        \"bytes\": 604192,\n        \"sha256\": \"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\n        \"git_blob\": \"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"\n      }\n    },\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\n      \"source\": {\n        \"bytes\": 48078,\n        \"sha256\": \"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\n        \"git_blob\": \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"\n      },\n      \"object\": {\n        \"bytes\": 5414912,\n        \"sha256\": \"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\n        \"git_blob\": \"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"\n      }\n    },\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction\",\n      \"source\": {\n        \"bytes\": 10488,\n        \"sha256\": \"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d\",\n        \"git_blob\": \"8610cc84df29e818dbf7169ff52bf5093696adf1\"\n      },\n      \"object\": {\n        \"bytes\": 426408,\n        \"sha256\": \"da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be\",\n        \"git_blob\": \"6f138d29e306b10a1a5e416f5945fd0877570d18\"\n      }\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\n    \"52a20d0ab91c4eaf509007603a416f1876ab014e\",\n    \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\n    \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\n    \"8610cc84df29e818dbf7169ff52bf5093696adf1\",\n    \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\n    \"ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df\",\n    \"f3a427d6ce67df47a97ba017262a57f2b4ae0703\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/11f662e83c3c16df27b27e6f4b54f593f7ec8532.json\"\n}\n","original_summary_record":{"container":{"bytes":16739,"sha256":"c35f3e6a2a6a45f6d2d21365d57d4ebd6379be34c58a9281e8bf607cc6bbccbe","git_blob":"771b56109fa31d7d031b115f674a63de3090b8d8"},"json_pointer":"/targets/0","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"current_dependency_plan":[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.WeightedPrefixComputation","source":{"bytes":11044,"sha256":"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c","git_blob":"48e519de0dbdbcdeb43144a855bc56de75e0bb3e"},"object":{"bytes":604192,"sha256":"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259","git_blob":"edf1bb711d6d28fb99224d5562a08e1cece3c9f8"}},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"object":{"bytes":5414912,"sha256":"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c","git_blob":"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb"}},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction","source":{"bytes":10488,"sha256":"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d","git_blob":"8610cc84df29e818dbf7169ff52bf5093696adf1"},"object":{"bytes":426408,"sha256":"da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be","git_blob":"6f138d29e306b10a1a5e416f5945fd0877570d18"}}]}],"current_source_catalog":{"bytes":208413,"sha256":"6633b33afa5f1348ba85f9c6a0e394acdb8d32b375127497449884a8e8aa4eea","git_blob":"e70a26ebedb3e77ec61b1f63a2eabbd7a44ea968"},"current_copy_base":{"bytes":1181581,"sha256":"ca00efc22b14a3c22cacab6689971232be0ea70f73a2729abbb01fc0d0fe8bb4","git_blob":"47781ddb0fbf9c0f42140bb1ab085ad078574ce2"},"current_context_count":20,"current_required_count":20,"current_unused_count":0,"current_donor_count":0,"current_same_run_edges":[],"continued_target_indices":[1],"fresh_target_indices":[],"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Requires distinct control review, Root freeze, unique ACTIVATE push, original create_file success for the new continuation path, exact live old binding, and unchanged source/runtime/providers before native entry."}''')
EXPECTED_ZERO_ENTRY_POLICY = json.loads(r'''{"schema":"P196_COLLISION_HELD_INFRASTRUCTURE_ZERO_ENTRY_POLICY_V1","status":"PREPARED_EXACT_ORIGINAL_ZERO_ENTRY_POLICY_NO_CURRENT_ENTRY_AUTHORITY","original_run_id":"53231315841","original_job_id":164844842802,"original_head":"d26fe088bb4e83c4966cb6eb60e4be6f45ed73a3","original_workflow_id":477326613,"original_workflow_path":".github/workflows/original196-full-collision-routing-repair-one-source-current20-repair01-artifact-only.yml","original_job_name":"Original196 full collision routing repair one-source current20 repair01 artifact-only","original_owner_anchor":8211901373,"original_claim_marker":"ORIGINAL196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED","original_terminal_status":"UNENTERED_INFRASTRUCTURE_STOP","original_binding_schema":"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2","current_binding_schema":"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1","current_admission_schema":"FFBA_ROOT_FULL_COLLISION_HELD_ZERO_CONTINUATION01_ADMISSIONS_V1","continuation_entry_schema":"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1","continuation_receipt_schema":"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1","maximum_continuation_claims_per_source":1,"maximum_total_compiler_entries_per_source":1,"recursive_continuation":false,"old_run_retry":false,"old_global_file_overwrites":0,"global_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entries","continuation_entry_prefix":"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations","per_native_guard_metadata_seconds":60,"original_probe_artifact":18437793128,"original_context_artifact":18437747521,"original_artifact_count":4,"original_admission_accepted":false,"original_admission_failure":"No unique Root create-file admission block exists","pins":{"original_controller":{"bytes":355786,"sha256":"245e4978bf425223d5d9044d0d6250b188e1874925f019aa666b53356a196d26","git_blob":"cb0ab2b1b8467f470a3421e93e719bf371859d93"},"original_manifest":{"bytes":85760,"sha256":"5d8227afbf4ffd3a1cc2a73ea23ab3e74d8620dfbfd86ec8941a17e2b97cee81","git_blob":"a2796f6cc50a04fab831e6695f7b890b610e9f05"},"original_source_catalog":{"bytes":206918,"sha256":"eadb16f87629f07c216f909be711bfb3c253b881c066bc5bb532575313423b66","git_blob":"185282d31638c86b849f1dda9065cf3ed0b44981"},"original_provider_catalog":{"bytes":1181581,"sha256":"ca00efc22b14a3c22cacab6689971232be0ea70f73a2729abbb01fc0d0fe8bb4","git_blob":"47781ddb0fbf9c0f42140bb1ab085ad078574ce2"},"terminal_summary":{"bytes":16739,"sha256":"c35f3e6a2a6a45f6d2d21365d57d4ebd6379be34c58a9281e8bf607cc6bbccbe","git_blob":"771b56109fa31d7d031b115f674a63de3090b8d8"},"terminal_metadata":{"bytes":22106,"sha256":"8a02363cafc2fc10ffba3cac2f0ed5fec7bde82ce61a24633cad76d78c157c13","git_blob":"a9cc670354ccb410f341c57d5a60e5816f99d4e6"},"adoption":{"bytes":1961,"sha256":"13db33bd817069a36f3605070fe91cc5abe3eaf0a6af318d2868112cdade6780","git_blob":"bed93e169accb65977acbd8ebcdb862465e61b22"},"original_creation_custody":{"bytes":91659,"sha256":"b44d40832a0f0b92bdbc3415ebe5d46c38d59ae5f3c38a10c3d92c2492b614aa","git_blob":"3c5d4c37821e7017c8c9c7fb7a10c51c4a841de8"},"original_binding":{"bytes":11145,"sha256":"fcb92f116a3d223b7b4084e686eee349468d2f636b2d50f118e02cb5b40198a5","git_blob":"4aa183a3d99a5a0a3f0f781a04647485cab1c646"},"attempted_raw_admission_parsed":{"bytes":1233,"sha256":"8daf1c695236a2418b16abea0122b4fdc90e9e1134af51d9f001af9919ce1afc","git_blob":"6d0df7cc35542ab70004e4b494065c5161e49a39"},"original_endpoint":{"bytes":126600,"sha256":"81051d1226deeed50f40f7147f154171fecf04466fb7ef227d3590ca2b7dedb9","git_blob":"650b3043033f912e2a63dc30d119087e1d27928e"}},"original_entry_invariant_functions":{"main":{"start_utf8":352063,"end_utf8":355786,"identity":{"bytes":3723,"sha256":"19e9ad6371d9b828f3a6953ed457aee788bc13c9677fc59a36db936b136e2e4a","git_blob":"0ac2ad16e815c65e4436175797510d733f600b99"}},"run_cohort":{"start_utf8":321424,"end_utf8":322221,"identity":{"bytes":797,"sha256":"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866","git_blob":"2015e9d3f24a379edb6ccc87081b0f9ec7931538"}},"check_target":{"start_utf8":310463,"end_utf8":319667,"identity":{"bytes":9204,"sha256":"27ecaa612d8f4c201676b02c45980ffe2df510ae47fdab151a89249f29107c5f","git_blob":"cef67a7f6fd55df2ce4f1e4aba487936ec7ff1ca"}},"reserve_original":{"start_utf8":350349,"end_utf8":352063,"identity":{"bytes":1714,"sha256":"c876ef279f5a8df71650acf7032cd2b56735be65243a864326ae251519ee283a","git_blob":"09dc1781b477e9ce743e9d41c3e3f4304907f40d"}},"record_unentered":{"start_utf8":319667,"end_utf8":320990,"identity":{"bytes":1323,"sha256":"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948","git_blob":"dbcba05f4ca36efc9955988a46ad30e3947e9929"}},"finish_unentered":{"start_utf8":320990,"end_utf8":321424,"identity":{"bytes":434,"sha256":"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b","git_blob":"38b5e14681b1760926633283d3ded66beb532ca1"}},"await_root_bindings":{"start_utf8":348491,"end_utf8":350349,"identity":{"bytes":1858,"sha256":"4458cfb7cac90411f51a8113a055a616f4c2bdfe289f85fb5699426ccd10174d","git_blob":"37fb7456e489b8c32dff455cc5d35994014ee9ea"}}},"source_contracts":[{"source":{"bytes":166824,"sha256":"2708c0af6997e8fa068c1f9d42d9659a647a40cdfaebaea2c9b44c180e9d9202","git_blob":"11f662e83c3c16df27b27e6f4b54f593f7ec8532"},"module":"P196.OriginalCountObserver.FullDepthTwoCarryCollision","original_target_index":1,"current_target_index":1,"ordered_audits":["P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts","P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates","P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision","P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor"],"original_binding_identity":{"bytes":11145,"sha256":"fcb92f116a3d223b7b4084e686eee349468d2f636b2d50f118e02cb5b40198a5","git_blob":"4aa183a3d99a5a0a3f0f781a04647485cab1c646"},"original_binding_commit":"1db80945ec3c0f86b906018f8dd616fff37bc56a","original_binding_parent":"35e51e93458b7c47a0c38972c09e88fd33b629b3","original_global_path":"research/checkpoints/ffba-left-tail-verified52/original_source_entries/11f662e83c3c16df27b27e6f4b54f593f7ec8532.json","original_binding_full_utf8":"{\n  \"schema\": \"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\n  \"status\": \"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"branch\": \"main\",\n  \"run_id\": \"53231315841\",\n  \"run_attempt\": 1,\n  \"head\": \"d26fe088bb4e83c4966cb6eb60e4be6f45ed73a3\",\n  \"workflow_id\": 477326613,\n  \"workflow_path\": \".github/workflows/original196-full-collision-routing-repair-one-source-current20-repair01-artifact-only.yml\",\n  \"job_id\": 164844842802,\n  \"job_name\": \"Original196 full collision routing repair one-source current20 repair01 artifact-only\",\n  \"owner_anchor\": 8211901373,\n  \"claim_marker\": \"ORIGINAL196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED\",\n  \"manifest\": {\n    \"bytes\": 85760,\n    \"sha256\": \"5d8227afbf4ffd3a1cc2a73ea23ab3e74d8620dfbfd86ec8941a17e2b97cee81\",\n    \"git_blob\": \"a2796f6cc50a04fab831e6695f7b890b610e9f05\"\n  },\n  \"controller\": {\n    \"bytes\": 355786,\n    \"sha256\": \"245e4978bf425223d5d9044d0d6250b188e1874925f019aa666b53356a196d26\",\n    \"git_blob\": \"cb0ab2b1b8467f470a3421e93e719bf371859d93\"\n  },\n  \"source_catalog\": {\n    \"bytes\": 206918,\n    \"sha256\": \"eadb16f87629f07c216f909be711bfb3c253b881c066bc5bb532575313423b66\",\n    \"git_blob\": \"185282d31638c86b849f1dda9065cf3ed0b44981\"\n  },\n  \"provider_catalog\": {\n    \"bytes\": 1181581,\n    \"sha256\": \"ca00efc22b14a3c22cacab6689971232be0ea70f73a2729abbb01fc0d0fe8bb4\",\n    \"git_blob\": \"47781ddb0fbf9c0f42140bb1ab085ad078574ce2\"\n  },\n  \"module\": \"P196.OriginalCountObserver.FullDepthTwoCarryCollision\",\n  \"source\": {\n    \"bytes\": 166824,\n    \"sha256\": \"2708c0af6997e8fa068c1f9d42d9659a647a40cdfaebaea2c9b44c180e9d9202\",\n    \"git_blob\": \"11f662e83c3c16df27b27e6f4b54f593f7ec8532\"\n  },\n  \"ordered_audits\": [\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.concrete_base_facts\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.alias_prefix_certificates\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.full_raw_collision\",\n    \"P196.OriginalCountObserver.FullDepthTwoCarryCollision.no_safe_full_raw_signature_factor\"\n  ],\n  \"verification_scope\": \"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\n  \"proof_claim\": \"Exact full raw six-coordinate depth-two/carry/count collision and obstruction to a safe original seed invariant factoring through this particular signature; no literal196 disproof.\",\n  \"max_original_compiler_entries\": 1,\n  \"probe_artifact\": 18437793128,\n  \"initial_context_artifact\": 18437747521,\n  \"direct_project_dependency_plan\": [\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.WeightedPrefixComputation\",\n      \"source\": {\n        \"bytes\": 11044,\n        \"sha256\": \"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c\",\n        \"git_blob\": \"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\"\n      },\n      \"object\": {\n        \"bytes\": 604192,\n        \"sha256\": \"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\n        \"git_blob\": \"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"\n      }\n    },\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\n      \"source\": {\n        \"bytes\": 48078,\n        \"sha256\": \"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\n        \"git_blob\": \"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"\n      },\n      \"object\": {\n        \"bytes\": 5414912,\n        \"sha256\": \"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\n        \"git_blob\": \"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"\n      }\n    },\n    {\n      \"kind\": \"COPIED_EXACT_PROVIDER\",\n      \"module\": \"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction\",\n      \"source\": {\n        \"bytes\": 10488,\n        \"sha256\": \"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d\",\n        \"git_blob\": \"8610cc84df29e818dbf7169ff52bf5093696adf1\"\n      },\n      \"object\": {\n        \"bytes\": 426408,\n        \"sha256\": \"da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be\",\n        \"git_blob\": \"6f138d29e306b10a1a5e416f5945fd0877570d18\"\n      }\n    }\n  ],\n  \"fresh_dependency_policy\": \"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\n  \"excluded_prior_sources\": [\n    \"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\n    \"fa94213c3d10530f50330b157349c529443bee13\",\n    \"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\n    \"6ab2122ed38cae13d168bf7dceae145031444ab2\",\n    \"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\n    \"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\n    \"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\n    \"332ee5edce5b6a054738fc04c453872647254d3a\",\n    \"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\n    \"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\n    \"7698d0102016762e108876bf461522e678d01196\",\n    \"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\n    \"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\n    \"9670e96b77b167c676142e515e626a68fd6b5786\",\n    \"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\n    \"bcdf157c85229fc2f93a9371c5d486a067c04837\",\n    \"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\n    \"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\n    \"737a86354873ae494fc0e5ee69defa255f7d1359\",\n    \"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\n    \"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\n    \"b6801715aaa302bda2ee833019933f91a83f0810\",\n    \"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\n    \"aaac7deb63d005a9235316c82f2adcf680439c60\",\n    \"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\n    \"c16149178a2a264ba17b444c96318e295481724e\",\n    \"6e00d0a1bd535bd72147559d2204b67092647eba\",\n    \"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\n    \"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\n    \"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\n    \"eca14304955da1a39155a9e24ccc9684818708a3\",\n    \"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\n    \"edcce14e0af076c2d5d8c876a9251729c6516537\",\n    \"d94580f2fe56d20132962fc08a72745f004ffe13\",\n    \"6fed135d1314f574562b7ccf6e09a63568a85221\",\n    \"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\n    \"3a45701c54ebb8201a4501f3983a273109fb53cd\",\n    \"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\n    \"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\n    \"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\n    \"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\n    \"6893e564a826aae08160435adfd2130a7749592d\",\n    \"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\n    \"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\n    \"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\n    \"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\n    \"4443e48af386eb948f5a6e3596f19b62d08392ff\",\n    \"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\n    \"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\n    \"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\n    \"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\n    \"6fec82011646e3f36fb2736223d71f4885a35d3a\",\n    \"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\n    \"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\n    \"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\n    \"12d241d49009082da68ddba379f77fc3619f8815\",\n    \"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\n    \"a335a1750fbddf2290e806f30ce25993c86c6fba\",\n    \"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\n    \"976e2a254bce51bed7458ce1b19d361be5be35d3\",\n    \"eda288f1cf28904757933e589eddf70b394b3e1c\",\n    \"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\n    \"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\n    \"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\n    \"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\n    \"798722ed5828721f3a38bc7a512e04758ad6189e\",\n    \"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\n    \"a374e33c8388147f47f32129a546e54163b4c873\",\n    \"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\n    \"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\n    \"2e86b5f3502cae346edf047b015b4e2142486c10\",\n    \"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\n    \"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\n    \"a19644906bf08a267956e5a8df2dbac809db615c\",\n    \"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\n    \"0abe849e07db2c64a6d00143376e28ca54f1e756\",\n    \"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\n    \"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\n    \"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\n    \"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\n    \"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\n    \"782e258924b989674cfe9332626598c2c1c4a127\",\n    \"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\n    \"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\n    \"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\n    \"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\n    \"f428557eb582dfdbc6925dd60b281e16791852d4\",\n    \"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\n    \"db9991b7f5898cd3869e6697e744ae22635cd38c\",\n    \"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\n    \"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\n    \"eb39640d04a0918135fbc1d82389f1fba92dd109\",\n    \"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\n    \"89e95cff67fb524738997c174733d2666ea25b79\",\n    \"0eb4271719492802d0a05c5959af91a69dd622fb\",\n    \"98144c761168f883ca7e32da6e266153fd18fa22\",\n    \"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\n    \"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\n    \"39bb799a00da6c113ebffb1054a754d23b058c5d\",\n    \"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\n    \"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\n    \"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\n    \"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\n    \"d789dc2bdbbac5519006679c2927121971c64155\",\n    \"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\n    \"967a4bef1173586b5349f590443d64dd1c1464d3\",\n    \"2005d037b228ef846acfcfee73f7d4f341829b48\",\n    \"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\n    \"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\n    \"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\n    \"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\n    \"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\n    \"108f198d498187e01db13d67bf91decf2c48dd23\",\n    \"bae048b057b3655f308d70a3a2714025bee2b5f5\",\n    \"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\n    \"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\n    \"32a001ea3bd0359a9048f374b4a99787d29f9026\",\n    \"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\n    \"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\n    \"e73756bf350397a471c4c2c1646daddc21aa0edb\",\n    \"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\n    \"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\n    \"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\n    \"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\n    \"9a24550d2de2a7721d012966a395d3d244a88d6b\",\n    \"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\n    \"da9eff3b22736311c3ce335633a875bfdb211e65\",\n    \"1da8e621ef4539a14761c2170cda665835745d38\",\n    \"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\n    \"358afe43829f10bb0a64179c2eb3875e44a39f61\",\n    \"d27f9d79fb4526557efda01c6de45736e71461f2\",\n    \"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\n    \"52a20d0ab91c4eaf509007603a416f1876ab014e\",\n    \"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\n    \"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\n    \"8610cc84df29e818dbf7169ff52bf5093696adf1\",\n    \"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\n    \"ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df\",\n    \"f3a427d6ce67df47a97ba017262a57f2b4ae0703\"\n  ],\n  \"prior_http403_not_resolved_or_retried\": true,\n  \"root_create_only_file_required\": true,\n  \"global_entry_path\": \"research/checkpoints/ffba-left-tail-verified52/original_source_entries/11f662e83c3c16df27b27e6f4b54f593f7ec8532.json\"\n}\n","original_summary_record":{"container":{"bytes":16739,"sha256":"c35f3e6a2a6a45f6d2d21365d57d4ebd6379be34c58a9281e8bf607cc6bbccbe","git_blob":"771b56109fa31d7d031b115f674a63de3090b8d8"},"json_pointer":"/targets/0","kind":"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"},"current_dependency_plan":[{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.WeightedPrefixComputation","source":{"bytes":11044,"sha256":"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c","git_blob":"48e519de0dbdbcdeb43144a855bc56de75e0bb3e"},"object":{"bytes":604192,"sha256":"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259","git_blob":"edf1bb711d6d28fb99224d5562a08e1cece3c9f8"}},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.FixedDepthTwoImageProjection","source":{"bytes":48078,"sha256":"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396","git_blob":"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"},"object":{"bytes":5414912,"sha256":"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c","git_blob":"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb"}},{"kind":"COPIED_EXACT_PROVIDER","module":"P196.OriginalCountObserver.FullDepthTwoCountTenObstruction","source":{"bytes":10488,"sha256":"2d9bd4f07af73128182c7bce2562337e7c0fbeb91155d9611e5515c1e14b2e9d","git_blob":"8610cc84df29e818dbf7169ff52bf5093696adf1"},"object":{"bytes":426408,"sha256":"da4a904507bab8dc0019462da85f6600bb89022453c20a9d7a7dc96731db02be","git_blob":"6f138d29e306b10a1a5e416f5945fd0877570d18"}}]}],"current_source_catalog":{"bytes":208413,"sha256":"6633b33afa5f1348ba85f9c6a0e394acdb8d32b375127497449884a8e8aa4eea","git_blob":"e70a26ebedb3e77ec61b1f63a2eabbd7a44ea968"},"current_copy_base":{"bytes":1181581,"sha256":"ca00efc22b14a3c22cacab6689971232be0ea70f73a2729abbb01fc0d0fe8bb4","git_blob":"47781ddb0fbf9c0f42140bb1ab085ad078574ce2"},"current_context_count":20,"current_required_count":20,"current_unused_count":0,"current_donor_count":0,"current_same_run_edges":[],"continued_target_indices":[1],"fresh_target_indices":[],"current_paths_absence":"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION","no_new_native_authority":"Requires distinct control review, Root freeze, unique ACTIVATE push, original create_file success for the new continuation path, exact live old binding, and unchanged source/runtime/providers before native entry."}''')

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

def validate_accepted_weighted_originals(available):
    """Check original proof qualification only; do not grant transport availability."""
    if (len(WEIGHTED_PROVIDER_SPECS) != 2
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
            or len(available) != 12
            or available != {p["module"] for p in PROVIDERS["accepted_pairs"]}):
        raise RuntimeError("Weighted originals require the exact validated canonical12 context")
    parent, child = WEIGHTED_PROVIDER_SPECS
    if (parent["module"] in available or child["module"] in available
            or FACTOR_PROVIDER["module"] in available
            or any(i not in available for i in parent["imports"])
            or child["imports"] != [parent["module"]]):
        raise RuntimeError("Weighted original provider order differs")
    pins = {"parent_receipt": parent["qualified_receipt"],
            "child_receipt": child["qualified_receipt"], "root_adoption": parent["root_adoption"]}
    evidence = PROVIDERS["accepted_weighted_original_evidence"]
    if (WEIGHTED_NATIVE_EVIDENCE_PINS != pins or child["root_adoption"] != parent["root_adoption"]
            or set(evidence) != set(pins)):
        raise RuntimeError("Weighted originals require exactly both receipts and Root adoption")
    decoded = {}
    for name, pin in pins.items():
        entry = evidence[name]
        if (set(pin) != {"bytes", "sha256", "git_blob"}
                or set(entry) != {"identity", "full_text"} or entry["identity"] != pin):
            raise RuntimeError("Weighted original evidence identity differs")
        raw = entry["full_text"].encode("utf-8")
        checked(raw, pin, "Accepted weighted original " + name)
        decoded[name] = json.loads(raw)
    a = decoded["root_adoption"]
    if (a["schema"] != "ROOT361_WEIGHTED3_ORIGINAL_FULL_PASS_ADOPTION_V1"
            or a["status"] != "TWO_ORIGINAL_FULL_PASS" or a["repository"] != "taco-jpg/p196-algorithm"
            or type(a["run_id"]) is not int or a["run_id"] != parent["original_run"]
            or type(a["job_id"]) is not int or a["job_id"] != parent["original_job"]
            or type(a["attempt"]) is not int or a["attempt"] != 1 or a["head"] != parent["original_head"]
            or a["original_log_reads"] != 1
            or [v["module"] for v in a["results"]] != [parent["module"], child["module"]]
            or not a["checks"] or any(v["passed"] is not True for v in a["checks"])):
        raise RuntimeError("Exact original weighted adoption differs")
    schemas = ["FFBA_ROOT361_ORIGINAL_TARGET_V1",
               "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"]
    binding_schemas = ["FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
                       "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"]
    binding_statuses = ["ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
                        "ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT"]
    for index, name in enumerate(("parent_receipt", "child_receipt")):
        p, r, adopted = WEIGHTED_PROVIDER_SPECS[index], decoded[name], a["results"][index]
        audits = p["ordered_audits"]
        if (p["original_run"] != a["run_id"] or p["original_job"] != a["job_id"]
                or p["original_head"] != a["head"] or p["original_attempt"] != 1
                or p["original_invocations"] != 1 or p["status"] != PASS
                or p["no_compile"] is not True or p["no_replay"] is not True
                or p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}
                or r["schema"] != schemas[index] or r["module"] != p["module"]
                or r["source"] != p["source"] or r["source_after"] != p["source"]
                or r["object"] != p["object"] or r["imports"] != p["imports"]
                or r["source_catalog_index"] != index or p["source_catalog_index"] != index
                or r["source_commit"] != p["original_head"]
                or type(r["invocations"]) is not int or r["invocations"] != 1
                or r["entry_kind"] != p["original_entry_kind"]
                or r["status"] != PASS or r["verification_status"] != PASS
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or r["source_entry_claim_created"] is not True
                or r["root_original_binding_exists"] is not True or r["root_current_binding_exists"] is not True
                or r["root_original_binding_validated"] is not True
                or r["source_entry_claim_created_by_runner"] is not False
                or r["local_exclusive_intent_created"] is not True
                or r["compile_preserved_before_checker"] is not True
                or r["provider_source_objects_unchanged"] is not True
                or type(r["accepted_provider_compiles"]) is not int or r["accepted_provider_compiles"] != 0
                or type(r["accepted_provider_replays"]) is not int or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(audits)
                or r["expected_imported_axiom_reports"] != len(audits)
                or r["expected_existing_api_type_checks"] != []
                or r["imported_audit_source_utf8"] != p["imported_audit_source_utf8"]
                or not r["object_versions"] or any(v["identity"] != p["object"] for v in r["object_versions"])):
            raise RuntimeError("Original weighted three-gate qualification differs")
        checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Original weighted source")
        audit_source = "import " + p["module"] + "\n\n" + "\n\n".join(
            "#print axioms " + theorem for theorem in audits) + "\n"
        types = r["imported_api_type_checks"]
        if (p["imported_audit_source_utf8"] != audit_source or types["names"] != []
                or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"
                or types["passed"] is not True):
            raise RuntimeError("Original weighted imported audit differs")
        checked(audit_source.encode("utf-8"), types["source"], "Original weighted audit identity")
        if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Original weighted stage set differs")
        for stage in r["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                    or stage["wall_timeout"] is not False):
                raise RuntimeError("Original weighted stage did not pass")
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode("utf-8"), stage[stream + "_identity"], "Weighted " + stream)
        if "replaying " + p["module"] not in r["stages"]["official_checker"]["stdout"]:
            raise RuntimeError("Original weighted checker module differs")
        for key, stage in (("inline_axiom_audit", "compile"),
                           ("imported_axiom_audit", "imported_axiom_audit")):
            audit = audit_output(r["stages"][stage], audits)
            if not audit["passed"] or audit != r[key]:
                raise RuntimeError("Original weighted ordered audit differs")
        runtime = r["runtime_integrity_before"]
        if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
                or runtime["standard_catalog"] != M["standard_object_catalog"]
                or runtime["standard_object_count"] != 1471
                or runtime["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or runtime["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
            raise RuntimeError("Original weighted runtime compatibility differs")
        entry, b = r["original_entry"], r["original_entry"]["binding"]
        if (entry["commit"] != p["original_binding_commit"] or entry["binding_path"] != p["original_binding_path"]
                or entry["binding_identity"] != p["original_binding_identity"]
                or entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
                or entry["repository_write_by_runner"] is not False
                or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
                or b["schema"] != binding_schemas[index] or b["status"] != binding_statuses[index]
                or type(b["run_id"]) is not str or b["run_id"] != str(p["original_run"])
                or b["run_attempt"] != p["original_attempt"] or b["job_id"] != p["original_job"]
                or b["head"] != p["original_head"] or b["module"] != p["module"]
                or b["source"] != p["source"] or b["ordered_audits"] != audits
                or b["max_original_compiler_entries"] != 1 or b["manifest"] != a["manifest"]
                or b["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
            raise RuntimeError("Original weighted entry binding differs")
        if (adopted["source"] != p["source"] or adopted["object"] != p["object"]
                or adopted["receipt"] != p["qualified_receipt"] or adopted["status"] != PASS
                or type(adopted["invocations"]) is not int or adopted["invocations"] != 1
                or adopted["ordered_audits"] != audits
                or adopted["compile_carrier"] != r["compile_carrier"]
                or adopted["final_carrier"] != r["final_carrier"]):
            raise RuntimeError("Root weighted result association differs")
    pr, cr = decoded["parent_receipt"], decoded["child_receipt"]
    copied = {p["module"]: p for p in PROVIDERS["accepted_pairs"]}
    parent_plan = pr["original_entry"]["binding"]["direct_project_dependency_plan"]
    parent_resolved = pr["original_entry"]["resolved_project_providers_before_entry"]
    if len(parent_plan) != len(parent["imports"]) or len(parent_resolved) != len(parent_plan):
        raise RuntimeError("Original weighted parent import plan differs")
    for imported, plan, resolved in zip(parent["imports"], parent_plan, parent_resolved):
        provider = copied[imported]
        if (plan != {"kind": "COPIED_EXACT_PROVIDER", "module": imported,
                     "source": provider["source"], "object": provider["object"]}
                or resolved != dict(plan, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED")):
            raise RuntimeError("Original weighted parent copied dependency differs")
    ce, cb = cr["original_entry"], cr["original_entry"]["binding"]
    plans, resolved = cb["direct_project_dependency_plan"], ce["resolved_project_providers_before_entry"]
    if len(plans) != 1 or len(resolved) != 1:
        raise RuntimeError("Original equality child requires exactly its same-run parent")
    plan, edge = plans[0], resolved[0]
    if (plan["kind"] != "PLANNED_EARLIER_FRESH_TARGET" or plan["module"] != parent["module"]
            or plan["source"] != parent["source"] or plan["target_index"] != 1
            or plan["ordered_audits"] != parent["ordered_audits"]
            or plan["required_status"] != "REQUIRE_FULL_PASS"
            or plan["object_resolution"] != "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
            or any(edge[k] != v for k, v in plan.items()) or edge["object"] != parent["object"]
            or edge["resolution"] != "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"
            or edge["original_binding_commit"] != parent["original_binding_commit"]
            or edge["final_local_receipt"] != parent["qualified_receipt"]
            or edge["compile_carrier"] != pr["compile_carrier"] or edge["final_carrier"] != pr["final_carrier"]):
        raise RuntimeError("Equality child did not consume the exact same-run accepted parent object")
    old, row = ce["original_run_authority"], ce["original_run_authority"]["original_summary_row"]
    bound_old = {
        "run_id": old["original_run_id"], "run_attempt": old["original_binding"]["run_attempt"],
        "head": old["original_head"], "job_id": old["original_job_id"],
        "binding_path": old["original_binding_path"], "binding_identity": old["original_binding_identity"],
        "binding_commit": old["original_binding_commit"], "binding_schema": old["original_binding"]["schema"],
        "summary_record": old["original_summary_record"], "evidence": old["zero_entry_evidence"],
        "original_native_entries": old["original_native_entries"], "status": "UNENTERED_BLOCKED",
    }
    if (bound_old != cb["original_run_authority"]
            or old["schema"] != "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1"
            or old["source"] != child["source"] or old["module"] != child["module"]
            or old["ordered_audits"] != child["ordered_audits"]
            or type(old["original_run_id"]) is not str or old["original_run_id"] != "53160735309"
            or cr["original_run_id"] != old["original_run_id"]
            or type(old["original_native_entries"]) is not int or old["original_native_entries"] != 0
            or type(cr["original_run_source_native_entries"]) is not int or cr["original_run_source_native_entries"] != 0
            or type(ce["original_run_source_invocations"]) is not int or ce["original_run_source_invocations"] != 0
            or old["recursive_continuation"] is not False or cb["recursive_continuation"] is not False
            or ce["recursive_continuation"] is not False or cr["recursive_continuation"] is not False
            or cr["maximum_total_selected_source_native_entries"] != 1
            or ce["maximum_total_selected_source_native_entries"] != 1
            or cb["maximum_total_selected_source_native_entries"] != 1
            or row["module"] != child["module"] or row["source"] != child["source"]
            or row["status"] != "UNENTERED_BLOCKED" or row["verification_status"] is not None
            or type(row["invocations"]) is not int or row["invocations"] != 0 or row["original_entry"] is not None
            or row["blocked_by"] != [parent["module"]] or old["current_dependency_plan"] != plans
            or old["original_binding_run_id_preserved_as_string"] is not True
            or old["original_failure_status_preserved"] is not True
            or old["zero_entry_evidence"]["adoption"] != cr["original_zero_entry_adoption"]):
        raise RuntimeError("Equality child original zero-entry continuation history differs")
    consumed = a["continuation_consumed"]
    if (consumed["source"] != child["source"] or consumed["original_run_id"] != old["original_run_id"]
            or type(consumed["original_entries"]) is not int or consumed["original_entries"] != 0
            or type(consumed["current_entries"]) is not int or consumed["current_entries"] != 1
            or consumed["original_binding"] != old["original_binding_identity"]["git_blob"]
            or consumed["continuation_binding"] != child["original_binding_identity"]["git_blob"]
            or consumed["recursive_continuation"] is not False):
        raise RuntimeError("Root zero-to-one continuation adoption differs")
    guards = cr["continuation_authority_revalidations"]
    expected_labels = {"compile": "target002-compile",
                       "official_checker": "target002-official-checker",
                       "imported_audit": "target002-imported-audit"}
    if set(guards) != set(expected_labels):
        raise RuntimeError("Three original continuation revalidations differ")
    for name, label in expected_labels.items():
        guard = guards[name]
        if (guard["source"] != child["source"] or guard["original_binding"] != old["original_binding_identity"]
                or guard["original_binding_commit"] != old["original_binding_commit"]
                or guard["zero_entry_adoption"] != cr["original_zero_entry_adoption"]
                or guard["continuation_binding"] != child["original_binding_identity"]
                or guard["continuation_commit"] != child["original_binding_commit"]
                or guard["runtime"] != cr["runtime_integrity_before"] or guard["providers_unchanged"] is not True
                or guard["local_exclusive_intent_unchanged"] is not True
                or type(guard["current_run_id"]) is not str or guard["current_run_id"] != str(child["original_run"])
                or guard["current_head"] != child["original_head"] or guard["native_stage_label"] != label
                or guard["process_not_created_before_this_guard"] is not True):
            raise RuntimeError("Original equality continuation gate differs")
    return decoded

def validate_accepted_weighted_transports(original):
    evidence = PROVIDERS["accepted_weighted_transport_evidence"]
    if (set(evidence) != set(WEIGHTED_TRANSPORT_EVIDENCE_PINS)
            or len(WEIGHTED_TRANSPORT_EXPECTATIONS) != 2
            or set(original) != {"parent_receipt", "child_receipt", "root_adoption"}):
        raise RuntimeError("The two accepted weighted objects need their complete original transports")
    decoded = {}
    for name, pin in WEIGHTED_TRANSPORT_EVIDENCE_PINS.items():
        entry = evidence[name]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin:
            raise RuntimeError("An accepted weighted transport evidence identity differs")
        raw = entry["full_text"].encode()
        checked(raw, pin, "Accepted weighted transport " + name)
        decoded[name] = json.loads(raw)
    for index, expected in enumerate(WEIGHTED_TRANSPORT_EXPECTATIONS):
        if expected["provider_index"] != index:
            raise RuntimeError("The accepted weighted transport order differs")
        p = WEIGHTED_PROVIDER_SPECS[index]
        stem = expected["stem"]
        tr = decoded[stem + "_transport"]
        rb = decoded[stem + "_physical"]
        rc = decoded[stem + "_reconstruction"]
        r = original[expected["native_receipt_key"]]
        carrier = r["compile_carrier"]
        member = "object/" + p["module"].replace(".", "/") + ".olean"
        if (p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}
                or r["source"] != p["source"] or r["object"] != p["object"]
                or tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
                or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
                or tr["repository"] != REPO or tr["source"] != p["source"]
                or tr["object"] != p["object"] or tr["controller"] != expected["controller"]
                or tr["manifest"] != expected["frozen_manifest"]
                or tr["original_full_PASS_receipt"] != p["qualified_receipt"]
                or tr["Root_adoption"] != p["root_adoption"]
                or type(tr["original_run"]) is not int or tr["original_run"] != p["original_run"]
                or tr["original_head"] != p["original_head"]
                or tr["artifact_id"] != carrier["artifact_id"] or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != carrier["outer_archive"] or tr["package"] != carrier["package"]
                or tr["package_member"] != carrier["package_member"] or tr["extracted_member"] != member
                or type(tr["current_run"]) is not str or tr["current_run"] != expected["transport_run"]
                or tr["current_head"] != expected["transport_head"]
                or type(tr["current_attempt"]) is not int or tr["current_attempt"] != 1
                or type(tr["chunk_count"]) is not int or tr["chunk_count"] != expected["chunk_count"]
                or tr["chunk_count"] != (p["object"]["bytes"] + 16383) // 16384
                or tr["chunk_bytes"] != 16384 or tr["limits"] != expected["limits"]
                or any(type(tr[k]) is not int or tr[k] != 0 for k in
                       ("compiler_invocations", "checker_invocations", "source_entries", "provider_rebuilds",
                        "original_job_log_endpoint_reads", "repository_mutations", "archive_extractions_to_filesystem",
                        "non_object_tar_file_contents_read", "request_retries"))
                or tr["signed_redirect_authorization_forwarded"] is not False):
            raise RuntimeError("Original weighted-object transport custody differs")
        am = tr["artifact_metadata"]
        if (am["id"] != carrier["artifact_id"] or am["name"] != carrier["artifact_name"]
                or am["expired"] is not False or am["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or am["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or am["workflow_run"]["id"] != p["original_run"]
                or am["workflow_run"]["head_sha"] != p["original_head"]
                or am["workflow_run"]["head_branch"] != "main"
                or am["url"] != "https://api.github.com/repos/" + REPO + "/actions/artifacts/" + str(am["id"])
                or am["archive_download_url"] != am["url"] + "/zip"):
            raise RuntimeError("Original weighted artifact metadata differs")
        req = tr["requests"]
        if (len(req) != 4
                or [x["label"] for x in req] != ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
                or [x["status"] for x in req] != [200, 200, 302, 200]
                or any(x["method"] != "GET" for x in req)
                or any(x["authorization_attached"] is not True for x in req[:3])
                or req[3]["authorization_attached"] is not False
                or req[3]["bytes"] != carrier["outer_archive"]["bytes"]):
            raise RuntimeError("The exact four bounded weighted transport requests differ")
        members = tr["tar_members"]
        hits = [x for x in members if x["name"] == member]
        if (type(tr["tar_bytes"]) is not int or not 0 < tr["tar_bytes"] <= 4194304
                or not 1 <= len(members) <= 16 or len({x["name"] for x in members}) != len(members)
                or hits != [{"bytes": p["object"]["bytes"], "name": member}]):
            raise RuntimeError("The unique bounded original weighted object member differs")
        if (rc["schema"] != "P196_ROOT_EXACT_OBJECT_RECONSTRUCTION_V1"
                or rc["status"] != "COMPLETE_BYTES_CHECKED_RAW_BLOB_CREATED_PHYSICAL_READBACK_PENDING"
                or type(rc["run_id"]) is not int or rc["run_id"] != int(expected["transport_run"])
                or rc["job_id"] != expected["transport_job"] or type(rc["run_attempt"]) is not int
                or rc["run_attempt"] != 1 or rc["head"] != expected["transport_head"]
                or rc["frozen_manifest"] != expected["frozen_manifest"]
                or rc["receipt"] != WEIGHTED_TRANSPORT_EVIDENCE_PINS[stem + "_transport"]
                or rc["object"] != p["object"] or rc["chunk_count"] != expected["chunk_count"]
                or rc["original_transport_log"] != expected["original_transport_log"]
                or rc["one_based_exact_indices"] is not True or rc["all_chunks_full_SHA256_checked"] is not True
                or rc["full_object_SHA256_and_Git_identity_checked"] is not True
                or rc["exact_raw_blob_create_response"]["isError"] is not False
                or rc["exact_raw_blob_create_response"]["structuredContent"]["sha"] != p["object"]["git_blob"]
                or rc["object_path"] != expected["path"]
                or type(rc["proof_credit_added"]) is not int or rc["proof_credit_added"] != 0
                or not rc["checks"] or any(x["passed"] is not True for x in rc["checks"])):
            raise RuntimeError("Original weighted-object full reconstruction differs")
        if (rb["schema"] != "P196_EXACT_RAW_OBJECT_PHYSICAL_READBACK_V1"
                or rb["status"] != "FULL_BASE64_FILE_READBACK_EXACT"
                or rb["repository"] != REPO or rb["commit"] != expected["publication"]
                or rb["parent"] != expected["publication_parent"] or rb["path"] != expected["path"]
                or rb["request"] != {"repository_full_name": REPO, "path": expected["path"],
                                     "ref": expected["publication"], "encoding": "base64"}
                or rb["returned_sha"] != p["object"]["git_blob"] or rb["returned_encoding"] != "base64"
                or rb["complete_decoded_identity"] != p["object"]
                or rb["all_original_reconstructed_bytes_equal"] is not True
                or rb["reconstruction"] != WEIGHTED_TRANSPORT_EVIDENCE_PINS[stem + "_reconstruction"]
                or rb["transport_receipt"] != WEIGHTED_TRANSPORT_EVIDENCE_PINS[stem + "_transport"]
                or rb["original_transport_log"] != expected["original_transport_log"]
                or type(rb["original_run"]) is not int or rb["original_run"] != int(expected["transport_run"])
                or rb["original_job"] != expected["transport_job"] or type(rb["original_attempt"]) is not int
                or rb["original_attempt"] != 1 or rb["no_new_proof_credit"] is not True):
            raise RuntimeError("Accepted weighted-object full physical readback differs")
    return decoded

def validate_accepted_factor(available):
    if (PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
            or FACTOR_PROVIDER["module"] in available
            or any(i not in available for i in FACTOR_PROVIDER["imports"])):
        raise RuntimeError("The accepted carry factor is not the exact additional copied provider")
    evidence = PROVIDERS["accepted_factor_evidence"]
    if set(evidence) != set(FACTOR_EVIDENCE_PINS):
        raise RuntimeError("The accepted factor needs its exact qualification and transport evidence")
    decoded = {}
    for name, pin in FACTOR_EVIDENCE_PINS.items():
        entry = evidence[name]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin:
            raise RuntimeError("An accepted-factor evidence identity differs")
        raw = entry["full_text"].encode()
        checked(raw, pin, "Accepted carry factor " + name)
        decoded[name] = json.loads(raw)
    r, a = decoded["native_receipt"], decoded["root_adoption"]
    p = FACTOR_PROVIDER
    if (r["module"] != p["module"] or r["source"] != p["source"]
            or r["source_after"] != p["source"] or r["object"] != p["object"]
            or r["imports"] != p["imports"] or r["invocations"] != 1
            or r["status"] != PASS or r["verification_status"] != PASS
            or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
            or r["source_entry_claim_created"] is not True
            or r["root_original_binding_validated"] is not True
            or r["compile_preserved_before_checker"] is not True
            or r["provider_source_objects_unchanged"] is not True
            or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
            or r["expected_public_theorem_audits"] != 3
            or r["expected_imported_axiom_reports"] != 3
            or r["expected_existing_api_type_checks"] != []
            or r["imported_audit_source_utf8"] != p["imported_audit_source_utf8"]
            or not r["object_versions"]
            or any(v["identity"] != p["object"] for v in r["object_versions"])):
        raise RuntimeError("Original carry-factor three-gate qualification differs")
    checked(r["exact_source_utf8"].encode(), p["source"], "Original factor full source")
    if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original factor verification stage set differs")
    for stage in r["stages"].values():
        if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                or stage["exit_code"] != 0 or stage["wall_timeout"]):
            raise RuntimeError("Original factor stage did not pass")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode(), stage[stream + "_identity"], "Original factor " + stream)
    if "replaying " + p["module"] not in r["stages"]["official_checker"]["stdout"]:
        raise RuntimeError("Original factor checker did not report its exact module")
    for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
        audit = audit_output(r["stages"][stage], p["ordered_audits"])
        if not audit["passed"] or audit != r[key]:
            raise RuntimeError("Original factor exact ordered audits differ")
    runtime = r["runtime_integrity_before"]
    if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
            or runtime["standard_catalog"] != M["standard_object_catalog"]
            or runtime["standard_object_count"] != 1471
            or runtime["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or runtime["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Original factor runtime compatibility differs")
    hits = [v for v in a["results"] if v["module"] == p["module"]]
    if (a["run_id"] != p["original_run"] or a["head"] != p["original_head"] or a["attempt"] != 1
            or len(hits) != 1 or hits[0]["source"] != p["source"] or hits[0]["object"] != p["object"]
            or hits[0]["receipt"] != p["qualified_receipt"] or hits[0]["status"] != PASS
            or hits[0]["invocations"] != 1 or hits[0]["ordered_audits"] != p["ordered_audits"]):
        raise RuntimeError("Root original carry-factor adoption differs")
    tr, rb = decoded["transport_receipt"], decoded["full_binary_readback"]
    carrier = r["compile_carrier"]
    if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            or tr["source"] != p["source"] or tr["object"] != p["object"]
            or tr["controller"] != FACTOR_TRANSPORT_CONTROLLER
            or tr["original_full_PASS_receipt"] != p["qualified_receipt"]
            or tr["Root_adoption"] != p["root_adoption"]
            or tr["original_run"] != p["original_run"] or tr["original_head"] != p["original_head"]
            or tr["artifact_id"] != carrier["artifact_id"] or tr["artifact_name"] != carrier["artifact_name"]
            or tr["outer_archive"] != carrier["outer_archive"] or tr["package"] != carrier["package"]
            or tr["package_member"] != carrier["package_member"]
            or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
            or tr["current_attempt"] != 1 or tr["chunk_count"] != 9 or tr["chunk_bytes"] != 16384
            or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations", "source_entries",
                   "provider_rebuilds", "original_job_log_endpoint_reads", "repository_mutations",
                   "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"))
            or tr["signed_redirect_authorization_forwarded"] is not False):
        raise RuntimeError("Exact successful factor transport custody differs")
    if (not 3 <= len(tr["requests"]) <= 4
            or [x["label"] for x in tr["requests"][:3]] != ["activation_commit", "artifact_metadata", "artifact_zip"]
            or any(x["method"] != "GET" for x in tr["requests"])
            or tr["requests"][0]["status"] != 200 or tr["requests"][1]["status"] != 200
            or any(x["authorization_attached"] is not True for x in tr["requests"][:3])):
        raise RuntimeError("Factor transport request history differs")
    if len(tr["requests"]) == 4:
        final = tr["requests"][3]
        if (tr["requests"][2]["status"] not in (301, 302, 303, 307, 308)
                or final["label"] != "signed_artifact_zip" or final["status"] != 200
                or final["authorization_attached"] is not False):
            raise RuntimeError("Factor transport redirect custody differs")
    elif tr["requests"][2]["status"] != 200:
        raise RuntimeError("Factor transport direct download did not pass")
    if (rb["schema"] != "ROOT361_EXACT_ORIGINAL_CARRY_BINARY_READBACK_V1"
            or rb["status"] != "RAW_OBJECT_FULL_PHYSICAL_READBACK_PASS"
            or rb["readback_encoding"] != "base64" or rb["object"] != p["object"]
            or rb["transport_receipt"] != FACTOR_EVIDENCE_PINS["transport_receipt"]
            or rb["canonical_base64_characters"] != 4 * ((p["object"]["bytes"] + 2) // 3)
            or rb["readback_full_characters"] < rb["canonical_base64_characters"]
            or rb["complete_base64_equal"] is not True
            or rb["independent_raw_byte_hashes_match"] is not True
            or rb["original_PASS_receipt"] != p["qualified_receipt"]
            or rb["publication"] != "674365b576d4d96377f90caad768185ae1cc5ab7"
            or rb["path"] != "research/checkpoints/original196-carry-factor-object-once-transport01/object/P196/OriginalCountObserver/CarryParityFactor.olean"
            or rb["original_artifact_downloads"] != 1 or rb["new_transport_log_reads"] != 1
            or rb["accepted_rebuilds"] != 0 or rb["proof_executions"] != 0
            or rb["original_proof_log_reads"] != 0):
        raise RuntimeError("Factor full binary readback qualification differs")
    return decoded

def validate_accepted_collision_originals(available):
    """Validate the two original PASS records; transport remains a separate gate."""
    keys = {"module", "source", "object", "imports",
            "original_target_index", "original_receipt"}
    order = [
        "P196.OriginalCountObserver.CorrelatedPredecessors",
        "P196.OriginalCountObserver.CorrelatedPredecessorEquality",
        "P196.OriginalCountObserver.CarryParityFactor",
        "P196.OriginalCountObserver.FixedDepthTwoBase",
        "P196.OriginalCountObserver.FullDepthTwoCountTenObstruction",
    ]
    if PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS:
        raise RuntimeError("The full compiled-provider order differs")
    rows = PROVIDERS["compiled_proof_providers"][:5]
    copied = {p["module"]: p for p in PROVIDERS["accepted_pairs"]}
    if (len(COLLISION_PROVIDER_SPECS) != 2 or len(rows) != 5
            or [p["module"] for p in rows] != order
            or len(copied) != 12 or len(available) != 15
            or available != set(copied) | set(order[:3])
            or any(set(p) != keys for p in COLLISION_PROVIDER_SPECS)
            or [p["module"] for p in COLLISION_PROVIDER_SPECS] != order[3:]
            or [p["original_target_index"] for p in COLLISION_PROVIDER_SPECS] != [2, 5]):
        raise RuntimeError("Collision originals require the exact validated current15 context")
    for p, row in zip(COLLISION_PROVIDER_SPECS, rows[3:]):
        if (any(row[k] != p[k] for k in ("module", "source", "object", "imports"))
                or row["original_receipt"] != p["original_receipt"]
                or p["module"] in available or any(i not in available for i in p["imports"])
                or type(p["original_target_index"]) is not int):
            raise RuntimeError("Collision original provider association differs")
    pins = {
        "base_receipt": COLLISION_PROVIDER_SPECS[0]["original_receipt"],
        "physical_receipt": COLLISION_PROVIDER_SPECS[1]["original_receipt"],
        "root_adoption": {
            "bytes": 21275,
            "sha256": "d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e",
            "git_blob": "cfdf42434a16571024baa7395ce68ef7ea2ff844",
        },
    }
    evidence = PROVIDERS["accepted_collision_original_evidence"]
    if COLLISION_EVIDENCE_PINS != pins or set(evidence) != set(pins):
        raise RuntimeError("Collision originals require exactly both receipts and Root adoption")
    decoded = {}
    for name, pin in pins.items():
        entry = evidence[name]
        if (set(pin) != {"bytes", "sha256", "git_blob"}
                or set(entry) != {"identity", "full_text"} or entry["identity"] != pin):
            raise RuntimeError("Collision original evidence identity differs")
        raw = entry["full_text"].encode("utf-8")
        checked(raw, pin, "Accepted collision original " + name)
        decoded[name] = json.loads(raw)
    passed = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
    adoption = decoded["root_adoption"]
    if (adoption["schema"] != "ROOT361_NATIVE_SIX_PARTIAL_ADOPTION_V1"
            or adoption["status"] != "ADOPT_TWO_FULL_PASS_PRESERVE_TWO_REJECTIONS_TWO_UNENTERED"
            or type(adoption["run_id"]) is not int or adoption["run_id"] != 53192185183
            or type(adoption["job_id"]) is not int or adoption["job_id"] != 164719864448
            or type(adoption["run_attempt"]) is not int or adoption["run_attempt"] != 1
            or adoption["head"] != "63bde8be6331babdc23a702813b3567f464e534c"
            or [r["target"] for r in adoption["adopted"]] != [2, 5]
            or [r["module"] for r in adoption["adopted"]] != order[3:]
            or adoption["accepted_receipts"] != [pins["base_receipt"], pins["physical_receipt"]]
            or adoption["check_count"] != 55 or len(adoption["checks"]) != 55
            or any(c["passed"] is not True for c in adoption["checks"])
            or [r["source"]["git_blob"] for r in adoption["rejected"]] != [
                "52a20d0ab91c4eaf509007603a416f1876ab014e",
                "595341b060a99fa758a1d9ccd1f08f0e79ccc003"]
            or [r["source"]["git_blob"] for r in adoption["unentered"]] != [
                "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c",
                "bb74ce90df3360b483ac3db167bcdabd4175ba3e"]
            or any(type(r["invocations"]) is not int or r["invocations"] != 0
                   or r["status"] != "UNENTERED_BLOCKED"
                   or r["verification_status"] is not None or r["original_entry"] is not None
                   for r in adoption["unentered"])):
        raise RuntimeError("Exact original SIX partial adoption differs")
    audit_names = [
        ["P196.OriginalCountObserver.FixedDepthTwoBase.observer"],
        [
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.seed_is_original196",
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.terminal_is_original_bad",
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.one_switch_impossible",
            "Agent107.FoldedTransducer.FullDepthTwoCountTenObstruction.necessary_switch_separation",
        ],
    ]
    original_bindings = [
        ("d869115f6e264e489775b71a73ed6ea73043b293",
         {"bytes": 9367,
          "sha256": "846d4c08c097c34f4f7b16bef78e9f800a516c118622cc6e4a5f9c8d31b33d7f",
          "git_blob": "fbe76938ff7a0d0b1f4d89486eb9da81ff742fcb"}),
        ("c6b10383cd8087fe2945a795e3a7c2be85415281",
         {"bytes": 9732,
          "sha256": "4d948692cba6462cea1f1de8e78c8c5d7e5fdadbfd7fa95c9781584dc79fe657",
          "git_blob": "58f3264f5ffa0597433c79044ef50ebbbba7a74f"}),
    ]
    for i, name in enumerate(("base_receipt", "physical_receipt")):
        p, r, adopted = COLLISION_PROVIDER_SPECS[i], decoded[name], adoption["adopted"][i]
        audits = audit_names[i]
        if (r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1" or r["module"] != p["module"]
                or r["source"] != p["source"] or r["source_after"] != p["source"]
                or r["object"] != p["object"] or r["imports"] != p["imports"]
                or type(r["source_catalog_index"]) is not int
                or r["source_catalog_index"] != p["original_target_index"] - 1
                or r["source_commit"] != adoption["head"]
                or r["input_manifest"] != adoption["manifest"]
                or type(r["invocations"]) is not int or r["invocations"] != 1
                or r["status"] != passed or r["verification_status"] != passed
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or r["source_entry_claim_created"] is not True
                or r["root_original_binding_exists"] is not True
                or r["root_original_binding_validated"] is not True
                or r["source_entry_claim_created_by_runner"] is not False
                or r["local_exclusive_intent_created"] is not True
                or r["compile_preserved_before_checker"] is not True
                or r["provider_source_objects_unchanged"] is not True
                or type(r["accepted_provider_compiles"]) is not int or r["accepted_provider_compiles"] != 0
                or type(r["accepted_provider_replays"]) is not int or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(audits)
                or r["expected_imported_axiom_reports"] != len(audits)
                or r["expected_existing_api_type_checks"] != []
                or not r["object_versions"]
                or any(v["identity"] != p["object"] for v in r["object_versions"])):
            raise RuntimeError("Original collision three-gate qualification differs")
        checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Original collision source")
        literal_imports = [line[7:] for line in r["exact_source_utf8"].splitlines()
                           if line.startswith("import ")]
        if literal_imports != p["imports"]:
            raise RuntimeError("Original collision literal imports differ")
        audit_source = "import " + p["module"] + "\n\n" + "\n\n".join(
            "#print axioms " + theorem for theorem in audits) + "\n"
        types = r["imported_api_type_checks"]
        if (r["imported_audit_source_utf8"] != audit_source or types["names"] != []
                or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"
                or types["passed"] is not True):
            raise RuntimeError("Original collision imported audit differs")
        checked(audit_source.encode("utf-8"), types["source"], "Original collision audit identity")
        if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Original collision stage set differs")
        for stage in r["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                    or stage["wall_timeout"] is not False):
                raise RuntimeError("Original collision stage did not pass")
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode("utf-8"), stage[stream + "_identity"],
                        "Original collision " + stream)
        if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
            raise RuntimeError("Original collision checker module differs")
        axioms = ["propext"] if i == 0 else []
        expected_audit = {
            "passed": True,
            "reports": [{"name": theorem, "axioms": axioms} for theorem in audits],
            "expected": audits,
        }
        audit_stdout = "".join(
            "'" + theorem + "' depends on axioms: [propext]\n" if i == 0 else
            "'" + theorem + "' does not depend on any axioms\n" for theorem in audits)
        if (r["inline_axiom_audit"] != expected_audit
                or r["imported_axiom_audit"] != expected_audit
                or r["stages"]["compile"]["stdout"] != audit_stdout
                or r["stages"]["imported_axiom_audit"]["stdout"] != audit_stdout):
            raise RuntimeError("Original collision exact ordered axioms differ")
        runtime = r["runtime_integrity_before"]
        if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
                or runtime["standard_object_count"] != 1471
                or runtime["standard_catalog"]["git_blob"] != "c61513526f4dbc8d56dbc2e006df20a49d046dfc"
                or runtime["lean_sha256"] != "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
                or runtime["checker_identity"]["git_blob"] != "a7fa18115acdb60eb49cd24ca18c66b7f6222b4d"):
            raise RuntimeError("Original collision runtime qualification differs")
        entry, binding = r["original_entry"], r["original_entry"]["binding"]
        path = ("research/checkpoints/ffba-left-tail-verified52/original_source_entries/"
                + p["source"]["git_blob"] + ".json")
        if (entry["commit"] != original_bindings[i][0]
                or entry["binding_identity"] != original_bindings[i][1]
                or entry["binding_path"] != path or entry["created_by_this_controller"] is not False
                or entry["readback_complete"] is not True or entry["repository_write_by_runner"] is not False
                or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
                or binding["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
                or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
                or binding["repository"] != "taco-jpg/p196-algorithm"
                or type(binding["run_id"]) is not str or binding["run_id"] != str(adoption["run_id"])
                or type(binding["run_attempt"]) is not int or binding["run_attempt"] != 1
                or binding["job_id"] != adoption["job_id"] or binding["head"] != adoption["head"]
                or binding["module"] != p["module"] or binding["source"] != p["source"]
                or binding["ordered_audits"] != audits or binding["manifest"] != adoption["manifest"]
                or binding["max_original_compiler_entries"] != 1
                or binding["fresh_dependency_policy"] !=
                   "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
            raise RuntimeError("Original collision entry binding differs")
        plans = binding["direct_project_dependency_plan"]
        resolved = entry["resolved_project_providers_before_entry"]
        if len(plans) != len(p["imports"]) or len(resolved) != len(plans):
            raise RuntimeError("Original collision direct-import plan differs")
        for imported, plan, edge in zip(p["imports"], plans, resolved):
            provider = copied[imported]
            wanted = {"kind": "COPIED_EXACT_PROVIDER", "module": imported,
                      "source": provider["source"], "object": provider["object"]}
            if plan != wanted or edge != dict(wanted, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"):
                raise RuntimeError("Original collision copied prerequisite differs")
        if (adopted["target"] != p["original_target_index"] or adopted["module"] != p["module"]
                or adopted["source"] != p["source"] or adopted["object"] != p["object"]
                or adopted["audits"] != audits or adopted["status"] != passed
                or adopted["compile_carrier"] != r["compile_carrier"]
                or adopted["final_carrier"] != r["final_carrier"]
                or any(r[k]["immutable_overwrite"] is not False
                       for k in ("compile_carrier", "final_carrier"))):
            raise RuntimeError("Root collision result association differs")
    return decoded


def validate_accepted_collision_transports(original):
    """Bind exact transport and physical readback; no proof credit is added."""
    evidence = PROVIDERS["accepted_collision_transport_evidence"]
    if (set(evidence) != set(COLLISION_TRANSPORT_EVIDENCE_PINS)
            or len(COLLISION_TRANSPORT_EXPECTATIONS) != 2
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS):
        raise RuntimeError("Exact collision transport evidence or provider order differs")
    decoded = {}
    for name, pin in COLLISION_TRANSPORT_EVIDENCE_PINS.items():
        entry = evidence[name]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin:
            raise RuntimeError("Collision transport evidence pin differs")
        raw = entry["full_text"].encode()
        checked(raw, pin, "Complete original collision transport " + name)
        decoded[name] = json.loads(raw)
    descriptor = decoded["base_descriptor"]
    for index, expect in enumerate(COLLISION_TRANSPORT_EXPECTATIONS):
        p = COLLISION_COPIED_PROVIDERS[index]
        tr, physical = decoded[expect["receipt_key"]], decoded[expect["physical_key"]]
        receipt = original["base_receipt" if index == 0 else "physical_receipt"]
        carrier = receipt["compile_carrier"]
        is_base = index == 0
        schema = ("P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1" if is_base
                  else "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1")
        status = ("EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION" if is_base
                  else "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION")
        if (tr["schema"] != schema or tr["status"] != status or tr["repository"] != REPO
                or type(tr["original_run"]) is not int or tr["original_run"] != 53192185183
                or tr["original_head"] != "63bde8be6331babdc23a702813b3567f464e534c"
                or tr["source"] != p["source"] or tr["object"] != p["object"]
                or tr["original_full_PASS_receipt"] != p["original_receipt"]
                or tr["Root_adoption"] != COLLISION_EVIDENCE_PINS["root_adoption"]
                or tr["controller"] != expect["controller"] or tr["manifest"] != expect["manifest"]
                or type(tr["current_run"]) is not str or tr["current_run"] != expect["current_run"]
                or tr["current_head"] != expect["current_head"]
                or type(tr["current_attempt"]) is not int or tr["current_attempt"] != 1
                or tr["current_run"] == str(tr["original_run"]) or tr["current_head"] == tr["original_head"]
                or tr["limits"] != expect["limits"] or p["transport"] != expect["transport"]):
            raise RuntimeError("Collision transport identity or original authority differs")
        for key in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                    "repository_mutations", "original_job_log_endpoint_reads", "request_retries",
                    "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"):
            if type(tr[key]) is not int or tr[key] != 0:
                raise RuntimeError("Collision transport was not proof-free and once-only")
        if (tr["signed_redirect_authorization_forwarded"] is not False
                or not 0 <= tr["elapsed_seconds"] <= 180
                or tr["chunk_bytes"] != 16384 or type(tr["chunk_count"]) is not int
                or not 1 <= tr["chunk_count"] <= expect["limits"]["maximum_chunks"]):
            raise RuntimeError("Collision transport timing, redirect or output boundary differs")
        requests = tr["requests"]
        if (len(requests) != 4
                or [r["label"] for r in requests] != ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
                or [r["method"] for r in requests] != ["GET"] * 4
                or [r["status"] for r in requests] != [200, 200, 302, 200]
                or [r["authorization_attached"] for r in requests] != [True, True, True, False]
                or requests[-1]["bytes"] != expect["outer_archive"]["bytes"]):
            raise RuntimeError("Collision transport exact request/denial/credential history differs")
        metadata = tr["artifact_metadata"]
        if (tr["artifact_id"] != expect["artifact_id"] or tr["artifact_id"] != carrier["artifact_id"]
                or tr["artifact_name"] != expect["artifact_name"] or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != expect["outer_archive"] or tr["outer_archive"] != carrier["outer_archive"]
                or tr["package"] != expect["package"] or tr["package"] != carrier["package"]
                or tr["package_member"] != expect["package_member"] or tr["package_member"] != carrier["package_member"]
                or tr["extracted_member"] != expect["extracted_member"]
                or metadata["id"] != tr["artifact_id"] or metadata["name"] != tr["artifact_name"]
                or metadata["expired"] is not False or metadata["size_in_bytes"] != tr["outer_archive"]["bytes"]
                or metadata["digest"] != "sha256:" + tr["outer_archive"]["sha256"]
                or type(metadata["workflow_run"]["id"]) is not int or metadata["workflow_run"]["id"] != tr["original_run"]
                or metadata["workflow_run"]["head_sha"] != tr["original_head"]
                or metadata["workflow_run"]["head_branch"] != BRANCH):
            raise RuntimeError("Collision original compile carrier association differs")
        members = tr["tar_members"]
        if (not 1 <= len(members) <= 16 or len({m["name"] for m in members}) != len(members)
                or not 0 < tr["tar_bytes"] <= expect["limits"]["tar_bytes"]
                or [m for m in members if m["name"] == tr["extracted_member"]]
                   != [{"bytes": p["object"]["bytes"], "name": tr["extracted_member"]}]):
            raise RuntimeError("Collision bounded unique object extraction differs")
        payload = p["transport"]["payload"]
        if (physical["schema"] != "P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1"
                or physical["repository"] != REPO or physical["ref"] != expect["physical_ref"]
                or physical["path"] != expect["physical_path"] or physical["identity"] != payload
                or physical["encoding"] != "base64" or physical["all_bytes_exact"] is not True
                or physical["original_Pass_object"] != p["object"]
                or physical["transport_receipt"] != expect["receipt"]
                or physical["accepted_original_receipt"] != p["original_receipt"]
                or physical["root_adoption"] != COLLISION_EVIDENCE_PINS["root_adoption"]
                or any(type(physical[k]) is not int or physical[k] != 0
                       for k in ("original_native_log_endpoint_reads", "compiler_invocations", "provider_rebuilds"))):
            raise RuntimeError("Collision exact carrier physical readback differs")
        if is_base:
            if (p["transport"]["kind"] != "BOUNDED_ZLIB_GIT"
                    or p["transport"]["descriptor"] != COLLISION_TRANSPORT_EVIDENCE_PINS["base_descriptor"]
                    or p["transport"]["maximum_decoded_bytes"] != p["object"]["bytes"] + 1
                    or p["transport"]["maximum_decoded_bytes"] != 10125697
                    or descriptor["schema"] != "p196-exact-zlib-object-carrier-v1"
                    or descriptor["algorithm"] != "zlib" or descriptor["object"] != p["object"]
                    or descriptor["compressed"] != payload
                    or descriptor["byte_verification"] != "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"
                    or descriptor["original_full_PASS_receipt"] != p["original_receipt"]
                    or descriptor["Root_adoption"] != COLLISION_EVIDENCE_PINS["root_adoption"]
                    or descriptor["original_path"] != tr["extracted_member"]
                    or descriptor["payload_path"] != "object/" + p["object"]["git_blob"] + ".olean.zlib"
                    or tr["compressed_payload"] != payload
                    or tr["descriptor"] != COLLISION_TRANSPORT_EVIDENCE_PINS["base_descriptor"]
                    or tr["compressed_roundtrip_verified"] is not True
                    or tr["output_transport"] != {"algorithm": "zlib", "kind": "BOUNDED_ZLIB_GIT", "level": 9,
                         "maximum_decoded_bytes": 10125697, "maximum_payload_bytes": 4194304, "wbits": 15}
                    or not 0 < payload["bytes"] <= 4194304):
                raise RuntimeError("Exact bounded Base compressed carrier differs")
        elif p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}:
            raise RuntimeError("Exact physical obstruction raw carrier differs")
        if tr["chunk_count"] != (payload["bytes"] + 16383) // 16384:
            raise RuntimeError("Collision exact emitted payload chunk count differs")
    return decoded



def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def same(a, b):
        return json.dumps(a, sort_keys=True, separators=(",", ":")) == json.dumps(b, sort_keys=True, separators=(",", ":"))
    def require(value, message):
        if not value:
            raise RuntimeError("Collision held-zero continuation: " + message)
    policy = ZERO_ENTRY_POLICY
    require(same(policy, EXPECTED_ZERO_ENTRY_POLICY) and same(policy, M["zero_entry_continuation_policy"]),
            "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
                         "original_provider_catalog", "terminal_summary", "terminal_metadata", "adoption",
                         "original_creation_custody", "original_binding", "attempted_raw_admission_parsed",
                         "original_endpoint"}, "original evidence input set changed")
    values, raw_values = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, name)
        else:
            value, raw = pinned_json(pin, "Collision original zero-entry " + name)
            values[name] = value
        raw_values[name] = raw
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    old_run, old_job, old_head = "53231315841", 164844842802, "d26fe088bb4e83c4966cb6eb60e4be6f45ed73a3"
    source_id = "11f662e83c3c16df27b27e6f4b54f593f7ec8532"
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and tuple(TARGET_SOURCES) == (source_id,) and tuple(CONTINUED_SOURCES) == (source_id,)
            and len(TARGETS) == len(TARGET_SPECS) == len(policy["source_contracts"]) == 1,
            "exact original and current cohort changed")
    require(policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0
            and policy["original_terminal_status"] == "UNENTERED_INFRASTRUCTURE_STOP"
            and policy["original_admission_accepted"] is False
            and policy["fresh_target_indices"] == [] and policy["continued_target_indices"] == [1],
            "zero-entry status, source count, or no-replay policy changed")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, custody, adoption = values["terminal_metadata"], values["original_creation_custody"], values["adoption"]
    binding, attempted = values["original_binding"], values["attempted_raw_admission_parsed"]
    contract, target = policy["source_contracts"][0], TARGETS[0]
    old_target = old_catalog["sources"][0]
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
            and len(old_catalog["sources"]) == 1 and old_catalog["source_count"] == 1,
            "original frozen source and runtime boundary changed")
    require(same(PROVIDERS, old_providers) and same(M["provider_catalog"], pins["original_provider_catalog"])
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and PROVIDERS["count"] == 20 and len(PROVIDERS["accepted_pairs"]) == 12
            and len(PROVIDERS["compiled_proof_providers"]) == 8
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and same(M["source_catalog"], policy["current_source_catalog"])
            and CATALOG["copied_context_count"] == 20 and CATALOG["actual_selected_required_union"] == 20
            and CATALOG["retained_unused_providers"] == 0 and CATALOG["audit_vector"] == [4]
            and CATALOG["selected_target_dependencies"] == policy["current_same_run_edges"] == [],
            "literal twenty copied providers or current source scope changed")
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
            and contract["original_target_index"] == contract["current_target_index"] == 1,
            "the unchanged source, public scope, or original proof review changed")
    checked(target["source_utf8"].encode(), contract["source"], "Unchanged collision source")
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
                    and "-target001-" not in a["name"] for a in artifacts["artifacts"]),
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
            and all(not label.startswith("source-entry/") and not label.startswith("target001") for label in complete)
            and "FFBA_ORIGINAL_TARGET_OUTCOME " not in log and "FFBA_ROOT_BINDINGS_VALIDATED " not in log,
            "original final-summary transport or zero-entry boundary changed")
    require(summary["run_id"] == old_run and summary["head"] == old_head and summary["status"] == "INCOMPLETE"
            and summary["exception_stage"] == "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
            and summary["exception"]["type"] == "RuntimeError"
            and summary["exception"]["message"] == policy["original_admission_failure"]
            and summary["root_bindings"] == {} and summary["accepted_provider_compiles"] == 0
            and summary["accepted_provider_replays"] == 0 and summary["verified_public_theorem_audits"] == 0
            and len(summary["targets"]) == 1, "original terminal zero-entry result changed")
    row = summary["targets"][0]
    require(row["module"] == target["module"] and same(row["source"], target["source"])
            and row["status"] == policy["original_terminal_status"] and row["verification_status"] is None
            and type(row["invocations"]) is int and row["invocations"] == 0
            and row["original_entry"] is None and row["blocked_by"] == [],
            "zero-entry source row changed")
    require(adoption["run_id"] == int(old_run) and adoption["job_id"] == old_job and adoption["head"] == old_head
            and adoption["native_invocations"] == 0 and adoption["root_created_original_global_binding"] is True
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["endpoint"], pins["original_endpoint"])
            and same(adoption["original_creation_custody"], pins["original_creation_custody"])
            and adoption["original_create_commit"] == contract["original_binding_commit"]
            and adoption["held_original_path"] == contract["original_global_path"],
            "Root original zero-entry adoption changed")
    args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
    readback = custody["full_file_readback"]
    require(custody["tool"] == "mcp__codex_apps__github_create_file" and custody["source_git_blob"] == source_id
            and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
            and args["repository_full_name"] == REPO and args["branch"] == BRANCH
            and args["path"] == contract["original_global_path"]
            and args["content"] == contract["original_binding_full_utf8"] == raw_values["original_binding"].decode("utf-8")
            and same(custody["binding"], binding) and same(custody["binding_identity"], pins["original_binding"])
            and same(contract["original_binding_identity"], pins["original_binding"]),
            "supported original create-only arguments or full binding bytes changed")
    require(response.get("isError") is False and set(response["structuredContent"]) == {"commit_sha"}
            and response["structuredContent"]["commit_sha"] == contract["original_binding_commit"] == commit["sha"]
            and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == contract["original_binding_parent"]
            and custody["absence_head"] == contract["original_binding_parent"]
            and len(commit["files"]) == 1 and commit["files"][0]["filename"] == contract["original_global_path"]
            and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == pins["original_binding"]["git_blob"]
            and readback.get("isError") is False and readback["structuredContent"]["content"] == args["content"]
            and readback["structuredContent"]["sha"] == pins["original_binding"]["git_blob"],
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
    require(attempted["run_id"] == old_run and attempted["head"] == old_head
            and same(attempted["manifest"], pins["original_manifest"]) and len(attempted["entries"]) == 1
            and attempted["entries"][0]["source_git_blob"] == source_id
            and attempted["entries"][0]["response"]["commit_sha"] == contract["original_binding_commit"],
            "attempted historical raw block changed")
    current_plan = direct_dependency_plan(target)
    require(same(current_plan, contract["current_dependency_plan"])
            and same(current_plan, binding["direct_project_dependency_plan"])
            and all(p["kind"] == "COPIED_EXACT_PROVIDER" for p in current_plan),
            "same three original accepted direct dependencies changed")
    authority = {
        "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
        "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
        "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
        "original_binding_path": contract["original_global_path"],
        "original_binding_identity": pins["original_binding"], "original_binding_commit": contract["original_binding_commit"],
        "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
        "original_single_added_file_commit": {
            "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
            "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
        "original_commit_verification_provenance": {
            "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins["original_creation_custody"],
            "original_create_file_success_container": pins["original_creation_custody"]},
        "original_owner_admission": {"status": "ATTEMPTED_RAW_BLOCK_NOT_ACCEPTED_BY_ORIGINAL_RUN",
                                     "parsed_raw_block": attempted, "failure": policy["original_admission_failure"]},
        "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
        "original_native_entries": 0, "zero_entry_evidence": pins,
        "zero_entry_control_flow": "EXACT_ORIGINAL_AWAIT_BINDINGS_FAILURE_PRECEDES_SOLE_RUN_COHORT_CALL",
        "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
        "current_dependency_plan": current_plan, "recursive_continuation": False}
    require(len(authority) == 25, "continuation authority shape changed")
    validated = {source_id: authority}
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


def validate_accepted_current17_copies(available):
    if (PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
            or PROVIDERS["accepted_current17_evidence_pins"] != CURRENT17_EVIDENCE_PINS
            or set(available) != {p["module"] for p in PROVIDER_SPECS + WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS}):
        raise RuntimeError("Current17 accepted-copy input boundary differs")
    bank = PROVIDERS["accepted_current17_original_and_transport_evidence"]
    if set(bank) != set(CURRENT17_EVIDENCE_PINS):
        raise RuntimeError("Current17 evidence keys differ")
    decoded = {}
    for key, pin in CURRENT17_EVIDENCE_PINS.items():
        entry = bank[key]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin or not isinstance(entry["full_text"], str):
            raise RuntimeError("Current17 full-text evidence wrapper differs: " + key)
        checked(entry["full_text"].encode(), pin, "Current17 original evidence " + key)
        decoded[key] = json.loads(entry["full_text"])
    adoption = decoded["root_adoption"]
    materialization = decoded["materialization"]
    if (adoption["schema"] != "P196_ROOT361_CURRENT17_TERMINAL_ADOPTION_V1"
            or adoption["status"] != "THREE_FULL_PASS_ADOPTED_ONE_COMPILE_TIMEOUT_RETAINED"
            or adoption["repository"] != REPO or adoption["branch"] != BRANCH
            or adoption["run_id"] != 53201141309 or adoption["job_id"] != 164748337072
            or adoption["run_attempt"] != 1 or adoption["head"] != "01e404d03941df37e7bced42de7004e15fc095a2"
            or adoption["manifest"] != CURRENT17_NATIVE_EXPECTATIONS[0]["input_manifest"]
            or adoption["source_catalog"] != CURRENT17_NATIVE_EXPECTATIONS[0]["source_catalog"]
            or adoption["provider_catalog"] != CURRENT17_BASE_PROVIDER_IDENTITY
            or len(adoption["adopted"]) != 3 or len(adoption["rejected"]) != 1
            or adoption["unentered"] != [] or adoption["inline_public_audits"] != 16
            or adoption["imported_public_audits"] != 16 or adoption["accepted_provider_compiles"] != 0
            or adoption["accepted_provider_replays"] != 0 or adoption["native_source_invocations"] != 4
            or adoption["no_full_collision_theorem_admitted"] is not True):
        raise RuntimeError("Current17 original partial adoption differs")
    if (materialization["schema"] != "P196_CURRENT17_THREE_ACCEPTED_OBJECT_MATERIALIZATION_V1"
            or materialization["status"] != "ALL_THREE_PHYSICAL_CARRIERS_VERIFIED"
            or materialization["original_mathematical_adoption"] != CURRENT17_EVIDENCE_PINS["root_adoption"]["git_blob"]
            or materialization["payload_commit"] != "9467d3918ac88b95debd7e5b9c8a1e8907beea09"
            or len(materialization["rows"]) != 3 or materialization["accepted_source_recompilations"] != 0
            or materialization["new_mathematical_theorems"] != 0
            or materialization["original_proof_endpoint_reads"] != 0 or materialization["source_entries"] != 0):
        raise RuntimeError("Current17 transport materialization differs")
    if (CURRENT17_EXPECTED_RUNTIME["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or CURRENT17_EXPECTED_RUNTIME["standard_catalog"] != M["standard_object_catalog"]
            or CURRENT17_EXPECTED_RUNTIME["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Current17 copied proof runtime is incompatible")
    local_available = set(available)
    for index, (provider, expected) in enumerate(zip(CURRENT17_COPIED_PROVIDERS, CURRENT17_NATIVE_EXPECTATIONS), 1):
        key = provider["evidence_key"]
        receipt = decoded[key + "_native"]
        transport = decoded[key + "_transport"]
        physical = decoded[key + "_physical"]
        row = materialization["rows"][index - 1]
        adopted = adoption["adopted"][index - 1]
        if (provider["module"] in local_available or any(i not in local_available for i in provider["imports"])
                or provider["no_compile"] is not True or provider["no_replay"] is not True
                or provider["original_invocations"] != 1
                or provider["qualified_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_native"]
                or provider["original_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_native"]
                or provider["root_adoption"] != CURRENT17_EVIDENCE_PINS["root_adoption"]):
            raise RuntimeError("Current17 copied module order or qualification differs")
        if (receipt["schema"] != expected["receipt_schema"]
                or receipt["module"] != provider["module"] or receipt["source"] != provider["source"]
                or receipt["source_after"] != provider["source"] or receipt["object"] != provider["object"]
                or receipt["imports"] != provider["imports"] or receipt["invocations"] != 1
                or receipt["status"] != PASS or receipt["verification_status"] != PASS
                or receipt["entry_kind"] != provider["original_entry_kind"] or receipt["entry_kind"] != expected["entry_kind"]
                or receipt["source_commit"] != expected["source_commit"]
                or receipt["source_catalog"] != expected["source_catalog"]
                or receipt["source_catalog_index"] != expected["source_catalog_index"]
                or receipt["input_manifest"] != expected["input_manifest"]
                or receipt["original_catalog_sequence"] != expected["original_catalog_sequence"]
                or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0
                or receipt["source_entry_claim_created_by_runner"] is not False
                or receipt["root_original_binding_validated"] is not True
                or receipt["provider_source_objects_unchanged"] is not True
                or receipt["compile_preserved_before_checker"] is not True
                or receipt["runtime_integrity_before"] != CURRENT17_EXPECTED_RUNTIME
                or receipt["runtime_integrity_after"] != CURRENT17_EXPECTED_RUNTIME):
            raise RuntimeError("Current17 original native acceptance differs")
        checked(receipt["exact_source_utf8"].encode(), provider["source"], provider["module"] + " original accepted source")
        if re.findall(r"^import\s+(\S+)\s*$", receipt["exact_source_utf8"], re.M) != provider["imports"]:
            raise RuntimeError("Current17 literal accepted imports differ")
        names = provider["ordered_audits"]
        if (receipt["expected_public_theorem_audits"] != len(names)
                or receipt["expected_imported_axiom_reports"] != len(names)
                or receipt["expected_existing_api_type_checks"] != []
                or receipt["canonical_new_mathematics_credit"] != 0
                or receipt["imported_audit_source_utf8"] != provider["imported_audit_source_utf8"]
                or receipt["inline_axiom_audit"]["expected"] != names
                or receipt["imported_axiom_audit"]["expected"] != names
                or receipt["imported_api_type_checks"]["names"] != []
                or receipt["imported_api_type_checks"]["passed"] is not True):
            raise RuntimeError("Current17 exact original public audits differ")
        checked(receipt["imported_audit_source_utf8"].encode(), receipt["imported_api_type_checks"]["source"], "Current17 imported audit text")
        if set(receipt["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Current17 original three-process set differs")
        for stage_name in ("compile", "official_checker", "imported_axiom_audit"):
            stage = receipt["stages"][stage_name]
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or stage["exit_code"] != 0 or stage["wall_timeout"] is not False
                    or stage["argv"] != expected["stage_argv"][stage_name]):
                raise RuntimeError("Current17 original process did not actually pass")
            checked(stage["stdout"].encode(), stage["stdout_identity"], "Current17 original stdout")
            checked(stage["stderr"].encode(), stage["stderr_identity"], "Current17 original stderr")
        for stage_name, audit_name in (("compile", "inline_axiom_audit"), ("imported_axiom_audit", "imported_axiom_audit")):
            audited = audit_output(receipt["stages"][stage_name], names)
            if not audited["passed"] or audited != receipt[audit_name]:
                raise RuntimeError("Current17 original exact ordered axiom audit differs")
        versions = receipt["object_versions"]
        if len(versions) != 1 or versions[0]["stage"] != "compile" or versions[0]["identity"] != provider["object"]:
            raise RuntimeError("Current17 same original object version differs")
        entry = receipt["original_entry"]
        if (entry["commit"] != expected["original_entry_commit"]
                or entry["binding_path"] != expected["original_entry_path"]
                or entry["binding_identity"] != expected["original_entry_identity"]
                or entry["binding"]["schema"] != expected["original_entry_schema"]
                or entry["binding"]["source"] != provider["source"]
                or entry["binding"]["ordered_audits"] != names
                or entry["readback_complete"] is not True or entry["created_by_this_controller"] is not False
                or entry["repository_write_by_runner"] is not False
                or entry["once_only_claim_remains_held_on_any_failure"] is not True
                or entry.get("original_run_authority") != expected["original_run_authority"]):
            raise RuntimeError("Current17 original fresh/continuation authority differs")
        if (adopted["target"] != index or adopted["module"] != provider["module"]
                or adopted["source"] != provider["source"] or adopted["object"] != provider["object"]
                or adopted["imports"] != provider["imports"] or adopted["audits"] != names
                or adopted["receipt"] != provider["qualified_receipt"] or adopted["status"] != PASS
                or adopted["compile_carrier"] != expected["compile_carrier"]
                or receipt["compile_carrier"] != expected["compile_carrier"]
                or adopted["final_carrier"] != expected["final_carrier"]
                or receipt["final_carrier"] != expected["final_carrier"]):
            raise RuntimeError("Current17 original adoption does not match the exact native receipt")
        carrier = provider["transport"]
        if (row["key"] != key or row["module"] != provider["module"] or row["source"] != provider["source"]
                or row["object"] != provider["object"] or row["payload"] != carrier["payload"]
                or row["transport_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_transport"]
                or row["physical_receipt"] != CURRENT17_EVIDENCE_PINS[key + "_physical"]
                or row["descriptor"] != carrier.get("descriptor")
                or provider["exact_transport_receipt"] != row["transport_receipt"]
                or provider["full_binary_readback"] != row["physical_receipt"]
                or provider["raw_object_publication"] != {"commit": materialization["payload_commit"], "path": row["payload_path"], "payload": row["payload"]}):
            raise RuntimeError("Current17 exact copied carrier row differs")
        if (transport["repository"] != REPO or transport["source"] != provider["source"]
                or transport["object"] != provider["object"]
                or transport["original_full_PASS_receipt"] != provider["qualified_receipt"]
                or transport["Root_adoption"] != provider["root_adoption"]
                or str(transport["original_run"]) != provider["original_run"]
                or transport["original_head"] != provider["original_head"]
                or str(transport["current_run"]) != str(row["run"])
                or transport["current_head"] != row["head"] or transport["current_attempt"] != 1
                or transport["artifact_id"] != receipt["compile_carrier"]["artifact_id"]
                or transport["artifact_name"] != receipt["compile_carrier"]["artifact_name"]
                or transport["outer_archive"] != receipt["compile_carrier"]["outer_archive"]
                or transport["package"] != receipt["compile_carrier"]["package"]
                or transport["package_member"] != receipt["compile_carrier"]["package_member"]
                or transport["extracted_member"] != "object/" + provider["module"].replace(".", "/") + ".olean"):
            raise RuntimeError("Current17 transport is not the original accepted object")
        for zero in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                     "repository_mutations", "request_retries", "original_job_log_endpoint_reads",
                     "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"):
            if transport[zero] != 0:
                raise RuntimeError("Current17 transport acquired proof or retry credit")
        requests = transport["requests"]
        if (len(requests) != 4 or [q["label"] for q in requests] !=
                ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
                or [q["method"] for q in requests] != ["GET"] * 4
                or [q["status"] for q in requests] != [200, 200, 302, 200]
                or [q["authorization_attached"] for q in requests] != [True, True, True, False]
                or transport["signed_redirect_authorization_forwarded"] is not False
                or transport["limits"]["http_requests"] != 4 or transport["limits"]["signed_redirects"] != 1):
            raise RuntimeError("Current17 original transport HTTP boundary differs")
        if (physical["schema"] != "P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1"
                or physical["status"] != "EXACT_FULL_BYTES_PASS" or physical["repository"] != REPO
                or physical["module"] != provider["module"] or physical["source"] != provider["source"]
                or physical["accepted_object"] != provider["object"] or physical["payload"] != carrier["payload"]
                or physical["carrier_kind"] != carrier["kind"]
                or physical["commit"] != materialization["payload_commit"] or physical["path"] != row["payload_path"]
                or physical["encoding"] != "base64" or physical["full_base64_equal"] is not True
                or physical["full_decoded_payload_identity_checked"] is not True
                or physical["original_acceptance"] != provider["root_adoption"]
                or physical["original_compile_receipt"] != provider["qualified_receipt"]
                or physical["transport_receipt"] != provider["exact_transport_receipt"]
                or physical.get("descriptor") != carrier.get("descriptor") or physical["proof_replays"] != 0):
            raise RuntimeError("Current17 full physical carrier readback differs")
        if carrier["kind"] == "RAW_GIT":
            if (carrier["payload"] != provider["object"]
                    or transport["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
                    or transport["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"):
                raise RuntimeError("Current17 raw carrier qualification differs")
        elif carrier["kind"] == "BOUNDED_ZLIB_GIT":
            descriptor = decoded[key + "_descriptor"]
            if (carrier["descriptor"] != CURRENT17_EVIDENCE_PINS[key + "_descriptor"]
                    or carrier["maximum_decoded_bytes"] != provider["object"]["bytes"] + 1
                    or transport["schema"] != "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1"
                    or transport["status"] != "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"
                    or transport["descriptor"] != carrier["descriptor"]
                    or transport["compressed_payload"] != carrier["payload"]
                    or transport["compressed_roundtrip_verified"] is not True
                    or transport["output_transport"]["kind"] != carrier["kind"]
                    or transport["output_transport"]["algorithm"] != "zlib"
                    or transport["output_transport"]["wbits"] != 15
                    or transport["output_transport"]["maximum_decoded_bytes"] != carrier["maximum_decoded_bytes"]
                    or descriptor["schema"] != "p196-exact-zlib-object-carrier-v1"
                    or descriptor["algorithm"] != "zlib"
                    or descriptor["byte_verification"] != "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"
                    or descriptor["object"] != provider["object"] or descriptor["compressed"] != carrier["payload"]
                    or descriptor["original_full_PASS_receipt"] != provider["qualified_receipt"]
                    or descriptor["Root_adoption"] != provider["root_adoption"]
                    or descriptor["original_path"] != transport["extracted_member"]):
                raise RuntimeError("Current17 bounded compressed carrier differs")
        else:
            raise RuntimeError("Unreviewed current17 copied carrier")
        local_available.add(provider["module"])
    old = decoded["timeout_receipt"]
    failed = old["stages"]["compile"]
    rejection = adoption["rejected"][0]
    if (old["source"] != TARGET_SPECS[0]["predecessor"]["prior_consumed_history"]["source"]
            or old["source"]["git_blob"] not in EXCLUDED_PRIOR_SOURCES
            or old["source"]["git_blob"] in TARGET_SOURCES
            or old["status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED" or old["invocations"] != 1
            or set(old["stages"]) != {"compile"} or failed["status"] != "COLLECTED"
            or failed["process_created"] is not True or failed["wall_timeout"] is not True
            or failed["exit_code"] != -9 or failed["elapsed_seconds"] != 1200.0291354600001
            or failed["stdout"] != "" or failed["stderr"] != "" or old.get("object") is not None
            or old.get("object_versions", []) != []
            or rejection["receipt"] != CURRENT17_EVIDENCE_PINS["timeout_receipt"]
            or rejection["object_emitted"] is not False
            or old["original_entry"]["binding_path"] != TARGET_SPECS[0]["predecessor"]["prior_consumed_history"]["consumed_current_entry_path"]
            or old["original_entry"]["binding"]["original_global_entry_path"] != TARGET_SPECS[0]["predecessor"]["prior_consumed_history"]["original_global_entry_path"]):
        raise RuntimeError("Consumed original bb74 timeout custody differs")
    checked(old["exact_source_utf8"].encode(), old["source"], "Consumed original bb74 source")
    checked(failed["stdout"].encode(), failed["stdout_identity"], "Original empty timeout stdout")
    checked(failed["stderr"].encode(), failed["stderr_identity"], "Original empty timeout stderr")
    if len(local_available) != 20:
        raise RuntimeError("Current17 accepted-copy join is not the exact twenty-provider closure")
    return decoded


def validate_legacy_copy_catalog():
    if (PROVIDERS["schema"] != "ORIGINAL196_CURRENT_TWELVE_PLUS_EIGHT_ORIGINAL_PROOF_COPIES_V1"
            or PROVIDERS["count"] != 20 or PROVIDERS["accepted_pairs"] != PROVIDER_SPECS
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS or PROVIDERS["native_inline_providers"] != []
            or PROVIDERS["donors"] != [] or PROVIDERS["authorities"] != COPY_AUTHORITIES
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS + COMPILED_PROVIDER_SPECS]
            or PROVIDERS["required_union"] != 20 or PROVIDERS["unused_providers"] != 0):
        raise RuntimeError("Only the exact current twelve plus eight qualified copied pairs are selected")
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
    for index, provider in enumerate(PROVIDER_SPECS, 1):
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
    if len(available) != 12 or len(edges) != 14 or PROVIDERS["canonical_project_edges"] != edges:
        raise RuntimeError("Exact current twelve-provider topology differs")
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
    original = validate_accepted_weighted_originals(available)
    validate_accepted_weighted_transports(original)
    for provider in WEIGHTED_PROVIDER_SPECS:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Original weighted proof copies are not topologically closed")
        available.add(provider["module"])
    validate_accepted_factor(available)
    available.add(FACTOR_PROVIDER["module"])
    collision_originals = validate_accepted_collision_originals(available)
    validate_accepted_collision_transports(collision_originals)
    for provider in COLLISION_COPIED_PROVIDERS:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Original collision proof copies are not topologically closed")
        available.add(provider["module"])
    validate_accepted_current17_copies(available)
    for provider in CURRENT17_COPIED_PROVIDERS:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Current17 accepted copies are not topologically closed")
        available.add(provider["module"])
    proof_edges = [{"module": p["module"], "dependency": i}
                   for p in COMPILED_PROVIDER_SPECS
                   for i in p["imports"] if i.startswith("P196.")]
    if (len(available) != 20 or len(proof_edges) != 10
            or PROVIDERS["project_edges"] != edges + proof_edges):
        raise RuntimeError("Exact twenty-provider source/object closure differs")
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
    for provider in WEIGHTED_PROVIDER_SPECS:
        source = blob(provider["source"]["git_blob"])
        obj = blob(provider["object"]["git_blob"])
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_WEIGHTED_THREE_GATE_PASS_COPY",
             "original_evidence": WEIGHTED_NATIVE_EVIDENCE_PINS,
             "transport_evidence": WEIGHTED_TRANSPORT_EVIDENCE_PINS,
             "original_native_invocations": 1, "original_separate_official_checker": True,
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "retained_transport": provider["transport"], "no_compile": True, "no_replay": True}))
    provider = FACTOR_PROVIDER
    source = blob(provider["source"]["git_blob"])
    obj = blob(provider["object"]["git_blob"])
    restoration.append(install_provider(
        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
        {"kind": "EXACT_ORIGINAL_CARRY_FACTOR_FULL_PASS_COPY",
         "original_evidence": FACTOR_EVIDENCE_PINS,
         "original_native_invocations": 1, "original_separate_official_checker": True,
         "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
         "retained_transport": provider["transport"], "no_compile": True, "no_replay": True}))
    for provider in COLLISION_COPIED_PROVIDERS:
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], provider["module"] + " copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], provider["module"] + " original retained payload")
        if transport["kind"] == "BOUNDED_ZLIB_GIT":
            decoder = zlib.decompressobj()
            obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
            if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail or decoder.flush()):
                raise RuntimeError("Base compressed carrier is truncated, oversized or has trailing data")
        elif transport["kind"] == "RAW_GIT":
            obj = payload
        else:
            raise RuntimeError("Unreviewed collision object transport")
        checked(obj, provider["object"], provider["module"] + " exact original object")
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_COLLISION_THREE_GATE_PASS_COPY",
             "original_evidence": COLLISION_EVIDENCE_PINS,
             "transport_evidence": COLLISION_TRANSPORT_EVIDENCE_PINS,
             "original_native_invocations": 1, "original_separate_official_checker": True,
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "retained_transport": transport, "no_compile": True, "no_replay": True}))
    for provider in CURRENT17_COPIED_PROVIDERS:
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], provider["module"] + " copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], provider["module"] + " original retained payload")
        if transport["kind"] == "BOUNDED_ZLIB_GIT":
            decoder = zlib.decompressobj()
            obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
            if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail or decoder.flush()):
                raise RuntimeError("Current17 compressed carrier is truncated, oversized or has trailing data")
        elif transport["kind"] == "RAW_GIT":
            obj = payload
        else:
            raise RuntimeError("Unreviewed current17 object transport")
        checked(obj, provider["object"], provider["module"] + " exact original object")
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_CURRENT17_THREE_GATE_PASS_COPY",
             "original_and_transport_evidence": CURRENT17_EVIDENCE_PINS,
             "original_native_invocations": 1, "original_entry_kind": provider["original_entry_kind"],
             "original_separate_official_checker": True,
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "retained_transport": transport, "no_compile": True, "no_replay": True}))
    if len(PROVIDER_PINS) != 20 or len(INITIAL_PROVIDER_MODULES) != 20:
        raise RuntimeError("Exact canonical twelve plus eight accepted proof copies are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "ORIGINAL196_CURRENT_TWELVE_PLUS_EIGHT_RESTORED_PROVIDER_CONTEXT_V1",
        "accepted": 12, "owned_actual_PASS": 8, "native_inline_only": 0, "installed": restoration,
        "original_authorities": COPY_AUTHORITIES, "archive_donor_downloads": 0,
        "weighted_native_evidence": WEIGHTED_NATIVE_EVIDENCE_PINS,
        "weighted_transport_evidence": WEIGHTED_TRANSPORT_EVIDENCE_PINS,
        "accepted_factor_evidence": FACTOR_EVIDENCE_PINS,
        "collision_native_evidence": COLLISION_EVIDENCE_PINS,
        "collision_transport_evidence": COLLISION_TRANSPORT_EVIDENCE_PINS,
        "current17_original_and_transport_evidence": CURRENT17_EVIDENCE_PINS,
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
            or M["prior_source_current_disposition"] != "ONE_UNCHANGED_COLLISION_HELD_ZERO_ENTRY_CONTINUATION"):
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact original196 one-source held-zero continuation catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact current twenty-provider copy catalog")
    if CATALOG["schema"] != "P196_FULL_COLLISION_HELD_ZERO_CONTINUATION_ONE_SOURCE_CURRENT20_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 1 or len(TARGET_SPECS) != 1:
        raise RuntimeError("Exactly the single unchanged reviewed collision continuation is selected")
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
        if (CONTINUED_SOURCES != TARGET_SOURCES or index != 1
                or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                or target["native_entries_at_preparation"] != 0
                or target["original_zero_entry"]["original_status"] != "UNENTERED_INFRASTRUCTURE_STOP"
                or target["original_zero_entry"]["original_native_entries"] != 0
                or target["original_zero_entry"]["original_global_binding"]["identity"] != ZERO_ENTRY_POLICY["pins"]["original_binding"]):
            raise RuntimeError("Exact original infrastructure-zero continuation differs")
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
        diagnostic_lines = [{"line": i + 1, "text": line}
                            for i, line in enumerate(target["full_source_utf8"].splitlines())
                            if re.match(r"^\s*#(?:eval|reduce|check)\b", line)]
        if (target["diagnostics"] != SOURCE_DIAGNOSTICS
                or SOURCE_DIAGNOSTICS["source"] != source
                or len(SOURCE_DIAGNOSTICS["lines"]) != 34
                or diagnostic_lines != SOURCE_DIAGNOSTICS["positions"]
                or [row["text"] for row in diagnostic_lines] != SOURCE_DIAGNOSTICS["lines"]
                or any(not line.startswith("#check ") for line in SOURCE_DIAGNOSTICS["lines"])):
            raise RuntimeError("Only the exact 34 reviewed literal ca2 diagnostic lines are permitted")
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
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [4]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact zero-selected-edge policy or four ordered audits differ")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    validate_zero_entry_evidence()
    for target in TARGETS:
        read_original_zero_entry_authority(target)
    assert_continuation_paths_absent()
    configure_deadline()
    SUMMARY["consumed_original_timeout_receipt"] = CURRENT17_EVIDENCE_PINS["timeout_receipt"]
    SUMMARY["accepted_current17_adoption"] = CURRENT17_EVIDENCE_PINS["root_adoption"]
    SUMMARY["continued_source_ids"] = list(CONTINUED_SOURCES)
    SUMMARY["original_global_source_files_preserved"] = True
    SUMMARY["recursive_continuation"] = False
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 1, "inline_audits": 4, "imported_audits": 4,
        "accepted": 12, "owned_PASS": 8, "native_inline_only": 0,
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
    name = "original196-full-collision-held-zero-one-source-current20-continuation01-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_CURRENT_TWELVE_PLUS_FIVE_ORIGINAL196_QUALIFIED_COPY_ONLY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 12, "original_FULL_PASS_providers": 5,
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
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json?ref=main"
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json?ref=main"
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/11f662e83c3c16df27b27e6f4b54f593f7ec8532.json?ref=main"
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
                "status": ZERO_ENTRY_POLICY["original_terminal_status"]},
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
    if (block.get("schema") != "FFBA_ROOT_FULL_COLLISION_HELD_ZERO_CONTINUATION01_ADMISSIONS_V1"
            or block.get("repository") != REPO or block.get("run_id") != RUN
            or block.get("run_attempt") != 1 or block.get("head") != HEAD
            or block.get("manifest") != ident(MANIFEST_PATH.read_bytes())
            or block.get("zero_entry_adoption") != ZERO_ENTRY_POLICY["pins"]["adoption"]):
        raise RuntimeError("Root creation admission belongs to a different original run")
    entries = block.get("entries", [])
    ids = [entry.get("source_git_blob") for entry in entries]
    if len(ids) > 1 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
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
    if len(INITIAL_PROVIDER_MODULES) != 20:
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
        CONTROL_STAGE = "EXACT_TWENTY_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_ONE_FRESH_FULL_COLLISION_ROUTING_REPAIR_CHECKS"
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
