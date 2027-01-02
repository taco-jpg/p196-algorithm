#!/usr/bin/env python3
"""One fresh literal196 stage33 equality over four exact accepted copied providers.
Foundation/Defs retain canonical original qualification; seed1da8 and Words544a retain
their original three-gate PASS, existing raw-object transports and historical owner bindings.
The complete source-author typed imported driver is literal. Root alone freezes, activates
and creates the sole fresh global file; no accepted proof is rebuilt or replayed.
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
PREFIX = "research/checkpoints/original196-stage33-literal-entry-repair01-one-source-current4-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original196-stage33-literal-entry-repair01-one-source-current4-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8297535583
CLAIM_MARKER = "ORIGINAL196_STAGE33_LITERAL_ENTRY_REPAIR01_ONE_CURRENT4_HOSTED_RESERVED"
TARGET_SOURCES = ("2eda626dab8055bb183fb8c5f6c82f1e702198d6",)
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

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3", "bcc6e37845e38b79d19f76624d9a71be148ff7c9", "4352d49a986003e9fe1dab52714233109faf099a", "3909b7a1d8a2e90fd84dc0aa376965aa60342407", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "48e519de0dbdbcdeb43144a855bc56de75e0bb3e", "ebc1388c7ac2776911ea7f8224180d89d18bf9fb", "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "b8cbeabbe2e037a3d2c899002acb4b447609b163", "e44b8bfe5361720837db4ebccad28e9d7ac8a2da", "aa53a52fc6d4303d5159678e05e26d092df3f56d", "cec139129bd249c277312632f7dc9a6589dd71ab", "0bbb3d636457794a2c78b871bd5b1232e62509af", "4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb", "936e2df6389e74e4d020f2faee2bf9aea77d8f0f", "9db953ecf6fdbe4ab107beeda095cc908102065d", "27a2eeb40209a286211c29655cb4267722821a76", "0090cae452815e673d5cae15f407dfadf7060fd1", "994a7e69a80cafe30ba2e1c873d86e76fa3ee70b", "deefa852a33bb36b3453898fae41bbe482581f65", "81c24ad8b1b0c5de670a61e5593f8c045ab45866", "eb6427cbfece9037750ae3695212b676c13b1303", "d144cb12e030ff07054a1e98d8aeba520c99434f", "67ca3fa2530fac439e961c9697d3ed2e6b6cf417", "c056edd5fca1fbf5dfa1b642c470d659984a41e3")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_STAGE33_LITERAL_ENTRY_REPAIR01_ONE_CURRENT4_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_STAGE33_LITERAL_ENTRY_REPAIR01_ONE_CURRENT4_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0

TARGET_SPECS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry",
    "source": {
      "bytes": 8465,
      "sha256": "5e50f0ca08dd6fe6a87c1766b17c23ec465c08db575a6ae45ca6af6513c7fae9",
      "git_blob": "2eda626dab8055bb183fb8c5f6c82f1e702198d6"
    },
    "imports": [
      "P196.OriginalCountObserver.StageThirtyThreeWords",
      "P196.Original196FirstCountFourModEleven"
    ],
    "audits": [
      "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.numeric_stage33",
      "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.canonical_stage33",
      "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.literal196_stage33"
    ],
    "imported_audits": [
      "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.numeric_stage33",
      "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.canonical_stage33",
      "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.literal196_stage33"
    ],
    "type_checks": [],
    "verification_scope": "FRESH_REVIEWED_ORIGINAL196_MATHEMATICS",
    "proof_claim": "Exact original literal196 clock33 equality and its arbitrary canonical-representation form to the shared StageThirtyThreeWords.targetWord. No all-time safety or global seed separation is asserted.",
    "predecessor": {
      "status": "CONSUMED_ORIGINAL_COMPILE_OR_INLINE_AUDIT_REJECTED",
      "source": {
        "bytes": 8520,
        "sha256": "2397e585797559e383a3c28e09d4216cd465dbec0915d394dc5d681a72af3e35",
        "git_blob": "c056edd5fca1fbf5dfa1b642c470d659984a41e3"
      },
      "original_native_entries": 1,
      "run_id": "53257390506",
      "run_attempt": 1,
      "head": "d31cd5113e9551c521dccff0924c0955ac6c7f54",
      "job_id": 164928308533,
      "original_receipt": {
        "bytes": 35669,
        "sha256": "bc60cdcc7e90d86f88bd47c3ffc41b957f3de3ee718928231427c1b0ef7b6a71",
        "git_blob": "3619fcd2f68cb82e3cbe4736bdf05c3366a24289"
      },
      "compiler_stdout": {
        "bytes": 1082,
        "sha256": "8c12f83ec30eadb1f7bfeb421ba9626b89a43db442b9feb2e29871e7eca236a9",
        "git_blob": "1f5ad5b2bd1d2a9b920b8a10010c434281b12e21"
      },
      "Root_rejection": {
        "bytes": 2370,
        "sha256": "765086cbd792b9ad227721a7e2c51885891d4bf0d2bc4d656122d60ea7a0bf57",
        "git_blob": "67a696b8834cdc250bb91545714d14f09e678ee8"
      },
      "actual_entry_custody": {
        "bytes": 337020,
        "sha256": "57fcd2ab55e9f9a901f86790833d0df46467a18590291a08fd1583e56f3e69d8",
        "git_blob": "e67c88521d1dcfffb7afff7ddcf290173e160e59"
      },
      "original_frozen_manifest": {
        "bytes": 46193,
        "sha256": "257e23ea58a87e46c56c95cff84591fc4a491623b6cb0ef7d33981c90a79c65b",
        "git_blob": "66360d0059f49c827e9804d51855232f1445e617"
      },
      "original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/c056edd5fca1fbf5dfa1b642c470d659984a41e3.json",
      "original_binding": {
        "bytes": 11431,
        "sha256": "09ad26d70f8a06978ece37bf6979a5bda30c27707eb6311b3ff4d0a9abce9c66",
        "git_blob": "5f692b06eecf0b86ebd44cfa5c7625f46eca1516"
      },
      "original_creation_commit": "8e9ba4c1817d53824050cb2980318c1b9354cd6c",
      "original_global_binding_remains_held": true,
      "compile_exit_code": 1,
      "compile_wall_timeout": false,
      "measured_error": "Deterministic whnf 2000000-heartbeat failure in canonical_stage33; downstream error placeholder was rejected. No accepted module/object/checker/imported-audit qualification.",
      "historical_whole_source_review": {
        "status": "CLOSED_DISTINCT_ROOT_SOURCE_REVIEW_NATIVE_PENDING",
        "AUTHOR": {
          "bytes": 16173,
          "sha256": "cbe5190f7dde435fa7e9e4247b5a4586ce405c3ecab4418735269bcb922b3564",
          "git_blob": "5d9b35dd19ff2f5841fb061d41146b99d70a28a8"
        },
        "complete_API": {
          "bytes": 452938,
          "sha256": "7c0fe5bf96c6dafff4de41055f60953a7858eb43647fd2816157c723ccf36b70",
          "git_blob": "63d47fe7b060e0775b837d355e492e634adf5d99"
        },
        "mandatory_route": {
          "bytes": 978,
          "sha256": "589e8ba51f4b58b00f598decf9164c02af84e07e94053ee89ea832b642feba72",
          "git_blob": "48c4eea34102c7cb9967a909cba35174f39e2926"
        },
        "INDEX": {
          "bytes": 8654,
          "sha256": "e7d7b640ca4c743fc977602ff1c58afd363725f1fb6abbb9d921e1dde29c96c0",
          "git_blob": "f785d294f1a84774f63534e676fa3d294fc90c16"
        },
        "PEER": {
          "bytes": 4290,
          "sha256": "685017cec9f7d32874048fc8a05c860e397f58734d5bc420ffa5fd7c7432b8b6",
          "git_blob": "a7bbdbeda47f35a706686fbff5936d1ffe993291"
        },
        "complete_peer_API": {
          "bytes": 501059,
          "sha256": "a16407e307c76711fe1428137828a0db01e8c49580ca54a466834f6d2ad1d434",
          "git_blob": "cdc31b09fb86ddc787d84e4d8724f9c93603682c"
        },
        "peer_INDEX": {
          "bytes": 1096,
          "sha256": "793a9bf9ba7ab7edd9ea45ed568c3f18b1e343bb5545885b08f5dc63df0a6e71",
          "git_blob": "a490ef80138d1b4a4e10be44158d8021ca4585d0"
        },
        "literal_typed_driver": {
          "bytes": 1153,
          "sha256": "d35668b1adc4cd4562aeded99394f13e80d428594735d0b015e5e4270ffab3ab",
          "git_blob": "27bfae5fa106d8167b150a68df94acb69a8b6140"
        }
      },
      "accepted_credit": 0,
      "unchanged_source_retry": false
    }
  }
]''')

GENERIC_PROVIDER_SPECS = json.loads(r'''[
  {
    "module": "P196.OriginalCountObserver.SubsetFibreInverse",
    "source": {
      "bytes": 5981,
      "sha256": "92864988b9241a74de9bb9bf1c98b0d815609a5293c638d971420cfb4908362e",
      "git_blob": "e44b8bfe5361720837db4ebccad28e9d7ac8a2da"
    },
    "object": {
      "bytes": 146928,
      "sha256": "c4227898ef2179678bdc3f9d02102d099ed44ed0d5f9a1b77430a3f3f987d1da",
      "git_blob": "4ee15aaa952223ab1d865d570ebf4eeebc921cb0"
    },
    "imports": [
      "Std"
    ],
    "status": "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY",
    "qualified_receipt": {
      "bytes": 34470,
      "sha256": "6beb633aa32be62cdcda34cef60d35fc16b8136665165a046342cc832ddbe417",
      "git_blob": "dd3dd68bbe1fe189fbc7b91bafb18b3e6b0cd933"
    },
    "root_adoption": {
      "bytes": 30510,
      "sha256": "69bdf415e979520a6a0ceb3a2a8219732fc2cc3c645c6781321e5c151829a030",
      "git_blob": "6cc0f43bd3d56fef66525cb7f16c685ab02cfb0c"
    },
    "original_run": "53184323837",
    "original_head": "534005cb99baf7d837df84f73d9c6eb4458262dd",
    "ordered_audits": [
      "P196.OriginalCountObserver.SubsetFibreInverse.inverse_fibre_exact",
      "P196.OriginalCountObserver.SubsetFibreInverse.inverse_target_exact",
      "P196.OriginalCountObserver.SubsetFibreInverse.inverse_word_target_exact",
      "P196.OriginalCountObserver.SubsetFibreInverse.restrict_fibre_exact",
      "P196.OriginalCountObserver.SubsetFibreInverse.empty_hit_impossible"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.SubsetFibreInverse\n\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.inverse_fibre_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.inverse_target_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.inverse_word_target_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.restrict_fibre_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.empty_hit_impossible\n",
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 146928,
        "sha256": "c4227898ef2179678bdc3f9d02102d099ed44ed0d5f9a1b77430a3f3f987d1da",
        "git_blob": "4ee15aaa952223ab1d865d570ebf4eeebc921cb0"
      },
      "raw_object": {
        "bytes": 146928,
        "sha256": "c4227898ef2179678bdc3f9d02102d099ed44ed0d5f9a1b77430a3f3f987d1da",
        "git_blob": "4ee15aaa952223ab1d865d570ebf4eeebc921cb0"
      },
      "original_receipt": {
        "bytes": 34470,
        "sha256": "6beb633aa32be62cdcda34cef60d35fc16b8136665165a046342cc832ddbe417",
        "git_blob": "dd3dd68bbe1fe189fbc7b91bafb18b3e6b0cd933"
      },
      "transport_receipt": {
        "bytes": 4821,
        "sha256": "9e0022b94d84106c8f5154c47a4a9a1933fa603a74139409df8437a8fb1b25d9",
        "git_blob": "031de84469802b112811191d79975a9987bd285e"
      },
      "physical_readback": {
        "bytes": 1411,
        "sha256": "5a470151524456a268135ebbf0ef12caffb4b636c4d5483d018b08f040671d5a",
        "git_blob": "5115f7fe7cd9b96a763a3461ac4a6918d81c6508"
      },
      "publication_ref": "2590a2939fe5f6cd298ead6ffcf12d03789b5616",
      "repository_path": "research/checkpoints/original196-subset-fibre-inverse-object-once-transport01/object/P196/OriginalCountObserver/SubsetFibreInverse.olean"
    },
    "no_compile": true,
    "no_replay": true
  },
  {
    "module": "P196.OriginalCountObserver.SubsetFibrePrefixMatching",
    "source": {
      "bytes": 10980,
      "sha256": "fdd648e5c1a5679a4e560e9543a37a92397c2b46d893083c75ceeb37ad97d9b0",
      "git_blob": "aa53a52fc6d4303d5159678e05e26d092df3f56d"
    },
    "object": {
      "bytes": 156872,
      "sha256": "ac161ba2dabd5aaf78e67c8b36df848ac0b661b4b81fa3c715de71f688db7fb1",
      "git_blob": "4add811cdddfb92eb44cb4ff66b5db58d9024846"
    },
    "imports": [
      "P196.OriginalCountObserver.SubsetFibreInverse"
    ],
    "status": "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY",
    "qualified_receipt": {
      "bytes": 51337,
      "sha256": "e25c175a9855fa4e5b24bc62a30b911aec5b55b2f2678ef0bd86ca158c36e911",
      "git_blob": "35c8a3f9cd2a68a0944456b8b2e3ad92916af61b"
    },
    "root_adoption": {
      "bytes": 30510,
      "sha256": "69bdf415e979520a6a0ceb3a2a8219732fc2cc3c645c6781321e5c151829a030",
      "git_blob": "6cc0f43bd3d56fef66525cb7f16c685ab02cfb0c"
    },
    "original_run": "53184323837",
    "original_head": "534005cb99baf7d837df84f73d9c6eb4458262dd",
    "ordered_audits": [
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.matching_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.selected_word_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.one_prefix_solver_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_prefix_solver_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefix_solver_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.empty_matching_prunes",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefilter_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_echo_prefilter_exact",
      "P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefiltered_selected_word_exact"
    ],
    "imported_audit_source_utf8": "import P196.OriginalCountObserver.SubsetFibrePrefixMatching\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.matching_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.selected_word_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.one_prefix_solver_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_prefix_solver_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefix_solver_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.empty_matching_prunes\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefilter_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_echo_prefilter_exact\n\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefiltered_selected_word_exact\n",
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 156872,
        "sha256": "ac161ba2dabd5aaf78e67c8b36df848ac0b661b4b81fa3c715de71f688db7fb1",
        "git_blob": "4add811cdddfb92eb44cb4ff66b5db58d9024846"
      },
      "raw_object": {
        "bytes": 156872,
        "sha256": "ac161ba2dabd5aaf78e67c8b36df848ac0b661b4b81fa3c715de71f688db7fb1",
        "git_blob": "4add811cdddfb92eb44cb4ff66b5db58d9024846"
      },
      "original_receipt": {
        "bytes": 51337,
        "sha256": "e25c175a9855fa4e5b24bc62a30b911aec5b55b2f2678ef0bd86ca158c36e911",
        "git_blob": "35c8a3f9cd2a68a0944456b8b2e3ad92916af61b"
      },
      "transport_receipt": {
        "bytes": 4845,
        "sha256": "e91ab64ef48622c1cdf3cf77a653ef282e33cec3b16a530ec363a19662c2b206",
        "git_blob": "62e637022056cc3c6cea54ab6c09e476723e2c3d"
      },
      "physical_readback": {
        "bytes": 1417,
        "sha256": "5fa94f26c03adff494c03f94fab2d32536f5ad63985703a546d5b435e83c5b20",
        "git_blob": "1f45a0c37e23205116c510e83ce966270f10a097"
      },
      "publication_ref": "2590a2939fe5f6cd298ead6ffcf12d03789b5616",
      "repository_path": "research/checkpoints/original196-subset-fibre-prefix-object-once-transport01/object/P196/OriginalCountObserver/SubsetFibrePrefixMatching.olean"
    },
    "no_compile": true,
    "no_replay": true
  }
]''')

DENIAL_SNAPSHOT_PINS = json.loads(r'''{
  "original_providers528": {
    "bytes": 26801,
    "sha256": "7d0cec5137841a630da245c676c5e554140131f60ffdd064277d0ee75ba151b0",
    "git_blob": "9224e2259f951d2ec4aa0f55b87bad75aec8e8dc"
  },
  "original_retiming628": {
    "bytes": 37310,
    "sha256": "41951b80a89b2df39ae5f342b0fb60ee9842f807a2312af360a2b0412c59b2fb",
    "git_blob": "6781df1e0801da3b8d3cd719e6768026b3a63b45"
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

GENERIC_EVIDENCE_PINS = json.loads(r'''{
  "inverseReceipt": {
    "bytes": 34470,
    "sha256": "6beb633aa32be62cdcda34cef60d35fc16b8136665165a046342cc832ddbe417",
    "git_blob": "dd3dd68bbe1fe189fbc7b91bafb18b3e6b0cd933"
  },
  "prefixReceipt": {
    "bytes": 51337,
    "sha256": "e25c175a9855fa4e5b24bc62a30b911aec5b55b2f2678ef0bd86ca158c36e911",
    "git_blob": "35c8a3f9cd2a68a0944456b8b2e3ad92916af61b"
  },
  "foundationAdoption": {
    "bytes": 30510,
    "sha256": "69bdf415e979520a6a0ceb3a2a8219732fc2cc3c645c6781321e5c151829a030",
    "git_blob": "6cc0f43bd3d56fef66525cb7f16c685ab02cfb0c"
  },
  "inverseTransport": {
    "bytes": 4821,
    "sha256": "9e0022b94d84106c8f5154c47a4a9a1933fa603a74139409df8437a8fb1b25d9",
    "git_blob": "031de84469802b112811191d79975a9987bd285e"
  },
  "prefixTransport": {
    "bytes": 4845,
    "sha256": "e91ab64ef48622c1cdf3cf77a653ef282e33cec3b16a530ec363a19662c2b206",
    "git_blob": "62e637022056cc3c6cea54ab6c09e476723e2c3d"
  },
  "inversePhysical": {
    "bytes": 1411,
    "sha256": "5a470151524456a268135ebbf0ef12caffb4b636c4d5483d018b08f040671d5a",
    "git_blob": "5115f7fe7cd9b96a763a3461ac4a6918d81c6508"
  },
  "prefixPhysical": {
    "bytes": 1417,
    "sha256": "5fa94f26c03adff494c03f94fab2d32536f5ad63985703a546d5b435e83c5b20",
    "git_blob": "1f45a0c37e23205116c510e83ce966270f10a097"
  }
}''')
GENERIC_TRANSPORT_CONTROLLERS = json.loads(r'''{
  "inverse": {
    "bytes": 18547,
    "git_blob": "38c424418d366aeb7b058f63af7896109351e250",
    "sha256": "e37fcb9c871bb082085f54bdc947b3274e3606a46dc7c34ac0ce04599ebe7787"
  },
  "prefix": {
    "bytes": 18560,
    "git_blob": "cca3874e33b60650240b85123b577a91789a8b07",
    "sha256": "e2f25961b8ede22f5e05b41a820fd8aab44b121fd2b90981a8f99af6afcff051"
  }
}''')

# Exact current4 additions; inherited historical records and owner identities remain literal.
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
LITERAL_TYPED_AUDIT_SOURCE = json.loads(r'''"import P196.OriginalCountObserver.StageThirtyThreeLiteralEntry\n\nnamespace P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit\n\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\nopen Agent107.FoldedTransducer\nopen Agent107.FoldedTransducer.FirstCountFourModEleven\n\nset_option autoImplicit false\nset_option Elab.async false\n\ntheorem numeric_stage33 :\n    Lychrel196.orbit 196 33 = 17653692772973576 :=\n  StageThirtyThreeLiteralEntry.numeric_stage33\n\ntheorem canonical_stage33\n    (d q : Nat → Nat) (L : Nat)\n    (hCan : Canonical 196 d L)\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\n    foldPrefix (iterPairs q L 33).1 (iterPairs q L 33).2 =\n      StageThirtyThreeWords.targetWord :=\n  StageThirtyThreeLiteralEntry.canonical_stage33 d q L hCan hRep\n\ntheorem literal196_stage33 :\n    foldPrefix (iterPairs seed196Columns 3 33).1\n      (iterPairs seed196Columns 3 33).2 =\n      StageThirtyThreeWords.targetWord :=\n  StageThirtyThreeLiteralEntry.literal196_stage33\n\n#print axioms numeric_stage33\n#print axioms canonical_stage33\n#print axioms literal196_stage33\n\nend P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit\n"''')
LITERAL_TYPED_AUDIT_IDENTITY = json.loads(r'''{
  "bytes": 1153,
  "sha256": "d35668b1adc4cd4562aeded99394f13e80d428594735d0b015e5e4270ffab3ab",
  "git_blob": "27bfae5fa106d8167b150a68df94acb69a8b6140"
}''')
LITERAL_TYPED_AUDIT_BINDINGS = json.loads(r'''[
  {
    "declaration_visibility": "public",
    "user_qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.numeric_stage33",
    "qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.numeric_stage33",
    "source_directive": "#print axioms numeric_stage33",
    "type_check_command": "#check @P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.numeric_stage33",
    "imported_wrapper_qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.numeric_stage33",
    "literal_typed_driver": {
      "bytes": 1153,
      "sha256": "d35668b1adc4cd4562aeded99394f13e80d428594735d0b015e5e4270ffab3ab",
      "git_blob": "27bfae5fa106d8167b150a68df94acb69a8b6140"
    }
  },
  {
    "declaration_visibility": "public",
    "user_qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.canonical_stage33",
    "qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.canonical_stage33",
    "source_directive": "#print axioms canonical_stage33",
    "type_check_command": "#check @P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.canonical_stage33",
    "imported_wrapper_qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.canonical_stage33",
    "literal_typed_driver": {
      "bytes": 1153,
      "sha256": "d35668b1adc4cd4562aeded99394f13e80d428594735d0b015e5e4270ffab3ab",
      "git_blob": "27bfae5fa106d8167b150a68df94acb69a8b6140"
    }
  },
  {
    "declaration_visibility": "public",
    "user_qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.literal196_stage33",
    "qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.literal196_stage33",
    "source_directive": "#print axioms literal196_stage33",
    "type_check_command": "#check @P196.OriginalCountObserver.StageThirtyThreeLiteralEntry.literal196_stage33",
    "imported_wrapper_qualified_name": "P196.OriginalCountObserver.StageThirtyThreeLiteralEntryAudit.literal196_stage33",
    "literal_typed_driver": {
      "bytes": 1153,
      "sha256": "d35668b1adc4cd4562aeded99394f13e80d428594735d0b015e5e4270ffab3ab",
      "git_blob": "27bfae5fa106d8167b150a68df94acb69a8b6140"
    }
  }
]''')
MOD11_COPY_VALIDATED = False

def validate_mod11_original_pass():
    global MOD11_COPY_VALIDATED
    if (len(MOD11_ORIGINAL_PROVIDER_SPECS) != 2 or len(PROVIDER_SPECS) != 2
            or [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}
                for row in MOD11_ORIGINAL_PROVIDER_SPECS]
               != [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}
                   for row in PROVIDER_SPECS[:2]]):
        raise RuntimeError("Historical mod11 two-provider tuples differ from current canonical first two")
    policy = MOD11_COPY_POLICY
    pins = policy["pins"]
    if (M["original_full_pass_copy_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["original_FULL_PASS_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC]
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
         and binding["global_entry_path"] == arguments["path"] and binding["owner_anchor"] == old_m["owner_anchor"],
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
         and admission["arguments"]["comment_id"] == old_m["owner_anchor"]
         and value(admission["original_response"])["id"] == old_m["owner_anchor"]
         and owner["id"] == old_m["owner_anchor"] and owner_body == admission["arguments"]["comment"]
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
COMPILED_PROVIDER_SPECS = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS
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

def validate_accepted_weighted_originals(original_catalog, available):
    """Check original proof qualification only; do not grant transport availability."""
    if (len(WEIGHTED_PROVIDER_SPECS) != 2
            or original_catalog["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
            or len(available) != 12
            or available != {p["module"] for p in original_catalog["accepted_pairs"]}):
        raise RuntimeError("Weighted originals require the exact validated canonical12 context")
    parent, child = WEIGHTED_PROVIDER_SPECS
    if (parent["module"] in available or child["module"] in available
            or FACTOR_PROVIDER["module"] in available
            or any(i not in available for i in parent["imports"])
            or child["imports"] != [parent["module"]]):
        raise RuntimeError("Weighted original provider order differs")
    pins = {"parent_receipt": parent["qualified_receipt"],
            "child_receipt": child["qualified_receipt"], "root_adoption": parent["root_adoption"]}
    evidence = original_catalog["accepted_weighted_original_evidence"]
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
    copied = {p["module"]: p for p in original_catalog["accepted_pairs"]}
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


def validate_accepted_weighted_transports(original_catalog, original):
    evidence = original_catalog["accepted_weighted_transport_evidence"]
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


def validate_accepted_factor(original_catalog, available):
    if (original_catalog["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
            or FACTOR_PROVIDER["module"] in available
            or any(i not in available for i in FACTOR_PROVIDER["imports"])):
        raise RuntimeError("The accepted carry factor is not the exact additional copied provider")
    evidence = original_catalog["accepted_factor_evidence"]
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


def validate_accepted_collision_originals(original_catalog, available):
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
    rows = original_catalog["compiled_proof_providers"]
    copied = {p["module"]: p for p in original_catalog["accepted_pairs"]}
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
    evidence = original_catalog["accepted_collision_original_evidence"]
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



def validate_accepted_collision_transports(original_catalog, original):
    """Bind exact transport and physical readback; no proof credit is added."""
    evidence = original_catalog["accepted_collision_transport_evidence"]
    if (set(evidence) != set(COLLISION_TRANSPORT_EVIDENCE_PINS)
            or len(COLLISION_TRANSPORT_EXPECTATIONS) != 2
            or original_catalog["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS):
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




def validate_original17_copy_authority(original_catalog):
    if (original_catalog["schema"] != "ORIGINAL196_CURRENT_TWELVE_PLUS_FIVE_ORIGINAL_PROOF_COPIES_V1"
            or original_catalog["count"] != 17 or original_catalog["accepted_pairs"] != PROVIDER_SPECS
            or original_catalog["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS or original_catalog["native_inline_providers"] != []
            or original_catalog["donors"] != [] or original_catalog["authorities"] != COPY_AUTHORITIES
            or original_catalog["runtime"] != COPY_RUNTIME
            or original_catalog["topological_order"] != [p["module"] for p in PROVIDER_SPECS + COMPILED_PROVIDER_SPECS]
            or original_catalog["required_union"] != 17 or original_catalog["unused_providers"] != 0):
        raise RuntimeError("Only the exact current twelve plus five qualified copied pairs are selected")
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
            or original_catalog["canonical_provider_records"] != canonical["providers"]
            or len(original_catalog["original_first_eight_qualified_receipts"]) != 8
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
                entry = original_catalog["original_first_eight_qualified_receipts"][index - 1]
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
    if len(available) != 12 or len(edges) != 14 or original_catalog["canonical_project_edges"] != edges:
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
    original = validate_accepted_weighted_originals(original_catalog, available)
    validate_accepted_weighted_transports(original_catalog, original)
    for provider in WEIGHTED_PROVIDER_SPECS:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Original weighted proof copies are not topologically closed")
        available.add(provider["module"])
    validate_accepted_factor(original_catalog, available)
    available.add(FACTOR_PROVIDER["module"])
    collision_originals = validate_accepted_collision_originals(original_catalog, available)
    validate_accepted_collision_transports(original_catalog, collision_originals)
    for provider in COLLISION_COPIED_PROVIDERS:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Original collision proof copies are not topologically closed")
        available.add(provider["module"])
    proof_edges = [{"module": p["module"], "dependency": i}
                   for p in COMPILED_PROVIDER_SPECS
                   for i in p["imports"] if i.startswith("P196.")]
    if (len(available) != 17 or len(proof_edges) != 5
            or original_catalog["project_edges"] != edges + proof_edges):
        raise RuntimeError("Exact seventeen-provider source/object closure differs")
    return available


ORIGINAL17_CATALOG_PIN = {"bytes":646222,"sha256":"d35790e3b4e333746b106e4c51c55f7c5a60d4fa5972a94087dc67a4e233cb7e","git_blob":"a037b6f10a2d1dd7f961cd69cfe40276bd3e19f0"}
ORIGINAL_GENERIC_TWO_CATALOG_PIN = {"bytes":148889,"sha256":"684ac07f5e84549dff52dae6cbe1873e6211100cbdda32325076c9fa6c3083ea","git_blob":"d55c19e9c8adbfc368722757e81e985c08ac9e0e"}

CURRENT17_PROOF_COPY_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"source\":{\"bytes\":11044,\"sha256\":\"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c\",\"git_blob\":\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\"},\"object\":{\"bytes\":604192,\"sha256\":\"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\"git_blob\":\"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":604192,\"sha256\":\"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\"git_blob\":\"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":42712,\"sha256\":\"da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235\",\"git_blob\":\"63d149cd78843efadd2b8181eac667a66970acd3\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\",\"P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\",\"P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\",\"P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\",\"P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.WeightedPrefixComputation\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9966,\"sha256\":\"8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9\",\"git_blob\":\"f61b5473d5b93fc60add7d9cbf44f0174b17555c\"},\"original_binding_commit\":\"bfb95cd75a411493b9e0b5ee2e012fd3a5e35fda\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/48e519de0dbdbcdeb43144a855bc56de75e0bb3e.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4872,\"sha256\":\"35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce\",\"git_blob\":\"ae9dd8980c6016d29c4f31698214bd9ab1f360bc\"},\"full_binary_readback\":{\"bytes\":1809,\"sha256\":\"16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a\",\"git_blob\":\"3c838e6753da4173017dd616386478b8a9ef0645\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/weighted_prefix/object/edf1bb711d6d28fb99224d5562a08e1cece3c9f8.olean\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.RawPrefixProjection\",\"source\":{\"bytes\":15270,\"sha256\":\"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8\",\"git_blob\":\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\"},\"object\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\",\"P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.RawPrefixProjection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9869,\"sha256\":\"b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678\",\"git_blob\":\"b4deb5a471529211f263bcc0ad2d8468b0cecbf2\"},\"original_binding_commit\":\"ab6ec3595307e98fad1fc2295c7cb64d1c3185ec\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ebc1388c7ac2776911ea7f8224180d89d18bf9fb.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4855,\"sha256\":\"254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d\",\"git_blob\":\"ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b\"},\"full_binary_readback\":{\"bytes\":1802,\"sha256\":\"1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a\",\"git_blob\":\"3adfe438f2f960f3c86f9e96ef0fecee70323688\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/raw_projection/object/3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2.olean\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"source\":{\"bytes\":48078,\"sha256\":\"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\"git_blob\":\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"},\"object\":{\"bytes\":5414912,\"sha256\":\"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\"git_blob\":\"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"},\"imports\":[\"P196.OriginalCountObserver.RawPrefixProjection\",\"P196.OriginalCountObserver.FixedDepthTwoBase\",\"P196.OriginalCountObserver.CarryParityFactor\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1072,\"sha256\":\"6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42\",\"git_blob\":\"0c6dbbabc5538c5f3dc65d7db1341ef82d11686e\"},\"payload\":{\"bytes\":1241827,\"sha256\":\"512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6\",\"git_blob\":\"5853b497609c1f4a5b0a177aaccf84c6ffdc568f\"},\"maximum_decoded_bytes\":5414913},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FixedDepthTwoImageProjection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":18605,\"sha256\":\"b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252\",\"git_blob\":\"0c4100818d42d0c65e29e207373818a7d8a00267\"},\"original_binding_commit\":\"6f173fe1f31ceba760c43f0ef612bcb0a8bc45ed\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":5512,\"sha256\":\"83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d\",\"git_blob\":\"20b3c77f405f71005e059885b7dc43dc1dd3156b\"},\"full_binary_readback\":{\"bytes\":2149,\"sha256\":\"c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7\",\"git_blob\":\"6168115d83c5df27e73c7d776bfbe00493696243\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/image_projection/object/6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb.olean.zlib\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}}]")

CURRENT17_PROOF_EVIDENCE_PINS = json.loads("{\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"manifest\":{\"bytes\":199012,\"sha256\":\"2931e6288fe29befde7983098d6fc84f3390a3f072bd09ae1a7ef41ea2f988bc\",\"git_blob\":\"c542cdb0707b80d885b142215f21753b43200983\"},\"source_catalog\":{\"bytes\":255571,\"sha256\":\"00101d7bfeb733107642cb25a505c00aaab3af72b37eb0471d4c4f1ef96c522e\",\"git_blob\":\"f6f6aaf1a4908c71e6b39ccd07c8102e56438b5e\"},\"entry_custody\":{\"bytes\":3562,\"sha256\":\"77c6d6f3cc87b2e5175da9d03cd24677b6289a760f2fe7c27b4cc1a43173c720\",\"git_blob\":\"e333efd693eb43e6f9e98ba36041238f381492f5\"},\"admission\":{\"bytes\":3836,\"sha256\":\"325a524878235c963484372f33d86a5c61e1acbfc2bccc732337111c1f7f1d95\",\"git_blob\":\"68a1721a37cbb2f0432ba53c4cd72f1c2ba1a8ad\"},\"summary\":{\"bytes\":219654,\"sha256\":\"d5fa4e5b109428a80ae5c12cca23aca60d2705af866e7962012a3eb7cd043e10\",\"git_blob\":\"bd561b06927dcb47c5833541191e640687871291\"},\"frame_index\":{\"bytes\":110622,\"sha256\":\"3fcfa730c34911a076edca160f05f1feb037148b6966e1d1245d89c695f86dac\",\"git_blob\":\"c6eb6953e5bb6dbbf95770669d96a753af0d6ff3\"},\"run\":{\"bytes\":13949,\"sha256\":\"0efd7b1ff4d5faef84e52390c52dd3029af067a516e34d407079248df309e3c2\",\"git_blob\":\"35a8d903764c751d0d1c03d706113b091d4f7076\"},\"jobs\":{\"bytes\":3235,\"sha256\":\"e7be05da8bfa6bf46bb514157e4052bd9d426909eeddb67d9878fdda2c3d6751\",\"git_blob\":\"0434f6a3424f14f31f6c910a10973cd74c22a1be\"},\"artifacts\":{\"bytes\":10546,\"sha256\":\"a6b942daa8fa88d3a4e0768d0ce6f6a2ccefe39a1aa44ea164af92675a854ff9\",\"git_blob\":\"bf79321805bf80aeb908305320bbe078f3682200\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"},\"receipt_1\":{\"bytes\":42712,\"sha256\":\"da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235\",\"git_blob\":\"63d149cd78843efadd2b8181eac667a66970acd3\"},\"receipt_2\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"receipt_3\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"binding_1\":{\"bytes\":9966,\"sha256\":\"8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9\",\"git_blob\":\"f61b5473d5b93fc60add7d9cbf44f0174b17555c\"},\"binding_2\":{\"bytes\":9869,\"sha256\":\"b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678\",\"git_blob\":\"b4deb5a471529211f263bcc0ad2d8468b0cecbf2\"},\"binding_3\":{\"bytes\":18605,\"sha256\":\"b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252\",\"git_blob\":\"0c4100818d42d0c65e29e207373818a7d8a00267\"},\"create_1\":{\"bytes\":83608,\"sha256\":\"de54dd8a10530a9f33687a754691f1d106cc716cc3ab1594fe6d193ecb81275a\",\"git_blob\":\"0adb112c97694fa382d377d26cced9b4d4efe137\"},\"create_2\":{\"bytes\":82996,\"sha256\":\"46253e0f96ba5dc5550a3380c3c054f2bf75357f14f13ca70a7af4fe758c8d70\",\"git_blob\":\"2929b8756cc6a4b3c4f70130c78f9145ca215343\"},\"create_3\":{\"bytes\":142043,\"sha256\":\"bff25e5015439e62157108055ea8659c68794c46e7654cb0cf1d85200a74af29\",\"git_blob\":\"211a758914884e531306eb10e2162f59b2d1509e\"},\"transport_1\":{\"bytes\":4872,\"sha256\":\"35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce\",\"git_blob\":\"ae9dd8980c6016d29c4f31698214bd9ab1f360bc\"},\"transport_2\":{\"bytes\":4855,\"sha256\":\"254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d\",\"git_blob\":\"ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b\"},\"transport_3\":{\"bytes\":5512,\"sha256\":\"83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d\",\"git_blob\":\"20b3c77f405f71005e059885b7dc43dc1dd3156b\"},\"physical_1\":{\"bytes\":1809,\"sha256\":\"16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a\",\"git_blob\":\"3c838e6753da4173017dd616386478b8a9ef0645\"},\"physical_2\":{\"bytes\":1802,\"sha256\":\"1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a\",\"git_blob\":\"3adfe438f2f960f3c86f9e96ef0fecee70323688\"},\"physical_3\":{\"bytes\":2149,\"sha256\":\"c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7\",\"git_blob\":\"6168115d83c5df27e73c7d776bfbe00493696243\"},\"descriptor_3\":{\"bytes\":1072,\"sha256\":\"6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42\",\"git_blob\":\"0c6dbbabc5538c5f3dc65d7db1341ef82d11686e\"}}")

def validate_stage33_current17_originals(original_catalog, available):
    """Qualify the three exact accepted originals; never retry their sources."""
    pset = CURRENT17_PROOF_COPY_SPECS
    if (len(pset) != 3 or len(available) != 16
            or any(p["module"] in available for p in pset)
            or [p["source"]["git_blob"] for p in pset] != [
                "48e519de0dbdbcdeb43144a855bc56de75e0bb3e",
                "ebc1388c7ac2776911ea7f8224180d89d18bf9fb",
                "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c"]):
        raise RuntimeError("The stage33 supplements require the exact imported sixteen-provider base")
    d = {}
    for name, pin in CURRENT17_PROOF_EVIDENCE_PINS.items():
        d[name], _ = pinned_json(pin, "Exact current17 original proof authority " + name)
    a, c, sm = d["root_adoption"], d["entry_custody"], d["summary"]
    run, jobs, artifacts = d["run"], d["jobs"], d["artifacts"]
    if (a["schema"] != "P196_ROOT361_CURRENT17_TERMINAL_ADOPTION_V1"
            or a["status"] != "THREE_FULL_PASS_ADOPTED_ONE_COMPILE_TIMEOUT_RETAINED"
            or type(a["run_id"]) is not int or a["run_id"] != 53201141309
            or type(a["job_id"]) is not int or a["job_id"] != 164748337072
            or type(a["run_attempt"]) is not int or a["run_attempt"] != 1
            or a["head"] != "01e404d03941df37e7bced42de7004e15fc095a2"
            or a["manifest"] != CURRENT17_PROOF_EVIDENCE_PINS["manifest"]
            or a["source_catalog"] != CURRENT17_PROOF_EVIDENCE_PINS["source_catalog"]
            or a["provider_catalog"] != ORIGINAL17_CATALOG_PIN
            or a["entry_custody"] != CURRENT17_PROOF_EVIDENCE_PINS["entry_custody"]
            or a["summary"] != CURRENT17_PROOF_EVIDENCE_PINS["summary"]
            or a["frame_index"] != CURRENT17_PROOF_EVIDENCE_PINS["frame_index"]
            or a["metadata"] != {k: CURRENT17_PROOF_EVIDENCE_PINS[k]
                                  for k in ("run", "jobs", "artifacts")}
            or a["original_terminal_endpoint_reads"] != 1
            or a["accepted_provider_compiles"] != 0 or a["accepted_provider_replays"] != 0
            or [x["target"] for x in a["adopted"]] != [1, 2, 3]
            or a["unentered"] != [] or len(a["rejected"]) != 1
            or a["rejected"][0]["source"]["git_blob"] !=
               "bb74ce90df3360b483ac3db167bcdabd4175ba3e"
            or a["rejected"][0]["status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED"
            or a["rejected"][0]["wall_timeout"] is not True
            or a["rejected"][0]["object_emitted"] is not False
            or a["no_full_collision_theorem_admitted"] is not True):
        raise RuntimeError("The exact partial current17 adoption differs")
    if (run["id"] != a["run_id"] or run["head_sha"] != a["head"]
            or run["run_attempt"] != 1 or run["status"] != "completed"
            or run["conclusion"] != "failure" or run["event"] != "push"
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != a["job_id"]
            or jobs["jobs"][0]["run_id"] != a["run_id"]
            or jobs["jobs"][0]["head_sha"] != a["head"]
            or jobs["jobs"][0]["run_attempt"] != 1
            or jobs["jobs"][0]["status"] != "completed"
            or jobs["jobs"][0]["conclusion"] != "failure"
            or artifacts["total_count"] != len(artifacts["artifacts"])):
        raise RuntimeError("Original current17 terminal run/job metadata differs")
    if (c["schema"] != "P196_CURRENT17_ACTUAL_ENTRY_CUSTODY_V1"
            or type(c["run_id"]) is not int or c["run_id"] != a["run_id"]
            or type(c["job_id"]) is not int or c["job_id"] != a["job_id"]
            or c["run_attempt"] != 1 or c["head"] != a["head"]
            or c["manifest"] != a["manifest"] or c["controller"] != a["controller"]
            or c["owner_anchor"] != 8211901373
            or c["owner_claim_and_raw_admission_readback_exact"] is not True
            or c["admission"] != CURRENT17_PROOF_EVIDENCE_PINS["admission"]
            or len(c["entries"]) != 4
            or [r["source"] for r in c["entries"]] !=
               [p["source"]["git_blob"] for p in pset] +
               ["bb74ce90df3360b483ac3db167bcdabd4175ba3e"]):
        raise RuntimeError("Original current17 source-entry custody differs")
    admission = d["admission"]
    if (set(admission) != {"schema", "repository", "run_id", "run_attempt", "head",
                           "manifest", "zero_entry_adoption", "entries"}
            or admission["schema"] != "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            or admission["repository"] != REPO or type(admission["run_id"]) is not str
            or admission["run_id"] != str(a["run_id"])
            or admission["run_attempt"] != 1 or admission["head"] != a["head"]
            or admission["manifest"] != a["manifest"] or len(admission["entries"]) != 4
            or admission["zero_entry_adoption"] !=
               original_catalog["accepted_collision_original_evidence"]["root_adoption"]["identity"]):
        raise RuntimeError("Original current17 complete eight-field admission differs")
    if (sm["run_id"] != str(a["run_id"]) or sm["head"] != a["head"]
            or len(sm["targets"]) != 4
            or [r["status"] for r in sm["targets"]] != [PASS, PASS, PASS, "COMPILE_OR_INLINE_AUDIT_REJECTED"]
            or any(type(r["invocations"]) is not int or r["invocations"] != 1 for r in sm["targets"])
            or sm["accepted_provider_compiles"] != 0 or sm["accepted_provider_replays"] != 0
            or sm["repository_api_mutations"] != 0 or sm["p196_impossibility_claims"] != 0):
        raise RuntimeError("Original current17 terminal outcomes differ")
    frames = d["frame_index"]
    if (frames["schema"] != "P196_EXACT_TERMINAL_FRAME_INDEX_V1"
            or frames["original_log"] != a["log"] or frames["endpoint_reads"] != 1
            or frames["all_exact"] is not True or len(frames["frames"]) != 89
            or len({f["label"] for f in frames["frames"]}) != 89):
        raise RuntimeError("Complete original current17 frame index differs")
    frame_map = {f["label"]: f for f in frames["frames"]}
    old_by_module = {p["module"]: p for p in
                     original_catalog["accepted_pairs"] + original_catalog["compiled_proof_providers"]}
    prior = {}
    for i, p in enumerate(pset, 1):
        r, binding, creation = d["receipt_" + str(i)], d["binding_" + str(i)], d["create_" + str(i)]
        cp, admitted, adopted = c["entries"][i - 1], admission["entries"][i - 1], a["adopted"][i - 1]
        pin, bpin = CURRENT17_PROOF_EVIDENCE_PINS["receipt_" + str(i)], CURRENT17_PROOF_EVIDENCE_PINS["binding_" + str(i)]
        if (p["qualified_receipt"] != pin or p["root_adoption"] != CURRENT17_PROOF_EVIDENCE_PINS["root_adoption"]
                or p["no_compile"] is not True or p["no_replay"] is not True
                or type(p["original_run"]) is not int or p["original_run"] != a["run_id"]
                or p["original_head"] != a["head"]
                or p["original_job"] != a["job_id"] or p["original_attempt"] != 1
                or p["original_invocations"] != 1 or p["source_catalog_index"] != i - 1
                or r["schema"] != ("FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"
                                    if i == 3 else "FFBA_ROOT361_ORIGINAL_TARGET_V1")
                or r["module"] != p["module"] or r["source"] != p["source"]
                or r["source_after"] != p["source"] or r["object"] != p["object"]
                or r["imports"] != p["imports"] or r["source_catalog_index"] != i - 1
                or type(r["invocations"]) is not int or r["invocations"] != 1
                or r["status"] != PASS or r["verification_status"] != PASS
                or r["source_commit"] != a["head"] or r["input_manifest"] != a["manifest"]
                or r["source_catalog"] != a["source_catalog"]
                or r["entry_kind"] != ("ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                                        if i == 3 else "FRESH_ORIGINAL_FIRST_COMPILATION")
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or any(r[k] is not True for k in ("source_entry_claim_created",
                       "root_original_binding_exists", "root_current_binding_exists",
                       "root_original_binding_validated", "local_exclusive_intent_created",
                       "compile_preserved_before_checker", "provider_source_objects_unchanged"))
                or r["source_entry_claim_created_by_runner"] is not False
                or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(p["ordered_audits"])
                or r["expected_imported_axiom_reports"] != len(p["ordered_audits"])
                or r["expected_existing_api_type_checks"] != []
                or r["imported_audit_source_utf8"] != p["imported_audit_source_utf8"]
                or len(r["object_versions"]) != 1
                or r["object_versions"][0]["stage"] != "compile"
                or r["object_versions"][0]["identity"] != p["object"]):
            raise RuntimeError("An exact current17 copied source/object/three-gate record differs")
        checked(r["exact_source_utf8"].encode(), p["source"], "Original current17 source")
        if re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) != p["imports"]:
            raise RuntimeError("Original current17 literal imports differ")
        catalog_row = d["source_catalog"]["sources"][i - 1]
        if (catalog_row["source_identity"] != p["source"] or catalog_row["module"] != p["module"]
                or catalog_row["full_source_utf8"] != r["exact_source_utf8"]
                or catalog_row["exact_ordered_audit_names"] != p["ordered_audits"]
                or catalog_row["imports"] != p["imports"]
                or catalog_row["proof_claim"] != r["proof_claim"]
                or catalog_row["verification_scope"] != r["verification_scope"]):
            raise RuntimeError("Original current17 complete selected-source binding differs")
        audit_src = "import " + p["module"] + "\n\n" + "\n\n".join(
            "#print axioms " + name for name in p["ordered_audits"]) + "\n"
        types = r["imported_api_type_checks"]
        if (audit_src != p["imported_audit_source_utf8"] or types["names"] != []
                or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"
                or types["passed"] is not True):
            raise RuntimeError("Original current17 imported audit source differs")
        checked(audit_src.encode(), types["source"], "Original current17 imported audit")
        if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Current17 original stage set differs")
        for name, stage in r["stages"].items():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                    or stage["wall_timeout"] is not False):
                raise RuntimeError("A current17 original native stage did not pass")
            suffix = {"compile": "compile", "official_checker": "official-checker",
                      "imported_axiom_audit": "imported-audit"}[name]
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"], "Current17 original " + stream)
                label = "target%03d-complete/target%03d-%s.%s.txt" % (i, i, suffix, stream)
                if frame_map[label]["identity"] != stage[stream + "_identity"]:
                    raise RuntimeError("A current17 original stream frame differs")
        if frame_map["target%03d-complete/receipt.json" % i]["identity"] != pin:
            raise RuntimeError("Current17 complete original receipt frame differs")
        if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
            raise RuntimeError("Current17 original same-module official replay differs")
        for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
            got = audit_output(r["stages"][stage], p["ordered_audits"])
            if not got["passed"] or got != r[key]:
                raise RuntimeError("Current17 original ordered public audits differ")
        rt = r["runtime_integrity_before"]
        if (rt != r["runtime_integrity_after"] or rt["status"] != "EXACT"
                or rt["standard_catalog"] != M["standard_object_catalog"]
                or rt["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
                or rt["standard_object_count"] != 1471
                or rt["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or rt["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
            raise RuntimeError("Current17 original compiled runtime differs")
        entry = r["original_entry"]
        if (entry["binding"] != binding or entry["binding_identity"] != bpin
                or entry["binding_path"] != p["original_binding_path"]
                or entry["commit"] != p["original_binding_commit"]
                or entry["binding_identity"] != p["original_binding_identity"]
                or cp["source"] != p["source"]["git_blob"] or cp["binding"] != bpin
                or cp["commit"] != entry["commit"]
                or cp["creation_custody"] != CURRENT17_PROOF_EVIDENCE_PINS["create_" + str(i)]
                or entry["created_by_this_controller"] is not False
                or entry["repository_write_by_runner"] is not False
                or entry["readback_complete"] is not True
                or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
                or type(binding["run_id"]) is not str or binding["run_id"] != str(a["run_id"])
                or type(binding["run_attempt"]) is not int or binding["run_attempt"] != 1
                or type(binding["job_id"]) is not int or binding["job_id"] != a["job_id"]
                or binding["head"] != a["head"] or binding["module"] != p["module"]
                or binding["source"] != p["source"] or binding["manifest"] != a["manifest"]
                or binding["controller"] != a["controller"] or binding["source_catalog"] != a["source_catalog"]
                or binding["provider_catalog"] != ORIGINAL17_CATALOG_PIN
                or binding["ordered_audits"] != p["ordered_audits"]
                or binding["proof_claim"] != r["proof_claim"]
                or binding["verification_scope"] != r["verification_scope"]
                or binding["max_original_compiler_entries"] != 1
                or binding["probe_artifact"] != c["probe_artifact"]
                or binding["initial_context_artifact"] != c["initial_context_artifact"]
                or binding["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
            raise RuntimeError("Current17 exact original source-entry association differs")
        raw_binding = creation["arguments"]["content"]
        checked(raw_binding.encode(), bpin, "Current17 original create-file content")
        response = creation["original_response"]
        full_commit = creation["full_commit_response"]
        readback = creation["full_file_readback"]
        if (creation["tool"] != "mcp__codex_apps__github_create_file"
                or set(creation["arguments"]) != {"repository_full_name", "branch", "path", "message", "content"}
                or creation["arguments"]["repository_full_name"] != REPO
                or creation["arguments"]["branch"] != "main"
                or creation["arguments"]["path"] != entry["binding_path"]
                or creation["source_git_blob"] != p["source"]["git_blob"]
                or creation["binding_identity"] != bpin or creation["binding"] != binding
                or creation["full_creation_commit"]["sha"] != entry["commit"]
                or response.get("isError", False) is not False
                or response["structuredContent"] != {"commit_sha": entry["commit"]}
                or full_commit.get("isError", False) is not False
                or readback.get("isError", False) is not False
                or readback["structuredContent"]["content"] != raw_binding
                or readback["structuredContent"]["sha"] != bpin["git_blob"]
                or json.loads(raw_binding) != binding):
            raise RuntimeError("Current17 exact original create/readback custody differs")
        commit = json.loads(full_commit["structuredContent"]["content"])
        if (commit != creation["full_creation_commit"]
                or commit["sha"] != entry["commit"] or len(commit["parents"]) != 1
                or len(commit["files"]) != 1 or commit["files"][0]["status"] != "added"
                or commit["files"][0]["filename"] != entry["binding_path"]
                or commit["files"][0]["sha"] != bpin["git_blob"]):
            raise RuntimeError("Current17 original entry is not the same single added file")
        expected_admission = {
            "source_git_blob": p["source"]["git_blob"], "tool": "mcp__codex_apps__github_create_file",
            "request": {"repository_full_name": REPO, "branch": "main", "path": entry["binding_path"],
                        "content_identity": bpin, "sha_argument_supplied": False},
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {"commit_sha": entry["commit"]},
        }
        ca = entry["creation_authority"]
        if (admitted != expected_admission or ca["original_connector_record"] != admitted
                or ca["commit"] != entry["commit"] or ca["single_added_file_commit_verified"] is not True
                or ca["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
                or ca["HTTP_status_not_exposed_by_connector"] is not True):
            raise RuntimeError("Current17 original admission and actual entry proof differ")
        plans, resolved = [], []
        for module in p["imports"]:
            if module in prior:
                pp, pr = prior[module]
                plan = {"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                        "source": pp["source"], "target_index": pp["source_catalog_index"] + 1,
                        "ordered_audits": pp["ordered_audits"], "verification_scope": pr["verification_scope"],
                        "required_status": "REQUIRE_FULL_PASS",
                        "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}
                edge = dict(plan, object=pp["object"],
                            resolution="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                            original_binding_commit=pr["original_entry"]["commit"],
                            final_local_receipt=pp["qualified_receipt"],
                            compile_carrier=pr["compile_carrier"], final_carrier=pr["final_carrier"])
            else:
                pp = old_by_module[module]
                if module not in available:
                    raise RuntimeError("Current17 original copied prerequisite is unavailable")
                plan = {"kind": "COPIED_EXACT_PROVIDER", "module": module,
                        "source": pp["source"], "object": pp["object"]}
                edge = dict(plan, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED")
            plans.append(plan)
            resolved.append(edge)
        if (binding["direct_project_dependency_plan"] != plans
                or entry["resolved_project_providers_before_entry"] != resolved):
            raise RuntimeError("Current17 original same-run dependency plan/resolution differs")
        if i == 3:
            held = entry["original_run_authority"]
            if (entry["schema"] != "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
                    or entry["readback_schema"] != "FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_READBACK_V1"
                    or entry["recursive_continuation"] is not False
                    or entry["original_run_source_invocations"] != 0
                    or entry["maximum_total_selected_source_native_entries"] != 1
                    or held["schema"] != "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1"
                    or held["original_run_id"] != "53192185183"
                    or held["original_job_id"] != 164719864448
                    or held["original_head"] != "63bde8be6331babdc23a702813b3567f464e534c"
                    or held["source"] != p["source"] or held["module"] != p["module"]
                    or held["ordered_audits"] != p["ordered_audits"]
                    or held["original_native_entries"] != 0 or held["recursive_continuation"] is not False
                    or held["current_dependency_plan"] != plans
                    or held["original_summary_row"]["status"] != "UNENTERED_BLOCKED"
                    or held["original_summary_row"]["invocations"] != 0
                    or held["original_summary_row"]["verification_status"] is not None
                    or held["original_summary_row"]["original_entry"] is not None
                    or binding["maximum_total_selected_source_native_entries"] != 1
                    or binding["recursive_continuation"] is not False):
                raise RuntimeError("The accepted projection's original zero-entry history differs")
        if (adopted["target"] != i or adopted["module"] != p["module"]
                or adopted["source"] != p["source"] or adopted["object"] != p["object"]
                or adopted["receipt"] != pin or adopted["audits"] != p["ordered_audits"]
                or adopted["status"] != PASS or adopted["imports"] != p["imports"]
                or adopted["original_binding_commit"] != entry["commit"]
                or adopted["compile_carrier"] != r["compile_carrier"]
                or adopted["final_carrier"] != r["final_carrier"]
                or sm["targets"][i - 1]["original_entry"] != entry
                or sm["targets"][i - 1]["source"] != p["source"]):
            raise RuntimeError("Current17 original Root adoption/result association differs")
        for name in ("compile_carrier", "final_carrier"):
            carrier = r[name]
            hits = [x for x in artifacts["artifacts"] if x["id"] == carrier["artifact_id"]]
            if (len(hits) != 1 or hits[0]["name"] != carrier["artifact_name"]
                    or hits[0]["workflow_run"]["id"] != a["run_id"]
                    or hits[0]["workflow_run"]["head_sha"] != a["head"]
                    or hits[0]["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                    or carrier["run"] != str(a["run_id"]) or carrier["head"] != a["head"]
                    or carrier["immutable_overwrite"] is not False):
                raise RuntimeError("Current17 original exact artifact association differs")
        prior[p["module"]] = (p, r)
    return d


def validate_stage33_current17_transports(d):
    material = d["materialization"]
    if (material["schema"] != "P196_CURRENT17_THREE_ACCEPTED_OBJECT_MATERIALIZATION_V1"
            or material["status"] != "ALL_THREE_PHYSICAL_CARRIERS_VERIFIED"
            or material["original_mathematical_adoption"] != CURRENT17_PROOF_EVIDENCE_PINS["root_adoption"]["git_blob"]
            or material["payload_commit"] != "9467d3918ac88b95debd7e5b9c8a1e8907beea09"
            or len(material["rows"]) != 3
            or any(material[k] != 0 for k in ("accepted_source_recompilations",
                       "new_mathematical_theorems", "original_proof_endpoint_reads", "source_entries"))):
        raise RuntimeError("Current17 accepted three-object materialization differs")
    for i, p in enumerate(CURRENT17_PROOF_COPY_SPECS, 1):
        r, tr, rb = d["receipt_" + str(i)], d["transport_" + str(i)], d["physical_" + str(i)]
        row, tp = material["rows"][i - 1], p["transport"]
        carrier = r["compile_carrier"]
        if (row["module"] != p["module"] or row["source"] != p["source"] or row["object"] != p["object"]
                or row["payload"] != tp["payload"]
                or row["physical_receipt"] != CURRENT17_PROOF_EVIDENCE_PINS["physical_" + str(i)]
                or row["transport_receipt"] != CURRENT17_PROOF_EVIDENCE_PINS["transport_" + str(i)]
                or row["payload_path"] != p["raw_object_publication"]["path"]
                or p["materialization"] != CURRENT17_PROOF_EVIDENCE_PINS["materialization"]
                or p["full_binary_readback"] != row["physical_receipt"]
                or p["exact_transport_receipt"] != row["transport_receipt"]
                or p["raw_object_publication"]["commit"] != material["payload_commit"]):
            raise RuntimeError("Current17 copied object transport association differs")
        if (tr["schema"] != ("P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1" if i == 3
                                     else "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1")
                or tr["status"] != ("EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION" if i == 3
                                     else "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION")
                or tr["source"] != p["source"] or tr["object"] != p["object"]
                or tr["original_full_PASS_receipt"] != p["qualified_receipt"]
                or tr["Root_adoption"] != p["root_adoption"]
                or type(tr["original_run"]) is not int or tr["original_run"] != 53201141309
                or tr["original_head"] != p["original_head"]
                or tr["artifact_id"] != carrier["artifact_id"]
                or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != carrier["outer_archive"]
                or tr["package"] != carrier["package"] or tr["package_member"] != carrier["package_member"]
                or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
                or str(tr["current_run"]) != str(row["run"])
                or tr["current_head"] != row["head"] or tr["current_attempt"] != 1
                or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations", "source_entries",
                       "provider_rebuilds", "original_job_log_endpoint_reads", "repository_mutations",
                       "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"))
                or tr["signed_redirect_authorization_forwarded"] is not False):
            raise RuntimeError("Current17 original accepted-object transport custody differs")
        if (not 3 <= len(tr["requests"]) <= 4
                or [x["label"] for x in tr["requests"][:3]] !=
                   ["activation_commit", "artifact_metadata", "artifact_zip"]
                or any(x["method"] != "GET" for x in tr["requests"])
                or any(x["authorization_attached"] is not True for x in tr["requests"][:3])
                or tr["requests"][0]["status"] != 200 or tr["requests"][1]["status"] != 200):
            raise RuntimeError("Current17 original transport request history differs")
        if len(tr["requests"]) == 4:
            last = tr["requests"][3]
            if (tr["requests"][2]["status"] not in (301, 302, 303, 307, 308)
                    or last["label"] != "signed_artifact_zip" or last["status"] != 200
                    or last["authorization_attached"] is not False):
                raise RuntimeError("Current17 original signed redirect custody differs")
        elif tr["requests"][2]["status"] != 200:
            raise RuntimeError("Current17 original direct artifact acquisition did not pass")
        if (rb["schema"] != "P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1"
                or rb["status"] != "EXACT_FULL_BYTES_PASS" or rb["module"] != p["module"]
                or rb["source"] != p["source"] or rb["accepted_object"] != p["object"]
                or rb["payload"] != tp["payload"] or rb["carrier_kind"] != tp["kind"]
                or rb["repository"] != REPO or rb["commit"] != material["payload_commit"]
                or rb["path"] != p["raw_object_publication"]["path"] or rb["encoding"] != "base64"
                or rb["full_base64_equal"] is not True
                or rb["full_decoded_payload_identity_checked"] is not True
                or rb["original_acceptance"] != p["root_adoption"]
                or rb["original_compile_receipt"] != p["qualified_receipt"]
                or rb["transport_receipt"] != row["transport_receipt"]
                or rb["descriptor"] != row["descriptor"] or rb["proof_replays"] != 0):
            raise RuntimeError("Current17 exact full binary readback differs")
        if i < 3:
            if tp["kind"] != "RAW_GIT" or tp["payload"] != p["object"] or row["descriptor"] is not None:
                raise RuntimeError("Current17 exact original raw-object route differs")
        else:
            desc = d["descriptor_3"]
            if (tp["kind"] != "BOUNDED_ZLIB_GIT" or tp["maximum_decoded_bytes"] != p["object"]["bytes"] + 1
                    or tp["descriptor"] != CURRENT17_PROOF_EVIDENCE_PINS["descriptor_3"]
                    or row["descriptor"] != tp["descriptor"]
                    or desc["schema"] != "p196-exact-zlib-object-carrier-v1"
                    or desc["algorithm"] != "zlib" or desc["object"] != p["object"]
                    or desc["compressed"] != tp["payload"]
                    or desc["Root_adoption"] != p["root_adoption"]
                    or desc["original_full_PASS_receipt"] != p["qualified_receipt"]
                    or tr["compressed_payload"] != tp["payload"] or tr["descriptor"] != tp["descriptor"]
                    or tr["compressed_roundtrip_verified"] is not True
                    or tr["output_transport"] != {"algorithm": "zlib", "kind": "BOUNDED_ZLIB_GIT",
                        "level": 9, "maximum_decoded_bytes": p["object"]["bytes"] + 1,
                        "maximum_payload_bytes": 4194304, "wbits": 15}):
                raise RuntimeError("Current17 exact bounded compressed carrier differs")
    return d

STAGE33_GENERIC_COPY_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\",\"source\":{\"bytes\":14011,\"sha256\":\"947fdec075b9d800a986783c65a318bf4f96892c746f656e4c09a92f2efdccec\",\"git_blob\":\"0da6458bd5f104e230522520da5220d7a671663a\"},\"object\":{\"bytes\":405176,\"sha256\":\"d068142a1c7e2f6f25f0ae2e79a082154d350853aab079bebceb2a9f8356f2d7\",\"git_blob\":\"29bb1df349622f89da507ba69ac6d2dac0af3b56\"},\"imports\":[\"P196.OriginalCountObserver.SubsetFibreInverse\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":405176,\"sha256\":\"d068142a1c7e2f6f25f0ae2e79a082154d350853aab079bebceb2a9f8356f2d7\",\"git_blob\":\"29bb1df349622f89da507ba69ac6d2dac0af3b56\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":50610,\"sha256\":\"f2f59f30bb173f178fc8a0f911ef2c46987714b836ef6fc755edcbb4a5184f76\",\"git_blob\":\"1ad032d135950aae27f64337d20ec17e7062bacf\"},\"root_adoption\":{\"bytes\":6965,\"sha256\":\"3e8c1c3f354821bf196a28772e23b5ada244dafd6f83cdc60e54813d3dc9248f\",\"git_blob\":\"03c7237d83c0d866248dad50c70a11b2a4c2d55b\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.pullback_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prune_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.supported_succ\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prefix_family_complete\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.leaf_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.filtered_leaf_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.split_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.same_index_test\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FiniteFibreDecisionCertificate\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.pullback_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prune_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.supported_succ\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prefix_family_complete\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.leaf_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.filtered_leaf_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.split_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.same_index_test\\n\",\"original_run\":53212757553,\"original_head\":\"56fd15aae371d6561cb0601bce566b9b4291980d\",\"original_job\":164785214019,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ROOT_CREATED_GLOBAL_ORIGINAL\",\"original_binding_identity\":{\"bytes\":11472,\"sha256\":\"5bb1711be8885ed24ec7f1a399c9579adaed438f556d72f09db4008477ae5652\",\"git_blob\":\"d06d5ead367880f6fc033cb9d3e49a985825f038\"},\"original_binding_commit\":\"046233f4e7474e50cd8d589c1ed80517140b2471\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/0da6458bd5f104e230522520da5220d7a671663a.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"physical_copy_available\":true,\"qualification\":\"Exact original compile, official same-object checker, and eight ordered imported audits passed. Separate transport and complete physical Git readback bind the same original object without proof execution.\",\"exact_transport_receipt\":{\"bytes\":4848,\"sha256\":\"fe73dd5a9f2a2cff209f6978649e62f5f67e8b23c4ba73cc4da91b1a4363d7a7\",\"git_blob\":\"9fb12949de62dd070fda0e77a2b22f95c2f1f744\"},\"full_binary_readback\":{\"bytes\":1729,\"sha256\":\"e7207a5f4cbfeb95c756b4da4c5074d661a3c3190bfbcbb5c00a06e51ff290b5\",\"git_blob\":\"bc9af5bcd0dfc99b395250a7a87bba193976b8fe\"},\"raw_object_publication\":{\"commit\":\"03f0cfb7990436bbd3f617d04c184e5c35d2033f\",\"path\":\"research/checkpoints/original196-generic-fibre-repair01-object-once-transport01/object/29bb1df349622f89da507ba69ac6d2dac0af3b56.olean\"},\"materialization\":{\"bytes\":1793,\"sha256\":\"9310a56f30806f6e80e229bec08d6d653813bf243ef7c825b1f192aec38c944a\",\"git_blob\":\"addebc31d3b9c64e88e82ddc55f47128d882b341\"}}")

STAGE33_GENERIC_EVIDENCE_PINS = json.loads("{\"root_adoption\":{\"bytes\":6965,\"sha256\":\"3e8c1c3f354821bf196a28772e23b5ada244dafd6f83cdc60e54813d3dc9248f\",\"git_blob\":\"03c7237d83c0d866248dad50c70a11b2a4c2d55b\"},\"receipt\":{\"bytes\":50610,\"sha256\":\"f2f59f30bb173f178fc8a0f911ef2c46987714b836ef6fc755edcbb4a5184f76\",\"git_blob\":\"1ad032d135950aae27f64337d20ec17e7062bacf\"},\"summary\":{\"bytes\":33295,\"sha256\":\"64dfb50d03527d0c038a2d6541c9a78ee4e83970c9a76be07d8b9a23078e7e42\",\"git_blob\":\"81a72ee293af17375db816a68bdb80ba6e36e44a\"},\"binding\":{\"bytes\":11472,\"sha256\":\"5bb1711be8885ed24ec7f1a399c9579adaed438f556d72f09db4008477ae5652\",\"git_blob\":\"d06d5ead367880f6fc033cb9d3e49a985825f038\"},\"creation\":{\"bytes\":93665,\"sha256\":\"807d2d277f213dbaa0f5409b5bec6d89b95688260c96094ab99f8205d3afe9dd\",\"git_blob\":\"403f7ef58bc5f5bfe5505f569b3142091f34b584\"},\"admission\":{\"bytes\":1312,\"sha256\":\"60131f40c98d611ecace6070a160070ce16be02886f061ae2d065ce61178e8ce\",\"git_blob\":\"28cc10717f2be2a01cfba6e4f67acf8b55825782\"},\"manifest\":{\"bytes\":52944,\"sha256\":\"f62eb3644747053cddab6708c46fab56172756d164b56c73b3ee842175a36137\",\"git_blob\":\"3a4eb18de1f052f4d209c5563ab989196bff8ae1\"},\"source_catalog\":{\"bytes\":28955,\"sha256\":\"6a2b397bbf90648f71fea449f30f31f75f11b34d0414b35939c4719e83f6a6f7\",\"git_blob\":\"fea0ad14d912ace7637953f92c33f3387325b73b\"},\"materialization\":{\"bytes\":1793,\"sha256\":\"9310a56f30806f6e80e229bec08d6d653813bf243ef7c825b1f192aec38c944a\",\"git_blob\":\"addebc31d3b9c64e88e82ddc55f47128d882b341\"},\"physical\":{\"bytes\":1729,\"sha256\":\"e7207a5f4cbfeb95c756b4da4c5074d661a3c3190bfbcbb5c00a06e51ff290b5\",\"git_blob\":\"bc9af5bcd0dfc99b395250a7a87bba193976b8fe\"},\"transport\":{\"bytes\":4848,\"sha256\":\"fe73dd5a9f2a2cff209f6978649e62f5f67e8b23c4ba73cc4da91b1a4363d7a7\",\"git_blob\":\"9fb12949de62dd070fda0e77a2b22f95c2f1f744\"}}")

def validate_stage33_generic_original(available):
    """Copy the exact original 0da object after its separate physical transport."""
    p = STAGE33_GENERIC_COPY_SPEC
    if (len(available) != 21 or p["module"] in available
            or any(i not in available for i in p["imports"])
            or p["source"]["git_blob"] != "0da6458bd5f104e230522520da5220d7a671663a"
            or p["object"]["git_blob"] != "29bb1df349622f89da507ba69ac6d2dac0af3b56"
            or p["status"] != PASS or p["physical_copy_available"] is not True
            or p["no_compile"] is not True or p["no_replay"] is not True
            or p["qualified_receipt"] != STAGE33_GENERIC_EVIDENCE_PINS["receipt"]
            or p["root_adoption"] != STAGE33_GENERIC_EVIDENCE_PINS["root_adoption"]):
        raise RuntimeError("Stage33 requires the exact qualified generic checker and its original parents")
    d = {}
    for name, pin in STAGE33_GENERIC_EVIDENCE_PINS.items():
        if name == "admission":
            if pin["git_blob"] not in RECEIPT_CACHE:
                raw = blob(pin["git_blob"])
                checked(raw, pin, "Exact original generic marker-wrapped admission")
                text = raw.decode("utf-8")
                begin = "<!-- FFBA_ROOT_GENERIC_REPAIR01_FILE_ADMISSIONS_V1 -->"
                end = "<!-- /FFBA_ROOT_GENERIC_REPAIR01_FILE_ADMISSIONS_V1 -->"
                if (not text.startswith(begin + "\n") or not text.endswith("\n" + end)
                        or text.count(begin) != 1 or text.count(end) != 1):
                    raise RuntimeError("Original generic admission delimiters differ")
                RECEIPT_CACHE[pin["git_blob"]] = (json.loads(text[len(begin):-len(end)]), raw)
            d[name], raw = RECEIPT_CACHE[pin["git_blob"]]
            checked(raw, pin, "Exact original generic complete admission")
        else:
            d[name], _ = pinned_json(pin, "Exact generic original copy authority " + name)
    a, r, sm, b = d["root_adoption"], d["receipt"], d["summary"], d["binding"]
    cr, adm, manifest = d["creation"], d["admission"], d["manifest"]
    if (a["schema"] != "P196_ROOT361_GENERIC_REPAIR01_ACTUAL_ADOPTION_V1"
            or a["status"] != "LEAN_KERNEL_AND_IMPORTED_AXIOMS_VERIFIED"
            or a["module"] != p["module"] or a["source"] != p["source"] or a["object"] != p["object"]
            or a["run"] != {"id": 53212757553, "job": 164785214019, "attempt": 1,
                            "head": "56fd15aae371d6561cb0601bce566b9b4291980d"}
            or type(a["run"]["id"]) is not int or type(a["run"]["job"]) is not int
            or a["receipt"] != STAGE33_GENERIC_EVIDENCE_PINS["receipt"]
            or a["summary"] != STAGE33_GENERIC_EVIDENCE_PINS["summary"]
            or a["source_claim_binding"] != STAGE33_GENERIC_EVIDENCE_PINS["binding"]
            or a["original_create_commit"] != p["original_binding_commit"]
            or a["raw_original_log_endpoint_consumed_once"] is not True
            or a["prior_failed_source"] != "27a2eeb40209a286211c29655cb4267722821a76"
            or len(a["checks"]) != 10 or any(x["passed"] is not True for x in a["checks"])):
        raise RuntimeError("Exact original generic checker adoption differs")
    if (type(p["original_run"]) is not int or p["original_run"] != a["run"]["id"]
            or p["original_job"] != a["run"]["job"] or p["original_head"] != a["run"]["head"]
            or p["original_attempt"] != 1 or p["original_invocations"] != 1
            or r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or r["module"] != p["module"] or r["source"] != p["source"] or r["source_after"] != p["source"]
            or r["object"] != p["object"] or r["imports"] != p["imports"]
            or r["source_commit"] != p["original_head"]
            or r["input_manifest"] != STAGE33_GENERIC_EVIDENCE_PINS["manifest"]
            or r["source_catalog"] != STAGE33_GENERIC_EVIDENCE_PINS["source_catalog"]
            or type(r["source_catalog_index"]) is not int or r["source_catalog_index"] != 0
            or type(r["invocations"]) is not int or r["invocations"] != 1
            or r["status"] != PASS or r["verification_status"] != PASS
            or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
            or any(r[k] is not True for k in ("source_entry_claim_created",
                   "root_original_binding_exists", "root_original_binding_validated",
                   "local_exclusive_intent_created", "compile_preserved_before_checker",
                   "provider_source_objects_unchanged"))
            or r["source_entry_claim_created_by_runner"] is not False
            or type(r["accepted_provider_compiles"]) is not int or r["accepted_provider_compiles"] != 0
            or type(r["accepted_provider_replays"]) is not int or r["accepted_provider_replays"] != 0
            or r["expected_public_theorem_audits"] != 8 or r["expected_imported_axiom_reports"] != 8
            or r["expected_existing_api_type_checks"] != []
            or len(r["object_versions"]) != 1
            or r["object_versions"][0]["stage"] != "compile"
            or r["object_versions"][0]["identity"] != p["object"]):
        raise RuntimeError("Original generic source and unchanged object qualification differs")
    checked(r["exact_source_utf8"].encode(), p["source"], "Exact original generic checker source")
    if re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) != p["imports"]:
        raise RuntimeError("Original generic literal imports differ")
    cat = d["source_catalog"]
    if len(cat["sources"]) != 1:
        raise RuntimeError("Original generic selection is not the single original source")
    target = cat["sources"][0]
    for key, wanted in (("module", p["module"]), ("source_identity", p["source"]),
                        ("imports", p["imports"]), ("full_source_utf8", r["exact_source_utf8"]),
                        ("exact_ordered_audit_names", p["ordered_audits"]),
                        ("proof_claim", r["proof_claim"]), ("verification_scope", r["verification_scope"])):
        if target[key] != wanted:
            raise RuntimeError("Original generic complete source-catalog binding differs")
    if (manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or manifest["provider_catalog"] != ORIGINAL_GENERIC_TWO_CATALOG_PIN
            or manifest["source_catalog"] != r["source_catalog"]
            or manifest["controller_identity"] != b["controller"]
            or manifest["limits"] != PINNED_LIMITS
            or manifest["runtime"] != PINNED_RUNTIME or manifest["checker"] != PINNED_CHECKER):
        raise RuntimeError("Original generic frozen runtime/selection differs")
    audit_src = "import " + p["module"] + "\n\n" + "\n\n".join(
        "#print axioms " + name for name in p["ordered_audits"]) + "\n"
    types = r["imported_api_type_checks"]
    if (len(p["ordered_audits"]) != 8 or r["imported_audit_source_utf8"] != audit_src
            or p["imported_audit_source_utf8"] != audit_src
            or types["names"] != [] or types["passed"] is not True
            or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"):
        raise RuntimeError("Original generic exact imported audit source differs")
    checked(audit_src.encode(), types["source"], "Original generic imported audit identity")
    if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original generic exact three stages differ")
    for name, stage in r["stages"].items():
        if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                or stage["wall_timeout"] is not False
                or a["processes"][name] != {k: stage[k] for k in
                                          ("exit_code", "wall_timeout", "elapsed_seconds")}):
            raise RuntimeError("Original generic compile/checker/import process did not pass")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode(), stage[stream + "_identity"], "Original generic " + stream)
    if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
        raise RuntimeError("Original generic exact official module replay differs")
    for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
        got = audit_output(r["stages"][stage], p["ordered_audits"])
        if not got["passed"] or got != r[key] or got["reports"] != a["audits"]:
            raise RuntimeError("Original generic exact eight public axiom reports differ")
    rt = r["runtime_integrity_before"]
    if (rt != r["runtime_integrity_after"] or rt["status"] != "EXACT"
            or rt["standard_catalog"] != M["standard_object_catalog"]
            or rt["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
            or rt["standard_object_count"] != 1471
            or rt["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or rt["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Original generic copied-object runtime differs")
    entry = r["original_entry"]
    if (entry["binding"] != b or entry["binding_identity"] != STAGE33_GENERIC_EVIDENCE_PINS["binding"]
            or entry["binding_identity"] != p["original_binding_identity"]
            or entry["binding_path"] != p["original_binding_path"]
            or entry["commit"] != p["original_binding_commit"]
            or entry["created_by_this_controller"] is not False
            or entry["repository_write_by_runner"] is not False
            or entry["readback_complete"] is not True
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
            or b["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            or b["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or b["repository"] != REPO or b["branch"] != "main"
            or type(b["run_id"]) is not str or b["run_id"] != str(p["original_run"])
            or type(b["job_id"]) is not int or b["job_id"] != p["original_job"]
            or type(b["run_attempt"]) is not int or b["run_attempt"] != 1
            or b["head"] != p["original_head"] or b["module"] != p["module"] or b["source"] != p["source"]
            or b["ordered_audits"] != p["ordered_audits"] or b["manifest"] != r["input_manifest"]
            or b["source_catalog"] != r["source_catalog"] or b["provider_catalog"] != ORIGINAL_GENERIC_TWO_CATALOG_PIN
            or b["max_original_compiler_entries"] != 1 or b["owner_anchor"] != 8211901373
            or b["root_create_only_file_required"] is not True
            or b["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Original generic complete first-entry binding differs")
    plans = [{"kind": "COPIED_EXACT_PROVIDER", "module": q["module"],
              "source": q["source"], "object": q["object"]} for q in GENERIC_PROVIDER_SPECS]
    resolved = [dict(plan, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for plan in plans]
    if ([q["module"] for q in GENERIC_PROVIDER_SPECS] != p["imports"]
            or b["direct_project_dependency_plan"] != plans
            or entry["resolved_project_providers_before_entry"] != resolved):
        raise RuntimeError("Original generic exact two accepted copied parents differ")
    if (set(cr["arguments"]) != {"repository_full_name", "branch", "path", "message", "content"}
            or cr["tool"] != "mcp__codex_apps__github_create_file"
            or cr["arguments"]["repository_full_name"] != REPO or cr["arguments"]["branch"] != "main"
            or cr["arguments"]["path"] != entry["binding_path"]
            or cr["source_git_blob"] != p["source"]["git_blob"]
            or cr["binding_identity"] != entry["binding_identity"] or cr["binding"] != b
            or cr["original_response"].get("isError", False) is not False
            or cr["original_response"]["structuredContent"] != {"commit_sha": entry["commit"]}
            or cr["full_commit_response"].get("isError", False) is not False
            or cr["full_file_readback"].get("isError", False) is not False
            or cr["full_file_readback"]["structuredContent"]["content"] != cr["arguments"]["content"]
            or cr["full_file_readback"]["structuredContent"]["sha"] != entry["binding_identity"]["git_blob"]):
        raise RuntimeError("Original generic full supported create-file custody differs")
    checked(cr["arguments"]["content"].encode(), entry["binding_identity"], "Original generic create-file bytes")
    commit = json.loads(cr["full_commit_response"]["structuredContent"]["content"])
    if (json.loads(cr["arguments"]["content"]) != b
            or commit != cr["full_creation_commit"] or commit["sha"] != entry["commit"]
            or len(commit["parents"]) != 1 or len(commit["files"]) != 1
            or commit["files"][0]["status"] != "added"
            or commit["files"][0]["filename"] != entry["binding_path"]
            or commit["files"][0]["sha"] != entry["binding_identity"]["git_blob"]):
        raise RuntimeError("Original generic creation is not its exact single-added commit")
    expected_entry = {
        "source_git_blob": p["source"]["git_blob"], "tool": "mcp__codex_apps__github_create_file",
        "request": {"repository_full_name": REPO, "branch": "main", "path": entry["binding_path"],
                    "content_identity": entry["binding_identity"], "sha_argument_supplied": False},
        "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
        "response": {"commit_sha": entry["commit"]},
    }
    if (set(adm) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            or adm["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1"
            or adm["repository"] != REPO or type(adm["run_id"]) is not str
            or adm["run_id"] != str(p["original_run"]) or adm["run_attempt"] != 1
            or adm["head"] != p["original_head"] or adm["manifest"] != r["input_manifest"]
            or adm["entries"] != [expected_entry]
            or entry["creation_authority"]["original_connector_record"] != expected_entry
            or entry["creation_authority"]["commit"] != entry["commit"]
            or entry["creation_authority"]["single_added_file_commit_verified"] is not True
            or entry["creation_authority"]["creation_method_authority"] !=
               "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or entry["creation_authority"]["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original generic exact seven-field owner admission differs")
    if (sm["run_id"] != str(p["original_run"]) or sm["head"] != p["original_head"]
            or sm["status"] != "PASS" or len(sm["targets"]) != 1
            or sm["targets"][0]["module"] != p["module"] or sm["targets"][0]["source"] != p["source"]
            or sm["targets"][0]["status"] != PASS or sm["targets"][0]["verification_status"] != PASS
            or sm["targets"][0]["invocations"] != 1 or sm["targets"][0]["original_entry"] != entry
            or sm["accepted_provider_compiles"] != 0 or sm["accepted_provider_replays"] != 0
            or sm["repository_api_mutations"] != 0 or sm["p196_impossibility_claims"] != 0
            or sm["audit_probe"]["status"] != "PROBE_PASS_NO_P196_CREDIT"
            or sm["audit_probe"]["carrier"]["artifact_id"] != b["probe_artifact"]
            or sm["initial_context_carrier"]["artifact_id"] != b["initial_context_artifact"]):
        raise RuntimeError("Original generic single-entry terminal qualification differs")
    tr, rb, mat, tp = d["transport"], d["physical"], d["materialization"], p["transport"]
    if (mat["schema"] != "P196_ROOT361_GENERIC_REPAIR01_ACCEPTED_OBJECT_MATERIALIZATION_V1"
            or mat["status"] != "PHYSICAL_ORIGINAL_OBJECT_AVAILABLE"
            or mat["module"] != p["module"] or mat["source"] != p["source"] or mat["object"] != p["object"]
            or mat["original_adoption"] != p["root_adoption"]
            or mat["original_receipt"] != p["qualified_receipt"]
            or mat["transport_receipt"] != STAGE33_GENERIC_EVIDENCE_PINS["transport"]
            or mat["physical_receipt"] != STAGE33_GENERIC_EVIDENCE_PINS["physical"]
            or mat["payload_commit"] != p["raw_object_publication"]["commit"]
            or mat["payload_path"] != p["raw_object_publication"]["path"]
            or mat["transport_run"] != 53215127476 or mat["transport_job"] != 164792692724
            or mat["transport_head"] != "90bb5594ba03d82f6eef2340dfe95545817cded1"
            or any(mat[k] != 0 for k in ("original_proof_replays", "new_theorems", "source_entries",
                                        "original_proof_log_endpoint_recalls"))
            or p["materialization"] != STAGE33_GENERIC_EVIDENCE_PINS["materialization"]
            or p["full_binary_readback"] != STAGE33_GENERIC_EVIDENCE_PINS["physical"]
            or p["exact_transport_receipt"] != STAGE33_GENERIC_EVIDENCE_PINS["transport"]
            or tp != {"kind": "RAW_GIT", "payload": p["object"]}):
        raise RuntimeError("Original generic accepted-object materialization differs")
    carrier = r["compile_carrier"]
    if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            or tr["source"] != p["source"] or tr["object"] != p["object"]
            or tr["original_full_PASS_receipt"] != p["qualified_receipt"]
            or tr["Root_adoption"] != p["root_adoption"]
            or type(tr["original_run"]) is not int or tr["original_run"] != p["original_run"]
            or tr["original_head"] != p["original_head"]
            or tr["artifact_id"] != carrier["artifact_id"] or tr["artifact_name"] != carrier["artifact_name"]
            or tr["outer_archive"] != carrier["outer_archive"] or tr["package"] != carrier["package"]
            or tr["package_member"] != carrier["package_member"]
            or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
            or type(tr["current_run"]) is not str or tr["current_run"] != str(mat["transport_run"])
            or tr["current_head"] != mat["transport_head"] or tr["current_attempt"] != 1
            or tr["chunk_bytes"] != 16384 or tr["chunk_count"] != (p["object"]["bytes"] + 16383) // 16384
            or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations", "source_entries",
                   "provider_rebuilds", "original_job_log_endpoint_reads", "repository_mutations",
                   "archive_extractions_to_filesystem", "non_object_tar_file_contents_read", "request_retries"))
            or tr["signed_redirect_authorization_forwarded"] is not False
            or a["compile_carrier"] != carrier):
        raise RuntimeError("Exact original generic object transport custody differs")
    if (not 3 <= len(tr["requests"]) <= 4
            or [x["label"] for x in tr["requests"][:3]] !=
               ["activation_commit", "artifact_metadata", "artifact_zip"]
            or any(x["method"] != "GET" for x in tr["requests"])
            or any(x["authorization_attached"] is not True for x in tr["requests"][:3])
            or tr["requests"][0]["status"] != 200 or tr["requests"][1]["status"] != 200):
        raise RuntimeError("Exact generic transport request history differs")
    if len(tr["requests"]) == 4:
        last = tr["requests"][3]
        if (tr["requests"][2]["status"] not in (301, 302, 303, 307, 308)
                or last["label"] != "signed_artifact_zip" or last["status"] != 200
                or last["authorization_attached"] is not False):
            raise RuntimeError("Exact generic transport signed redirect differs")
    elif tr["requests"][2]["status"] != 200:
        raise RuntimeError("Exact generic direct artifact transport did not pass")
    if (rb["schema"] != "P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1"
            or rb["status"] != "EXACT_FULL_BYTES_PASS" or rb["module"] != p["module"]
            or rb["source"] != p["source"] or rb["accepted_object"] != p["object"]
            or rb["payload"] != p["object"] or rb["carrier_kind"] != "RAW_GIT"
            or rb["repository"] != REPO or rb["commit"] != mat["payload_commit"]
            or rb["path"] != mat["payload_path"] or rb["encoding"] != "base64"
            or rb["full_base64_equal"] is not True or rb["full_decoded_payload_identity_checked"] is not True
            or rb["original_acceptance"] != p["root_adoption"]
            or rb["original_compile_receipt"] != p["qualified_receipt"]
            or rb["transport_receipt"] != STAGE33_GENERIC_EVIDENCE_PINS["transport"]
            or rb["descriptor"] is not None or rb["proof_replays"] != 0):
        raise RuntimeError("Generic accepted object full physical readback differs")
    return d

CURRENT_PROVIDER_AUTHORITY_PINS = json.loads("{\"original17_catalog\":{\"bytes\":646222,\"sha256\":\"d35790e3b4e333746b106e4c51c55f7c5a60d4fa5972a94087dc67a4e233cb7e\",\"git_blob\":\"a037b6f10a2d1dd7f961cd69cfe40276bd3e19f0\"},\"generic_two_catalog\":{\"bytes\":148889,\"sha256\":\"684ac07f5e84549dff52dae6cbe1873e6211100cbdda32325076c9fa6c3083ea\",\"git_blob\":\"d55c19e9c8adbfc368722757e81e985c08ac9e0e\"}}")
WORDS_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"object\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":44379,\"sha256\":\"5f8f4eb4a30b70d29abe3c4eea488bd866ed5ebc8d7fa14df9abc9c4cf7232ff\",\"git_blob\":\"aaba22171d70c30c38fe87a18c4d219eb398b325\"},\"root_adoption\":{\"bytes\":5388,\"sha256\":\"32c79433512892d677a49fb75ae7c549ca772634f18a04b31a9573acd41bb20c\",\"git_blob\":\"4bd390ed8da35b25703da27100dce0ca24b72f74\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\",\"P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeWords\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\\n\",\"original_run\":53228515945,\"original_job\":164835776800,\"original_head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ROOT_CREATED_GLOBAL_ORIGINAL\",\"original_binding_identity\":{\"bytes\":10501,\"sha256\":\"edf7e3a42168cf876ee2ade57afb75f153b21dd024e66640aead31331ddd7acc\",\"git_blob\":\"8a4fe81414649d63d4f07255555954d8c1784377\"},\"original_binding_commit\":\"f372d2c5d88ca9bc1ca5b003f94755542cd5405a\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/544a3eaefcee1d7be43e7379253c783bea3f09a0.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"physical_copy_available\":true,\"qualification\":\"The original target003 compile, same-object official checker and two ordered imported audits passed. Exact separate once-only artifact transport and full physical Git readback bind that same original object; no accepted source is rebuilt.\",\"exact_transport_receipt\":{\"bytes\":4837,\"sha256\":\"2e3bfc39893dc3a3dcf2c3ee3683511188523b0b2dff9ba4e9fec1046451cf6e\",\"git_blob\":\"ffbb6b1ee484dfbeee445d6b95ec56bcd047f6a7\"},\"full_binary_readback\":{\"bytes\":1725,\"sha256\":\"a1623dbda69efebec4a27a7b23b1111ba6dd5e1c34800af3a2ff0acd869eb310\",\"git_blob\":\"2c790bba1e54c52edd5ac438b73bd12f09d89d82\"},\"raw_object_publication\":{\"commit\":\"7934083926efbd610c3e497ccb89d9640ef342a2\",\"path\":\"research/checkpoints/original196-stage33-words544a-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreeWords.olean\"},\"materialization\":{\"bytes\":2063,\"sha256\":\"73d2f6a1a23053e1fdbda9ac50d8407319bfddad26ee13875e0ebb83ea4a880f\",\"git_blob\":\"f241b9f28ff2eac08f1540496847841c53bd1e87\"}}")
WORDS_EVIDENCE_PINS = json.loads("{\"receipt\":{\"bytes\":44379,\"sha256\":\"5f8f4eb4a30b70d29abe3c4eea488bd866ed5ebc8d7fa14df9abc9c4cf7232ff\",\"git_blob\":\"aaba22171d70c30c38fe87a18c4d219eb398b325\"},\"root_adoption\":{\"bytes\":5388,\"sha256\":\"32c79433512892d677a49fb75ae7c549ca772634f18a04b31a9573acd41bb20c\",\"git_blob\":\"4bd390ed8da35b25703da27100dce0ca24b72f74\"},\"transport\":{\"bytes\":4837,\"sha256\":\"2e3bfc39893dc3a3dcf2c3ee3683511188523b0b2dff9ba4e9fec1046451cf6e\",\"git_blob\":\"ffbb6b1ee484dfbeee445d6b95ec56bcd047f6a7\"},\"physical\":{\"bytes\":1725,\"sha256\":\"a1623dbda69efebec4a27a7b23b1111ba6dd5e1c34800af3a2ff0acd869eb310\",\"git_blob\":\"2c790bba1e54c52edd5ac438b73bd12f09d89d82\"},\"materialization\":{\"bytes\":2063,\"sha256\":\"73d2f6a1a23053e1fdbda9ac50d8407319bfddad26ee13875e0ebb83ea4a880f\",\"git_blob\":\"f241b9f28ff2eac08f1540496847841c53bd1e87\"},\"original_manifest\":{\"bytes\":103532,\"sha256\":\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\",\"git_blob\":\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\"},\"original_source_catalog\":{\"bytes\":1608045,\"sha256\":\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\",\"git_blob\":\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\"},\"original_provider_catalog\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"original_summary\":{\"bytes\":55674,\"sha256\":\"da519aca76c87222aa50b1fcfd7b047770cefc2110ef18f0969b59b2e88249cf\",\"git_blob\":\"10284cbf1c367d7369884b386e737fc6053176d5\"}}")
WORDS_COPY_VALIDATED = False
STAGE33_THREE_PROVIDER_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"object\":{\"bytes\":8129304,\"sha256\":\"6c26f520de1fa119b51a2e4d7ee69b3fa98a32f4da2698be200c16a7a751ab92\",\"git_blob\":\"538e700aa62086d02cbd3d68e96ed128590be978\"},\"imports\":[\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":122885,\"sha256\":\"1fce2eb082d713508b27acc147a89c75f148a4bda6fd77ebfd288d91b76f4c69\",\"git_blob\":\"e4c1c99e8a14137a116aa8691dfe1f6e4f54add2\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCompactMachine\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":12643,\"sha256\":\"5d0b67878ae678e63159d4fc1a6ef0b1aeeb07f2f1b10e0dbaf38bf708e3a9b6\",\"git_blob\":\"1cdafcce8ca6a2dbf3d897c44a88680d660e08c7\"},\"original_binding_commit\":\"177f2bef52d00b8c4d7af73c424e5bd60e761c82\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/994a7e69a80cafe30ba2e1c873d86e76fa3ee70b.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ROOT361_ORIGINAL_TARGET_V1\",\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"payload\":{\"bytes\":2003226,\"git_blob\":\"f030b5bc543f44e68cff1b82e6eb3b39980d2a7f\",\"sha256\":\"61849a0685af2b644d58199796ee9eacdc6826e3056f64f18d257521ba9936d9\"},\"descriptor\":{\"bytes\":1074,\"git_blob\":\"d29bc3dc131fba8b11d7152481a378d985797ed6\",\"sha256\":\"57330a9d95005a6867f60ead4236fc59acc5cb6c12e38a930da3ba16fe6dd172\"},\"maximum_decoded_bytes\":8129305},\"physical_copy_available\":true,\"exact_transport_receipt\":{\"bytes\":5497,\"sha256\":\"e1f5a89d47ec5f78a85d8cba3283c109c48b67d5c7e7a53b1719601759b2bb63\",\"git_blob\":\"c0956d3069ee6ba6a136624abf154cae4c202010\"},\"full_binary_readback\":{\"bytes\":2762612,\"sha256\":\"f82dc2c0b0d7a51ff162259ed04b9b4f14b1cf1444bbb2df7ff42af2783a8df5\",\"git_blob\":\"59d10110bf36dafd90e9a6d9eefdc7b19a5df835\"},\"root_reconstruction\":{\"bytes\":21694,\"sha256\":\"b549733b9fe2dbfa8954f581c865d1068e3dc04838aeb325034757cac6ac92e8\",\"git_blob\":\"20a70fd4735b02ead7f8d5afa8cdb82bd351acd2\"},\"payload_publication\":{\"commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"path\":\"research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01/object/538e700aa62086d02cbd3d68e96ed128590be978.olean.zlib\"},\"qualification\":\"Original compile, same-object official checker and exact imported audits passed once. The separate original artifact transport and supported physical readback bind this same object. No accepted source is rebuilt or replayed.\"},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"object\":{\"bytes\":10203248,\"sha256\":\"473c0e62f09afae4580f8b72346a36591f021d3bdcd17db7e45f0a416ca003c4\",\"git_blob\":\"90ec0a9ae824ac4625e510634f7fbc6b885a7342\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":191746,\"sha256\":\"b98c23e1fab47fed001aaa1bfbf0976132a17150c2ac171ff22b9c9a3765345e\",\"git_blob\":\"d689ddc3dbde335aef35d5d9c0bd626fa92b8ae5\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":16987,\"sha256\":\"9ae6ab73572acfea6ae1385d449f32139ff3b827d70a5ba18ddab84bac34e108\",\"git_blob\":\"a8f08c2569fb6aa1b0b5b96c35a8e5ca93f625f6\"},\"original_binding_commit\":\"70e19c332c1d64818dfa7d3c6b6ce7eb7e80509c\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/deefa852a33bb36b3453898fae41bbe482581f65.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"payload\":{\"bytes\":2362077,\"git_blob\":\"7599e94afd646e2d574a69783357200a8840ae06\",\"sha256\":\"6864130546d9337b163b6e924ec5a783e1f5d895f61f1cebc12555aee0ff6509\"},\"descriptor\":{\"bytes\":1077,\"git_blob\":\"8c15a41b862ec16d028b080f1e10e6584b672ee0\",\"sha256\":\"a37fa8d6013a5be7b455a2dd1d94fb0c90f571c400c11cf05879f7d5c8a0012c\"},\"maximum_decoded_bytes\":10203249},\"physical_copy_available\":true,\"exact_transport_receipt\":{\"bytes\":5506,\"sha256\":\"0aa40ac61f885114ae893a812e2fdbcd86bdf7e407a257298b5f7cd762c93a42\",\"git_blob\":\"3c4fb17133bce1a487473960d3340d12da102087\"},\"full_binary_readback\":{\"bytes\":3257033,\"sha256\":\"b2d6025f61f466c9368508499df3f92e22b3d42c081f9a6330832e1d66e0bd42\",\"git_blob\":\"82c85cff72d143f9abf9da4aabffd675881b7ee4\"},\"root_reconstruction\":{\"bytes\":25281,\"sha256\":\"17fb5b4e8e060c4288f1d601ffa2923f71f747fa7819a15b46466af4df93deb1\",\"git_blob\":\"1df777b9ca9dde575e24032408023fe0e1031731\"},\"payload_publication\":{\"commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"path\":\"research/checkpoints/original196-stage33-compact-execution-object-once-zlib-transport01/object/90ec0a9ae824ac4625e510634f7fbc6b885a7342.olean.zlib\"},\"qualification\":\"Original compile, same-object official checker and exact imported audits passed once. The separate original artifact transport and supported physical readback bind this same object. No accepted source is rebuilt or replayed.\"},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"object\":{\"bytes\":887168,\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\",\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":103995,\"sha256\":\"89b5850cb84c0b349a54a356f7ffc6df8a33119a09109a800f78f72170b9689d\",\"git_blob\":\"3861b41ebdf6729cbb19f7edad274cd160672355\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreePrefixFamily\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":16388,\"sha256\":\"9940c28ed858b6423fbaebe0a2b9bb7f9338a907718ed7b86dde07b426b13970\",\"git_blob\":\"ef9ae0dc520e807bbfad2210a5cccd0862784c8c\"},\"original_binding_commit\":\"2073d607f01de594ade1019853dcbf4dbdf68cb4\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":887168,\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\",\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\"}},\"physical_copy_available\":true,\"exact_transport_receipt\":{\"bytes\":4859,\"sha256\":\"d56bf93ad62602fe9a404fb5feb47ca5dd6b1d2414c8455aeb29915b3345d7f9\",\"git_blob\":\"2495dcf9220c24127299cdc01ebfd3aec90d4997\"},\"full_binary_readback\":{\"bytes\":1224748,\"sha256\":\"d165e742ef7e1f5e50a3727d98699a1d8165b4c90ba3d0760c94ff11f24c6fb4\",\"git_blob\":\"a53a3fcb1505909295c61b507a325bc251ba6453\"},\"root_reconstruction\":{\"bytes\":10079,\"sha256\":\"920167e02b9571da76214643dc924bae87134af8f7545dc47fab51a7fdb663fa\",\"git_blob\":\"d2777c1edad8dc663141948676b77a655c5ad716\"},\"payload_publication\":{\"commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"path\":\"research/checkpoints/original196-stage33-prefix-family-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreePrefixFamily.olean\"},\"qualification\":\"Original compile, same-object official checker and exact imported audits passed once. The separate original artifact transport and supported physical readback bind this same object. No accepted source is rebuilt or replayed.\"}]")
STAGE33_THREE_ORIGIN_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"object\":{\"bytes\":8129304,\"sha256\":\"6c26f520de1fa119b51a2e4d7ee69b3fa98a32f4da2698be200c16a7a751ab92\",\"git_blob\":\"538e700aa62086d02cbd3d68e96ed128590be978\"},\"imports\":[\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":122885,\"sha256\":\"1fce2eb082d713508b27acc147a89c75f148a4bda6fd77ebfd288d91b76f4c69\",\"git_blob\":\"e4c1c99e8a14137a116aa8691dfe1f6e4f54add2\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCompactMachine\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":12643,\"sha256\":\"5d0b67878ae678e63159d4fc1a6ef0b1aeeb07f2f1b10e0dbaf38bf708e3a9b6\",\"git_blob\":\"1cdafcce8ca6a2dbf3d897c44a88680d660e08c7\"},\"original_binding_commit\":\"177f2bef52d00b8c4d7af73c424e5bd60e761c82\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/994a7e69a80cafe30ba2e1c873d86e76fa3ee70b.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ROOT361_ORIGINAL_TARGET_V1\"},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"object\":{\"bytes\":10203248,\"sha256\":\"473c0e62f09afae4580f8b72346a36591f021d3bdcd17db7e45f0a416ca003c4\",\"git_blob\":\"90ec0a9ae824ac4625e510634f7fbc6b885a7342\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":191746,\"sha256\":\"b98c23e1fab47fed001aaa1bfbf0976132a17150c2ac171ff22b9c9a3765345e\",\"git_blob\":\"d689ddc3dbde335aef35d5d9c0bd626fa92b8ae5\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":16987,\"sha256\":\"9ae6ab73572acfea6ae1385d449f32139ff3b827d70a5ba18ddab84bac34e108\",\"git_blob\":\"a8f08c2569fb6aa1b0b5b96c35a8e5ca93f625f6\"},\"original_binding_commit\":\"70e19c332c1d64818dfa7d3c6b6ce7eb7e80509c\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/deefa852a33bb36b3453898fae41bbe482581f65.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\"},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"object\":{\"bytes\":887168,\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\",\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":103995,\"sha256\":\"89b5850cb84c0b349a54a356f7ffc6df8a33119a09109a800f78f72170b9689d\",\"git_blob\":\"3861b41ebdf6729cbb19f7edad274cd160672355\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreePrefixFamily\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":16388,\"sha256\":\"9940c28ed858b6423fbaebe0a2b9bb7f9338a907718ed7b86dde07b426b13970\",\"git_blob\":\"ef9ae0dc520e807bbfad2210a5cccd0862784c8c\"},\"original_binding_commit\":\"2073d607f01de594ade1019853dcbf4dbdf68cb4\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\"}]")
STAGE33_THREE_ORIGINAL_PINS = json.loads("{\"original_manifest\":{\"bytes\":433917,\"sha256\":\"c732adbb1790e00e201032eb270eba117a3d10148f9d08cd12d468b9b5f3e327\",\"git_blob\":\"a85f68cc618388c308e9cdff57deb758d185a046\"},\"original_source_catalog\":{\"bytes\":1594135,\"sha256\":\"ae0d673d5fd529bfdfc4756bf932838e8e3d17df4552e3984d7a5f4325bd2b03\",\"git_blob\":\"c176a6d659225d75d4a6104a318f4253ff04975c\"},\"original_provider_catalog\":{\"bytes\":75305,\"sha256\":\"09011c4031edcaf907333643f1eaec987c9d940429c7c0011e3b801940fff553\",\"git_blob\":\"8ea7f93c96df15e0d65e7a2d6c460c40ee287a29\"},\"original_summary\":{\"bytes\":266322,\"sha256\":\"f9935ea0582db2f22e3b37201d96d2cdefb8dc9a5cbfc0e195650c593819618b\",\"git_blob\":\"20bc916db2da3d18b644bcd28034a11a1437954e\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"machine_receipt\":{\"bytes\":122885,\"sha256\":\"1fce2eb082d713508b27acc147a89c75f148a4bda6fd77ebfd288d91b76f4c69\",\"git_blob\":\"e4c1c99e8a14137a116aa8691dfe1f6e4f54add2\"},\"execution_receipt\":{\"bytes\":191746,\"sha256\":\"b98c23e1fab47fed001aaa1bfbf0976132a17150c2ac171ff22b9c9a3765345e\",\"git_blob\":\"d689ddc3dbde335aef35d5d9c0bd626fa92b8ae5\"},\"prefix_receipt\":{\"bytes\":103995,\"sha256\":\"89b5850cb84c0b349a54a356f7ffc6df8a33119a09109a800f78f72170b9689d\",\"git_blob\":\"3861b41ebdf6729cbb19f7edad274cd160672355\"},\"machine_creation\":{\"bytes\":101367,\"sha256\":\"3e80fe8c6aba98f67f997cc443f99f08f4a288893b3d1875e8654196c35f8a52\",\"git_blob\":\"7ef80553d910b9cff07d9e0c98eb0bd11de8f924\"},\"execution_creation\":{\"bytes\":130527,\"sha256\":\"7059105843f1ffc3d2b973504105b3282d9666cc58eb2892c2e5596d605c4b87\",\"git_blob\":\"9f3079ea60d931c414fabd320005c9e58d94af0a\"},\"prefix_creation\":{\"bytes\":126753,\"sha256\":\"02d46187b93b0e38dda8890936322a337eb746df7e243527ea6ad1d22ccfc324\",\"git_blob\":\"55e973c5aee83ff067e6cb1616389082595dae0c\"}}")
STAGE33_THREE_RAW_ADMISSION_PIN = json.loads("{\"bytes\":4786,\"sha256\":\"2ecdba63bd377b23ad66641227a7d9611311e89745beeddefbef96f3c224570a\",\"git_blob\":\"2ac2731a9351433beec7d489b6b656d2fc2d7d06\"}")
STAGE33_PRIOR23_CATALOG_PIN = json.loads("{\"bytes\":75305,\"sha256\":\"09011c4031edcaf907333643f1eaec987c9d940429c7c0011e3b801940fff553\",\"git_blob\":\"8ea7f93c96df15e0d65e7a2d6c460c40ee287a29\"}")
STAGE33_PRIOR_CONTROLLER_PIN = json.loads("{\"bytes\":552227,\"sha256\":\"560a035148acad67d8c1b348cb9096007e3b16bcfe2a8b129dd01ff7107d9f27\",\"git_blob\":\"ef971bb807c43364317e64eac09f0d22694f4954\"}")
STAGE33_THREE_TRANSPORT_PINS = json.loads("{\"machine_transport\":{\"bytes\":5497,\"sha256\":\"e1f5a89d47ec5f78a85d8cba3283c109c48b67d5c7e7a53b1719601759b2bb63\",\"git_blob\":\"c0956d3069ee6ba6a136624abf154cae4c202010\"},\"machine_physical\":{\"bytes\":2762612,\"sha256\":\"f82dc2c0b0d7a51ff162259ed04b9b4f14b1cf1444bbb2df7ff42af2783a8df5\",\"git_blob\":\"59d10110bf36dafd90e9a6d9eefdc7b19a5df835\"},\"machine_reconstruction\":{\"bytes\":21694,\"sha256\":\"b549733b9fe2dbfa8954f581c865d1068e3dc04838aeb325034757cac6ac92e8\",\"git_blob\":\"20a70fd4735b02ead7f8d5afa8cdb82bd351acd2\"},\"machine_transport_manifest\":{\"bytes\":3170,\"sha256\":\"5428515d113efd9ecf01a4baffc0a5fbf2bcc3d94ee0f9c9624cd3e4b36185a8\",\"git_blob\":\"e69efe8dfb26576075a3f5c1035a0d959b9ede45\"},\"machine_descriptor\":{\"bytes\":1074,\"sha256\":\"57330a9d95005a6867f60ead4236fc59acc5cb6c12e38a930da3ba16fe6dd172\",\"git_blob\":\"d29bc3dc131fba8b11d7152481a378d985797ed6\"},\"execution_transport\":{\"bytes\":5506,\"sha256\":\"0aa40ac61f885114ae893a812e2fdbcd86bdf7e407a257298b5f7cd762c93a42\",\"git_blob\":\"3c4fb17133bce1a487473960d3340d12da102087\"},\"execution_physical\":{\"bytes\":3257033,\"sha256\":\"b2d6025f61f466c9368508499df3f92e22b3d42c081f9a6330832e1d66e0bd42\",\"git_blob\":\"82c85cff72d143f9abf9da4aabffd675881b7ee4\"},\"execution_reconstruction\":{\"bytes\":25281,\"sha256\":\"17fb5b4e8e060c4288f1d601ffa2923f71f747fa7819a15b46466af4df93deb1\",\"git_blob\":\"1df777b9ca9dde575e24032408023fe0e1031731\"},\"execution_transport_manifest\":{\"bytes\":3182,\"sha256\":\"5fc6c2ffa48de556dddaad24f5c314f731ebea73f52c3b88495d2a8d90aef5c5\",\"git_blob\":\"bbdc8de6658307d7eee47ec1560ba5b40311b7a5\"},\"execution_descriptor\":{\"bytes\":1077,\"sha256\":\"a37fa8d6013a5be7b455a2dd1d94fb0c90f571c400c11cf05879f7d5c8a0012c\",\"git_blob\":\"8c15a41b862ec16d028b080f1e10e6584b672ee0\"},\"prefix_transport\":{\"bytes\":4859,\"sha256\":\"d56bf93ad62602fe9a404fb5feb47ca5dd6b1d2414c8455aeb29915b3345d7f9\",\"git_blob\":\"2495dcf9220c24127299cdc01ebfd3aec90d4997\"},\"prefix_physical\":{\"bytes\":1224748,\"sha256\":\"d165e742ef7e1f5e50a3727d98699a1d8165b4c90ba3d0760c94ff11f24c6fb4\",\"git_blob\":\"a53a3fcb1505909295c61b507a325bc251ba6453\"},\"prefix_reconstruction\":{\"bytes\":10079,\"sha256\":\"920167e02b9571da76214643dc924bae87134af8f7545dc47fab51a7fdb663fa\",\"git_blob\":\"d2777c1edad8dc663141948676b77a655c5ad716\"},\"prefix_transport_manifest\":{\"bytes\":2945,\"sha256\":\"f6a2b1666402f44bf2435506423782658b7cc082fa41c4771b97010a8d6502fc\",\"git_blob\":\"0fd0859e74d859fcceab47dbbf39ba58dae3c37c\"}}")
STAGE33_THREE_TRANSPORT_EXPECTATIONS = json.loads("[{\"role\":\"machine\",\"mode\":\"BOUNDED_ZLIB_GIT\",\"run\":\"53243386338\",\"job\":164883642168,\"head\":\"8a6e4faedd0243a1fd2d914c4a65fc2afba3cbc4\",\"controller\":{\"bytes\":20826,\"git_blob\":\"59d805899a426077428eeb70a4d35faf17199ab4\",\"sha256\":\"79a1637a551af8f1329884424dc361d272d86d4fb364641fac89b9975b43953b\"},\"manifest\":{\"bytes\":3170,\"git_blob\":\"e69efe8dfb26576075a3f5c1035a0d959b9ede45\",\"sha256\":\"5428515d113efd9ecf01a4baffc0a5fbf2bcc3d94ee0f9c9624cd3e4b36185a8\"},\"prefix\":\"research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01\",\"workflow_path\":\".github/workflows/original196-stage33-compact-machine-object-once-zlib-transport01.yml\",\"limits\":{\"address_space_bytes\":536870912,\"chunk_bytes\":16384,\"cpu_seconds\":60,\"http_requests\":4,\"http_seconds\":20,\"maximum_chunks\":256,\"members\":16,\"metadata_bytes\":1048576,\"signed_redirects\":1,\"tar_bytes\":16777216,\"wall_seconds\":180},\"tar_members\":[{\"bytes\":78507,\"name\":\"source/P196/OriginalCountObserver/StageThirtyThreeCompactMachine.lean\"},{\"bytes\":107860,\"name\":\"compile_receipt.json\"},{\"bytes\":1939,\"name\":\"compile.stdout.txt\"},{\"bytes\":0,\"name\":\"compile.stderr.txt\"},{\"bytes\":8129304,\"name\":\"object/P196/OriginalCountObserver/StageThirtyThreeCompactMachine.olean\"}],\"chunk_count\":123,\"payload\":{\"bytes\":2003226,\"sha256\":\"61849a0685af2b644d58199796ee9eacdc6826e3056f64f18d257521ba9936d9\",\"git_blob\":\"f030b5bc543f44e68cff1b82e6eb3b39980d2a7f\"},\"descriptor\":{\"bytes\":1074,\"sha256\":\"57330a9d95005a6867f60ead4236fc59acc5cb6c12e38a930da3ba16fe6dd172\",\"git_blob\":\"d29bc3dc131fba8b11d7152481a378d985797ed6\"},\"physical_commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"physical_path\":\"research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01/object/538e700aa62086d02cbd3d68e96ed128590be978.olean.zlib\",\"root_decoder\":{\"bytes\":11141,\"sha256\":\"2e59684e1091604e8551d39ed78b3a113399231894330cd376fd43f775582343\",\"git_blob\":\"7862a806a61658516d8cde10d6ff8b21dd534922\"}},{\"role\":\"execution\",\"mode\":\"BOUNDED_ZLIB_GIT\",\"run\":\"53243702933\",\"job\":164884654012,\"head\":\"00628ba4d68efec4285a64eeac23c8f39df13029\",\"controller\":{\"bytes\":20836,\"git_blob\":\"53abc46716dbb096b65f22af3453b57a38f8bf1f\",\"sha256\":\"8a599a8c1987ee3df062d282fb9c7936ac3d4ff2fff49df1670b05533beae1cc\"},\"manifest\":{\"bytes\":3182,\"git_blob\":\"bbdc8de6658307d7eee47ec1560ba5b40311b7a5\",\"sha256\":\"5fc6c2ffa48de556dddaad24f5c314f731ebea73f52c3b88495d2a8d90aef5c5\"},\"prefix\":\"research/checkpoints/original196-stage33-compact-execution-object-once-zlib-transport01\",\"workflow_path\":\".github/workflows/original196-stage33-compact-execution-object-once-zlib-transport01.yml\",\"limits\":{\"address_space_bytes\":536870912,\"chunk_bytes\":16384,\"cpu_seconds\":60,\"http_requests\":4,\"http_seconds\":20,\"maximum_chunks\":256,\"members\":16,\"metadata_bytes\":1048576,\"signed_redirects\":1,\"tar_bytes\":16777216,\"wall_seconds\":180},\"tar_members\":[{\"bytes\":95023,\"name\":\"source/P196/OriginalCountObserver/StageThirtyThreeCompactExecution.lean\"},{\"bytes\":176386,\"name\":\"compile_receipt.json\"},{\"bytes\":702,\"name\":\"compile.stdout.txt\"},{\"bytes\":0,\"name\":\"compile.stderr.txt\"},{\"bytes\":10203248,\"name\":\"object/P196/OriginalCountObserver/StageThirtyThreeCompactExecution.olean\"}],\"chunk_count\":145,\"payload\":{\"bytes\":2362077,\"sha256\":\"6864130546d9337b163b6e924ec5a783e1f5d895f61f1cebc12555aee0ff6509\",\"git_blob\":\"7599e94afd646e2d574a69783357200a8840ae06\"},\"descriptor\":{\"bytes\":1077,\"sha256\":\"a37fa8d6013a5be7b455a2dd1d94fb0c90f571c400c11cf05879f7d5c8a0012c\",\"git_blob\":\"8c15a41b862ec16d028b080f1e10e6584b672ee0\"},\"physical_commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"physical_path\":\"research/checkpoints/original196-stage33-compact-execution-object-once-zlib-transport01/object/90ec0a9ae824ac4625e510634f7fbc6b885a7342.olean.zlib\",\"root_decoder\":{\"bytes\":11141,\"sha256\":\"2e59684e1091604e8551d39ed78b3a113399231894330cd376fd43f775582343\",\"git_blob\":\"7862a806a61658516d8cde10d6ff8b21dd534922\"}},{\"role\":\"prefix\",\"mode\":\"RAW_GIT\",\"run\":\"53243373102\",\"job\":164883601695,\"head\":\"2f336b29f9baabcb4065feab71936e8226c5c87f\",\"controller\":{\"bytes\":18573,\"git_blob\":\"99a9a46f9bbba131c9c62e12f9aef73de0bdb3a5\",\"sha256\":\"43cf7935f7db2a742201bcfbdb9875446603e68315fdb676f22fe3d8b876d83f\"},\"manifest\":{\"bytes\":2945,\"git_blob\":\"0fd0859e74d859fcceab47dbbf39ba58dae3c37c\",\"sha256\":\"f6a2b1666402f44bf2435506423782658b7cc082fa41c4771b97010a8d6502fc\"},\"prefix\":\"research/checkpoints/original196-stage33-prefix-family-object-once-transport01\",\"workflow_path\":\".github/workflows/original196-stage33-prefix-family-object-once-transport01.yml\",\"limits\":{\"address_space_bytes\":536870912,\"chunk_bytes\":16384,\"cpu_seconds\":60,\"http_requests\":4,\"http_seconds\":20,\"maximum_chunks\":64,\"members\":16,\"metadata_bytes\":1048576,\"signed_redirects\":1,\"tar_bytes\":4194304,\"wall_seconds\":180},\"tar_members\":[{\"bytes\":9605,\"name\":\"source/P196/OriginalCountObserver/StageThirtyThreePrefixFamily.lean\"},{\"bytes\":88312,\"name\":\"compile_receipt.json\"},{\"bytes\":935,\"name\":\"compile.stdout.txt\"},{\"bytes\":0,\"name\":\"compile.stderr.txt\"},{\"bytes\":887168,\"name\":\"object/P196/OriginalCountObserver/StageThirtyThreePrefixFamily.olean\"}],\"chunk_count\":55,\"payload\":{\"bytes\":887168,\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\",\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\"},\"descriptor\":null,\"physical_commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"physical_path\":\"research/checkpoints/original196-stage33-prefix-family-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreePrefixFamily.olean\",\"root_decoder\":{\"bytes\":11141,\"sha256\":\"2e59684e1091604e8551d39ed78b3a113399231894330cd376fd43f775582343\",\"git_blob\":\"7862a806a61658516d8cde10d6ff8b21dd534922\"}}]")
STAGE33_THREE_RAW_ADMISSION_BYTES = None
CURRENT_PROVIDER_SPECS = PROVIDER_SPECS + [MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC]

def validate_accepted_generic_originals(original_catalog, available):
    if (not isinstance(available, set) or available
            or original_catalog["schema"] != "ORIGINAL196_GENERIC_FIBRE_TWO_ORIGINAL_PASS_COPY_CATALOG_V1"
            or original_catalog["status"] != "EXACT_TWO_ACCEPTED_COPIES_NO_LEGACY_SUBSTITUTION"
            or original_catalog["compiled_proof_providers"] != GENERIC_PROVIDER_SPECS
            or len(GENERIC_PROVIDER_SPECS) != 2
            or any(original_catalog[k] for k in
                   ("accepted_pairs", "native_inline_providers", "donors", "authorities"))
            or original_catalog["count"] != 2 or original_catalog["required_union"] != 2):
        raise RuntimeError("The generic checker requires exactly its two accepted copied providers")
    modules = [p["module"] for p in GENERIC_PROVIDER_SPECS]
    if (len(set(modules)) != 2 or original_catalog["topological_order"] != modules
            or original_catalog["project_edges"] != [{"module": modules[1], "dependency": modules[0]}]
            or original_catalog["standard_roots"] != ["Std"]
            or original_catalog["unused_providers"] != 0
            or original_catalog["runtime"] != COPY_RUNTIME
            or original_catalog["source_bytes"] != sum(p["source"]["bytes"] for p in GENERIC_PROVIDER_SPECS)
            or original_catalog["object_bytes"] != sum(p["object"]["bytes"] for p in GENERIC_PROVIDER_SPECS)
            or [p["imports"] for p in GENERIC_PROVIDER_SPECS] != [["Std"], [modules[0]]]
            or [len(p["ordered_audits"]) for p in GENERIC_PROVIDER_SPECS] != [5, 9]):
        raise RuntimeError("The exact generic two-provider graph differs")
    evidence = original_catalog["accepted_generic_evidence"]
    if set(evidence) != set(GENERIC_EVIDENCE_PINS):
        raise RuntimeError("The generic pair needs all seven exact evidence texts")
    decoded = {}
    for name, pin in GENERIC_EVIDENCE_PINS.items():
        entry = evidence[name]
        if set(entry) != {"identity", "full_text"} or entry["identity"] != pin:
            raise RuntimeError("A generic-pair evidence identity differs")
        raw = entry["full_text"].encode()
        checked(raw, pin, "Accepted generic pair " + name)
        decoded[name] = json.loads(raw)
    a = decoded["foundationAdoption"]
    if (a["schema"] != "P196_NATIVE_THREE_ROOT_ORIGINAL_RESULT_ADOPTION_V1"
            or a["status"] != "ALL_THREE_ORIGINAL_FULL_PASS_ADOPTED"
            or a["run_attempt"] != 1 or a["accepted_provider_rebuilds"] != 0
            or a["accepted_provider_replays"] != 0
            or a["original_log_endpoint_consumed"] is not True):
        raise RuntimeError("Root original generic-pair adoption differs")
    local_available = set(available)
    receipts = []
    roles = (("inverse", "inverseReceipt", "inverseTransport", "inversePhysical"),
             ("prefix", "prefixReceipt", "prefixTransport", "prefixPhysical"))
    for i, (role, receipt_name, transport_name, physical_name) in enumerate(roles):
        p = GENERIC_PROVIDER_SPECS[i]
        if (p["module"] in local_available
                or any(dep != "Std" and dep not in local_available for dep in p["imports"])
                or p["no_compile"] is not True or p["no_replay"] is not True
                or p["status"] != "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY"
                or p["qualified_receipt"] != GENERIC_EVIDENCE_PINS[receipt_name]
                or p["root_adoption"] != GENERIC_EVIDENCE_PINS["foundationAdoption"]):
            raise RuntimeError("The accepted generic dependency order differs")
        r = decoded[receipt_name]
        if (r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
                or r["module"] != p["module"] or r["source"] != p["source"]
                or r["source_after"] != p["source"] or r["object"] != p["object"]
                or r["imports"] != p["imports"] or r["invocations"] != 1
                or r["status"] != PASS or r["verification_status"] != PASS
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or r["source_commit"] != p["original_head"]
                or r["source_catalog_index"] != i + 1
                or r["source_entry_claim_created"] is not True
                or r["root_original_binding_exists"] is not True
                or r["root_original_binding_validated"] is not True
                or r["compile_preserved_before_checker"] is not True
                or r["provider_source_objects_unchanged"] is not True
                or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(p["ordered_audits"])
                or r["expected_imported_axiom_reports"] != len(p["ordered_audits"])
                or r["expected_existing_api_type_checks"] != []
                or r["imported_audit_source_utf8"] != p["imported_audit_source_utf8"]
                or r["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
                or r["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
                or not r["object_versions"]
                or any(v["identity"] != p["object"] for v in r["object_versions"])):
            raise RuntimeError("An original generic three-gate qualification differs")
        checked(r["exact_source_utf8"].encode(), p["source"], "Original generic full source")
        if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
            raise RuntimeError("Original generic verification stage set differs")
        for stage in r["stages"].values():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or stage["exit_code"] != 0 or stage["wall_timeout"]):
                raise RuntimeError("An original generic stage did not pass")
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"],
                        "Original generic " + stream)
        if "replaying " + p["module"] not in r["stages"]["official_checker"]["stdout"]:
            raise RuntimeError("Original generic checker did not report its exact module")
        for key, stage in (("inline_axiom_audit", "compile"),
                           ("imported_axiom_audit", "imported_axiom_audit")):
            audit = audit_output(r["stages"][stage], p["ordered_audits"])
            if not audit["passed"] or audit != r[key]:
                raise RuntimeError("Original generic exact ordered audits differ")
        runtime = r["runtime_integrity_before"]
        if (runtime != r["runtime_integrity_after"] or runtime["status"] != "EXACT"
                or runtime["standard_catalog"] != M["standard_object_catalog"]
                or runtime["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
                or runtime["standard_object_count"] != 1471
                or runtime["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or runtime["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
            raise RuntimeError("Original generic runtime compatibility differs")
        entry, binding = r["original_entry"], r["original_entry"]["binding"]
        if (entry["readback_complete"] is not True
                or entry["source_invocations"] != 0
                or entry["created_by_this_controller"] is not False
                or entry["repository_write_by_runner"] is not False
                or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                or binding["module"] != p["module"] or binding["source"] != p["source"]
                or binding["run_id"] != p["original_run"] or binding["run_attempt"] != 1
                or binding["head"] != p["original_head"]
                or binding["ordered_audits"] != p["ordered_audits"]
                or binding["max_original_compiler_entries"] != 1
                or binding["manifest"] != r["input_manifest"]
                or binding["source_catalog"] != r["source_catalog"]):
            raise RuntimeError("Original generic source-entry binding differs")
        expected_plan, expected_resolved = [], []
        if i == 1:
            parent, pr = GENERIC_PROVIDER_SPECS[0], receipts[0]
            plan = {"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
                    "source": parent["source"], "target_index": 2,
                    "ordered_audits": parent["ordered_audits"],
                    "verification_scope": "PUBLIC_THEOREM_AUDITS",
                    "required_status": "REQUIRE_FULL_PASS",
                    "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}
            resolved = dict(plan)
            resolved.update({"object": parent["object"],
                "resolution": "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                "original_binding_commit": pr["original_entry"]["commit"],
                "final_local_receipt": parent["qualified_receipt"],
                "compile_carrier": pr["compile_carrier"], "final_carrier": pr["final_carrier"]})
            expected_plan, expected_resolved = [plan], [resolved]
            if (p["original_run"] != parent["original_run"]
                    or p["original_head"] != parent["original_head"]):
                raise RuntimeError("The original generic selected-parent run differs")
        if (binding["direct_project_dependency_plan"] != expected_plan
                or entry["resolved_project_providers_before_entry"] != expected_resolved):
            raise RuntimeError("The original same-run generic parent edge differs")
        hits = [v for v in a["results"] if v["module"] == p["module"]]
        if (str(a["run_id"]) != p["original_run"] or a["head"] != p["original_head"]
                or len(hits) != 1 or hits[0]["source"] != p["source"]
                or hits[0]["object"] != p["object"] or hits[0]["imports"] != p["imports"]
                or hits[0]["receipt"] != p["qualified_receipt"] or hits[0]["status"] != PASS
                or hits[0]["ordered_audits"] != r["inline_axiom_audit"]["reports"]
                or hits[0]["original_entry_commit"] != entry["commit"]
                or hits[0]["original_entry_binding"] != entry["binding_identity"]
                or hits[0]["compile_carrier"] != r["compile_carrier"]
                or hits[0]["final_carrier"] != r["final_carrier"]
                or a["frozen_manifest"] != r["input_manifest"]
                or a["source_catalog"] != r["source_catalog"]):
            raise RuntimeError("Root generic original source/object adoption differs")
        tr, rb, carrier = decoded[transport_name], decoded[physical_name], r["compile_carrier"]
        tp = p["transport"]
        if (tp["kind"] != "RAW_GIT" or tp["payload"] != p["object"]
                or tp["raw_object"] != p["object"]
                or tp["original_receipt"] != p["qualified_receipt"]
                or tp["transport_receipt"] != GENERIC_EVIDENCE_PINS[transport_name]
                or tp["physical_readback"] != GENERIC_EVIDENCE_PINS[physical_name]):
            raise RuntimeError("The generic raw carrier specification differs")
        if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
                or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
                or tr["source"] != p["source"] or tr["object"] != p["object"]
                or tr["controller"] != GENERIC_TRANSPORT_CONTROLLERS[role]
                or tr["original_full_PASS_receipt"] != p["qualified_receipt"]
                or tr["Root_adoption"] != p["root_adoption"]
                or str(tr["original_run"]) != p["original_run"]
                or tr["original_head"] != p["original_head"]
                or tr["artifact_id"] != carrier["artifact_id"]
                or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != carrier["outer_archive"]
                or tr["package"] != carrier["package"]
                or tr["package_member"] != carrier["package_member"]
                or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
                or tr["current_attempt"] != 1 or tr["chunk_bytes"] != 16384
                or tr["chunk_count"] != (p["object"]["bytes"] + 16383) // 16384
                or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations",
                       "source_entries", "provider_rebuilds", "original_job_log_endpoint_reads",
                       "repository_mutations", "archive_extractions_to_filesystem",
                       "non_object_tar_file_contents_read", "request_retries"))
                or tr["signed_redirect_authorization_forwarded"] is not False):
            raise RuntimeError("Exact successful generic transport custody differs")
        if (not 3 <= len(tr["requests"]) <= 4
                or [x["label"] for x in tr["requests"][:3]] !=
                   ["activation_commit", "artifact_metadata", "artifact_zip"]
                or any(x["method"] != "GET" for x in tr["requests"])
                or tr["requests"][0]["status"] != 200 or tr["requests"][1]["status"] != 200
                or any(x["authorization_attached"] is not True for x in tr["requests"][:3])):
            raise RuntimeError("Generic transport request history differs")
        if len(tr["requests"]) == 4:
            final = tr["requests"][3]
            if (tr["requests"][2]["status"] not in (301, 302, 303, 307, 308)
                    or final["label"] != "signed_artifact_zip" or final["status"] != 200
                    or final["authorization_attached"] is not False):
                raise RuntimeError("Generic transport redirect custody differs")
        elif tr["requests"][2]["status"] != 200:
            raise RuntimeError("Generic transport direct download did not pass")
        if (rb["schema"] != "P196_EXACT_GIT_CARRIER_PHYSICAL_READBACK_V1"
                or rb["repository"] != "taco-jpg/p196-algorithm"
                or rb["encoding"] != "base64" or rb["all_bytes_exact"] is not True
                or rb["identity"] != p["object"] or rb["original_Pass_object"] != p["object"]
                or rb["transport_receipt"] != GENERIC_EVIDENCE_PINS[transport_name]
                or rb["accepted_original_receipt"] != p["qualified_receipt"]
                or rb["root_adoption"] != p["root_adoption"]
                or rb["ref"] != tp["publication_ref"] or rb["path"] != tp["repository_path"]
                or rb["original_native_log_endpoint_reads"] != 0
                or rb["compiler_invocations"] != 0 or rb["provider_rebuilds"] != 0):
            raise RuntimeError("Generic full binary readback qualification differs")
        receipts.append(r)
        local_available.add(p["module"])
    if available or local_available != set(modules):
        raise RuntimeError("Generic helper changed its input or omitted a provider")
    return decoded

def validate_stage33_words_original(available):
    """Copy the exact original accepted Words object after its measured physical transport."""
    global WORDS_COPY_VALIDATED
    WORDS_COPY_VALIDATED = False
    p = WORDS_PROVIDER_SPEC
    if (len(available) != 3 or p["module"] in available
            or any(i not in available for i in p["imports"])
            or p["source"]["git_blob"] != "544a3eaefcee1d7be43e7379253c783bea3f09a0"
            or p["object"]["git_blob"] != "2bd36eb37000ab5ab3bf263582991ca8514ea342"
            or p["status"] != PASS or p["physical_copy_available"] is not True
            or p["no_compile"] is not True or p["no_replay"] is not True
            or p["qualified_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or p["root_adoption"] != WORDS_EVIDENCE_PINS["root_adoption"]):
        raise RuntimeError("Stage33 requires the exact original accepted Words and its existing Defs parent")
    d = {}
    for name, pin in WORDS_EVIDENCE_PINS.items():
        d[name], _ = pinned_json(pin, "Exact original Words copy authority " + name)
    a, r = d["root_adoption"], d["receipt"]
    original, catalog, providers, summary = (d["original_manifest"], d["original_source_catalog"],
                                              d["original_provider_catalog"], d["original_summary"])
    if (a["schema"] != "ROOT_STAGE33_WORDS_NATIVE_ADOPTION_V1"
            or a["status"] != "ACCEPTED_ORIGINAL_COMPILE_KERNEL_IMPORTED_AXIOMS"
            or a["module"] != p["module"] or a["source"] != p["source"] or a["object"] != p["object"]
            or type(a["run_id"]) is not int or a["run_id"] != 53228515945
            or type(a["job_id"]) is not int or a["job_id"] != 164835776800
            or a["head"] != "8ce9698eedb8a38fe71c62635aa89ae305c6bd5f"
            or a["receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or a["summary"] != WORDS_EVIDENCE_PINS["original_summary"]
            or a["frozen_manifest"] != WORDS_EVIDENCE_PINS["original_manifest"]
            or a["source_retained"] is not True or a["accepted_proof_replay_required"] is not False):
        raise RuntimeError("Exact original Words adoption differs")
    if (type(p["original_run"]) is not int or p["original_run"] != a["run_id"]
            or p["original_job"] != a["job_id"] or p["original_head"] != a["head"]
            or p["original_attempt"] != 1 or p["original_invocations"] != 1
            or r["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            or r["module"] != p["module"] or r["source"] != p["source"] or r["source_after"] != p["source"]
            or r["object"] != p["object"] or r["imports"] != p["imports"]
            or r["source_commit"] != p["original_head"]
            or r["input_manifest"] != WORDS_EVIDENCE_PINS["original_manifest"]
            or r["source_catalog"] != WORDS_EVIDENCE_PINS["original_source_catalog"]
            or type(r["source_catalog_index"]) is not int or r["source_catalog_index"] != 2
            or type(r["invocations"]) is not int or r["invocations"] != 1
            or r["status"] != PASS or r["verification_status"] != PASS
            or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
            or any(r[k] is not True for k in ("source_entry_claim_created",
                   "root_original_binding_exists", "root_original_binding_validated",
                   "local_exclusive_intent_created", "compile_preserved_before_checker",
                   "provider_source_objects_unchanged"))
            or r["source_entry_claim_created_by_runner"] is not False
            or type(r["accepted_provider_compiles"]) is not int or r["accepted_provider_compiles"] != 0
            or type(r["accepted_provider_replays"]) is not int or r["accepted_provider_replays"] != 0
            or r["expected_public_theorem_audits"] != 2 or r["expected_imported_axiom_reports"] != 2
            or r["expected_existing_api_type_checks"] != []
            or len(r["object_versions"]) != 1 or r["object_versions"][0]["stage"] != "compile"
            or r["object_versions"][0]["identity"] != p["object"]):
        raise RuntimeError("Original Words source and unchanged emitted object qualification differs")
    checked(r["exact_source_utf8"].encode(), p["source"], "Exact original Words source")
    if re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) != p["imports"]:
        raise RuntimeError("Original Words literal imports differ")
    if len(catalog["sources"]) != 6 or len(summary["targets"]) != 6:
        raise RuntimeError("Original Words six-source container differs")
    target, row = catalog["sources"][2], summary["targets"][2]
    for key, wanted in (("module", p["module"]), ("source_identity", p["source"]),
                        ("imports", p["imports"]), ("full_source_utf8", r["exact_source_utf8"]),
                        ("exact_ordered_audit_names", p["ordered_audits"]),
                        ("proof_claim", r["proof_claim"]), ("verification_scope", r["verification_scope"])):
        if target[key] != wanted:
            raise RuntimeError("Original Words complete source-catalog binding differs")
    if (original["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original["provider_catalog"] != WORDS_EVIDENCE_PINS["original_provider_catalog"]
            or original["source_catalog"] != r["source_catalog"]
            or original["controller_identity"] != r["original_entry"]["binding"]["controller"]
            or original["limits"] != PINNED_LIMITS
            or original["runtime"] != PINNED_RUNTIME or original["checker"] != PINNED_CHECKER
            or row["source"] != p["source"] or row["module"] != p["module"]
            or row["status"] != PASS or row["verification_status"] != PASS
            or type(row["invocations"]) is not int or row["invocations"] != 1
            or row["original_entry"] != r["original_entry"]
            or summary["run_id"] != str(p["original_run"]) or summary["head"] != p["original_head"]):
        raise RuntimeError("Original Words frozen selection or actual terminal row differs")
    audit_src = "import " + p["module"] + "\n\n" + "\n\n".join(
        "#print axioms " + name for name in p["ordered_audits"]) + "\n"
    types = r["imported_api_type_checks"]
    if (len(p["ordered_audits"]) != 2 or r["imported_audit_source_utf8"] != audit_src
            or p["imported_audit_source_utf8"] != audit_src
            or types["names"] != [] or types["passed"] is not True
            or types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"):
        raise RuntimeError("Original Words exact imported audit source differs")
    checked(audit_src.encode(), types["source"], "Original Words imported audit identity")
    if set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}:
        raise RuntimeError("Original Words exact three native stages differ")
    for name, stage in r["stages"].items():
        if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                or stage["wall_timeout"] is not False
                or a["stages"][name] != {k: stage[k] for k in ("exit_code", "wall_timeout", "elapsed_seconds")}):
            raise RuntimeError("Original Words compile/checker/import process did not pass")
        for stream in ("stdout", "stderr"):
            checked(stage[stream].encode(), stage[stream + "_identity"], "Original Words " + stream)
    if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
        raise RuntimeError("Original Words exact official module replay differs")
    for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
        got = audit_output(r["stages"][stage], p["ordered_audits"])
        if not got["passed"] or got != r[key] or got["reports"] != a["ordered_audits"]:
            raise RuntimeError("Original Words exact two public axiom reports differ")
    rt = r["runtime_integrity_before"]
    if (rt != r["runtime_integrity_after"] or rt["status"] != "EXACT"
            or rt["standard_catalog"] != M["standard_object_catalog"]
            or rt["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
            or rt["standard_object_count"] != 1471
            or rt["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
            or rt["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
        raise RuntimeError("Original Words copied-object runtime differs")
    entry, b = r["original_entry"], r["original_entry"]["binding"]
    if (len(b) != 31 or entry["binding_identity"] != p["original_binding_identity"]
            or entry["binding_path"] != p["original_binding_path"] or entry["commit"] != p["original_binding_commit"]
            or entry["created_by_this_controller"] is not False or entry["repository_write_by_runner"] is not False
            or entry["readback_complete"] is not True or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
            or b["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            or b["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or b["repository"] != REPO or b["branch"] != "main"
            or type(b["run_id"]) is not str or b["run_id"] != str(p["original_run"])
            or type(b["job_id"]) is not int or b["job_id"] != p["original_job"]
            or type(b["run_attempt"]) is not int or b["run_attempt"] != 1
            or b["head"] != p["original_head"] or b["module"] != p["module"] or b["source"] != p["source"]
            or b["ordered_audits"] != p["ordered_audits"] or b["manifest"] != r["input_manifest"]
            or b["source_catalog"] != r["source_catalog"]
            or b["provider_catalog"] != WORDS_EVIDENCE_PINS["original_provider_catalog"]
            or b["max_original_compiler_entries"] != 1 or b["owner_anchor"] != 8211901373
            or b["root_create_only_file_required"] is not True
            or b["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"
            or summary["root_bindings"][p["source"]["git_blob"]] != entry["commit"]):
        raise RuntimeError("Original Words complete first-entry binding differs")
    imports = [v for v in providers["accepted_pairs"] + providers["compiled_proof_providers"] if v["module"] in p["imports"]]
    plans = [{"kind": "COPIED_EXACT_PROVIDER", "module": q["module"],
              "source": q["source"], "object": q["object"]} for q in imports]
    resolved = [dict(plan, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for plan in plans]
    if ([q["module"] for q in imports] != p["imports"] or b["direct_project_dependency_plan"] != plans
            or entry["resolved_project_providers_before_entry"] != resolved
            or r["compile_carrier"] != a["object_carrier"]):
        raise RuntimeError("Original Words exact accepted Defs parent or compile carrier differs")

    tr, ph, mat = d["transport"], d["physical"], d["materialization"]
    carrier = r["compile_carrier"]
    if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            or tr["repository"] != REPO or tr["source"] != p["source"] or tr["object"] != p["object"]
            or tr["original_full_PASS_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or tr["Root_adoption"] != WORDS_EVIDENCE_PINS["root_adoption"]
            or type(tr["original_run"]) is not int or tr["original_run"] != p["original_run"]
            or tr["original_head"] != p["original_head"]
            or tr["current_run"] != "53231768162" or type(tr["current_attempt"]) is not int or tr["current_attempt"] != 1
            or tr["current_head"] != "2a8c6009f31cc2c1367f454710cfc9f10eb6d5fe"
            or tr["controller"]["git_blob"] != "fe01ca20eca5e9dadddba8019f9ec80423de5e31"
            or tr["manifest"]["git_blob"] != "293dbf8a5b83764e3a0b99e234772afc061ccd32"
            or tr["artifact_id"] != carrier["artifact_id"] or tr["artifact_name"] != carrier["artifact_name"]
            or tr["outer_archive"] != carrier["outer_archive"] or tr["package"] != carrier["package"]
            or tr["package_member"] != carrier["package_member"]
            or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
            or tr["chunk_bytes"] != 16384 or tr["chunk_count"] != 99
            or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds",
                   "source_entries", "repository_mutations", "request_retries", "original_job_log_endpoint_reads",
                   "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            or tr["signed_redirect_authorization_forwarded"] is not False):
        raise RuntimeError("Words exact original object transport differs")
    requests = tr["requests"]
    if (len(requests) != 4 or [q["method"] for q in requests] != ["GET"] * 4
            or [q["status"] for q in requests] != [200, 200, 302, 200]
            or [q["label"] for q in requests] != [
                "activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
            or [q["authorization_attached"] for q in requests] != [True, True, True, False]
            or requests[-1]["bytes"] != carrier["outer_archive"]["bytes"]
            or tr["limits"] != {"address_space_bytes": 536870912, "chunk_bytes": 16384, "cpu_seconds": 60,
                "http_requests": 4, "http_seconds": 20, "maximum_chunks": 99, "members": 16,
                "metadata_bytes": 1048576, "signed_redirects": 1, "tar_bytes": 4194304, "wall_seconds": 180}):
        raise RuntimeError("Words one-download transport limits or request trace differs")
    metadata = tr["artifact_metadata"]
    if (metadata["id"] != carrier["artifact_id"] or metadata["name"] != carrier["artifact_name"]
            or metadata["size_in_bytes"] != carrier["outer_archive"]["bytes"]
            or metadata["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
            or metadata["workflow_run"]["id"] != p["original_run"]
            or metadata["workflow_run"]["head_sha"] != p["original_head"]
            or metadata["expired"] is not False
            or tr["tar_members"] != [
                {"bytes": 15286, "name": "source/P196/OriginalCountObserver/StageThirtyThreeWords.lean"},
                {"bytes": 35050, "name": "compile_receipt.json"},
                {"bytes": 192, "name": "compile.stdout.txt"},
                {"bytes": 0, "name": "compile.stderr.txt"},
                {"bytes": 1621440, "name": "object/P196/OriginalCountObserver/StageThirtyThreeWords.olean"}]):
        raise RuntimeError("Words original artifact metadata or exact member allowlist differs")
    if (ph["schema"] != "P196_EXACT_ACCEPTED_OBJECT_PHYSICAL_READBACK_V1"
            or ph["status"] != "EXACT_FULL_BYTES_PASS" or ph["repository"] != REPO or ph["module"] != p["module"]
            or ph["source"] != p["source"] or ph["accepted_object"] != p["object"] or ph["payload"] != p["object"]
            or ph["carrier_kind"] != "RAW_GIT" or ph["encoding"] != "base64"
            or ph["full_base64_equal"] is not True or ph["full_decoded_payload_identity_checked"] is not True
            or ph["original_acceptance"] != WORDS_EVIDENCE_PINS["root_adoption"]
            or ph["original_compile_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or ph["transport_receipt"] != WORDS_EVIDENCE_PINS["transport"] or ph["descriptor"] is not None
            or ph["proof_replays"] != 0 or p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}
            or p["exact_transport_receipt"] != WORDS_EVIDENCE_PINS["transport"]
            or p["full_binary_readback"] != WORDS_EVIDENCE_PINS["physical"]
            or p["raw_object_publication"] != {"commit": ph["commit"], "path": ph["path"]}
            or ph["commit"] != "7934083926efbd610c3e497ccb89d9640ef342a2"
            or ph["path"] != "research/checkpoints/original196-stage33-words544a-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreeWords.olean"):
        raise RuntimeError("Words full physical object readback differs")
    if (mat["schema"] != "P196_ROOT361_WORDS544A_ACCEPTED_OBJECT_MATERIALIZATION_V1"
            or mat["status"] != "PHYSICAL_ORIGINAL_OBJECT_AVAILABLE" or mat["module"] != p["module"]
            or mat["source"] != p["source"] or mat["object"] != p["object"]
            or mat["original_adoption"] != WORDS_EVIDENCE_PINS["root_adoption"]
            or mat["original_receipt"] != WORDS_EVIDENCE_PINS["receipt"]
            or mat["transport_receipt"] != WORDS_EVIDENCE_PINS["transport"]
            or mat["physical_receipt"] != WORDS_EVIDENCE_PINS["physical"]
            or mat["payload_commit"] != ph["commit"] or mat["payload_path"] != ph["path"]
            or mat["transport_run"] != 53231768162 or mat["transport_job"] != 164846273570
            or mat["transport_head"] != tr["current_head"] or p["materialization"] != WORDS_EVIDENCE_PINS["materialization"]
            or any(mat[k] != 0 for k in ("original_proof_replays", "new_theorems", "source_entries",
                                        "original_proof_log_endpoint_recalls"))
            or mat["transport_log_recovery"]["response_lost"] is not True
            or mat["transport_log_recovery"]["recovery_reads"] != 1
            or mat["transport_log_recovery"]["raw_log_route"]["git_blob"] != "68dd2d93b0de27822a47e4baabc9339f54eff1ee"):
        raise RuntimeError("Words actual materialization or preserved one-response-loss recovery differs")
    WORDS_COPY_VALIDATED = True
    return d


def validate_stage33_qualified_three_originals(available):
    """Validate the three original PASS objects; transport adds no proof credit."""
    global STAGE33_THREE_RAW_ADMISSION_BYTES
    if len(available) != 23 or len(STAGE33_THREE_PROVIDER_SPECS) != 3:
        raise RuntimeError("Support26 original copy frontier differs")
    d = {}
    for name, pin in STAGE33_THREE_ORIGINAL_PINS.items():
        d[name], _ = pinned_json(pin, "Support26 complete original authority " + name)
    original, catalog, prior = (d["original_manifest"], d["original_source_catalog"],
                                d["original_provider_catalog"])
    summary, adoption = d["original_summary"], d["root_adoption"]
    if (STAGE33_PRIOR23_CATALOG_PIN != STAGE33_THREE_ORIGINAL_PINS["original_provider_catalog"]
            or prior["accepted_pairs"] + prior["compiled_proof_providers"] != CURRENT_PROVIDER_SPECS[:23]
            or prior["count"] != 23 or prior["native_inline_providers"] != [] or prior["donors"] != []
            or available != {p["module"] for p in CURRENT_PROVIDER_SPECS[:23]}
            or original["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original["provider_catalog"] != STAGE33_PRIOR23_CATALOG_PIN
            or original["source_catalog"] != STAGE33_THREE_ORIGINAL_PINS["original_source_catalog"]
            or original["controller_identity"] != STAGE33_PRIOR_CONTROLLER_PIN
            or original["runtime"] != PINNED_RUNTIME or original["checker"] != PINNED_CHECKER
            or original["limits"] != PINNED_LIMITS
            or original["standard_object_catalog"] != COPY_RUNTIME["standard_object_catalog"]
            or len(catalog["sources"]) != 5 or len(summary["targets"]) != 5
            or summary["run_id"] != "53239932694"
            or summary["head"] != "37a1ec4ff444c08d17ef7d57bc133cc1adae4824"
            or [row["status"] for row in summary["targets"]] !=
               [PASS, PASS, PASS, "COMPILE_OR_INLINE_AUDIT_REJECTED", "UNENTERED_BLOCKED"]
            or [row["invocations"] for row in summary["targets"]] != [1, 1, 1, 1, 0]
            or adoption["schema"] != "ROOT361_ORIGINAL_NATIVE_TERMINAL_DISPOSITION_V1"
            or adoption["status"] != "THREE_QUALIFIED_ONE_REJECTED_ONE_BLOCKED"
            or type(adoption["run_id"]) is not str or adoption["run_id"] != summary["run_id"]
            or type(adoption["job_id"]) is not int or adoption["job_id"] != 164872573057
            or adoption["head"] != summary["head"]
            or adoption["manifest"] != STAGE33_THREE_ORIGINAL_PINS["original_manifest"]
            or adoption["summary"] != STAGE33_THREE_ORIGINAL_PINS["original_summary"]
            or len(adoption["source_results"]) != 4 or len(adoption["blocked_targets"]) != 1
            or any(x[k] != 0 for x in (summary, adoption)
                   for k in ("accepted_provider_compiles", "accepted_provider_replays"))):
        raise RuntimeError("Support26 original selection or terminal qualification differs")
    if STAGE33_THREE_RAW_ADMISSION_BYTES is None:
        STAGE33_THREE_RAW_ADMISSION_BYTES = blob(STAGE33_THREE_RAW_ADMISSION_PIN["git_blob"])
    raw = STAGE33_THREE_RAW_ADMISSION_BYTES
    checked(raw, STAGE33_THREE_RAW_ADMISSION_PIN, "Complete original marker-wrapped admission")
    blocks = re.findall(
        r"<!-- FFBA_ROOT_STAGE33_MIXED23_FIRST_ENTRY_ADMISSIONS_V1 -->\s*(\{.*?\})\s*"
        r"<!-- /FFBA_ROOT_STAGE33_MIXED23_FIRST_ENTRY_ADMISSIONS_V1 -->",
        raw.decode("utf-8"), re.S)
    if len(blocks) != 1:
        raise RuntimeError("Original mixed23 admission delimiters differ")
    owner = json.loads(blocks[0])
    if (set(owner) != {"schema", "repository", "run_id", "run_attempt", "head", "manifest",
                       "zero_entry_adoption", "entries"}
            or owner["schema"] != "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            or owner["repository"] != REPO or type(owner["run_id"]) is not str
            or owner["run_id"] != summary["run_id"] or type(owner["run_attempt"]) is not int
            or owner["run_attempt"] != 1 or owner["head"] != summary["head"]
            or owner["manifest"] != STAGE33_THREE_ORIGINAL_PINS["original_manifest"]
            or owner["zero_entry_adoption"] != original["zero_entry_continuation_policy"]["pins"]["adoption"]
            or len(owner["entries"]) != 5
            or [x["source_git_blob"] for x in owner["entries"]] !=
               [x["source_identity"]["git_blob"] for x in catalog["sources"]]):
        raise RuntimeError("Complete original eight-field admission differs")
    old_by_module = {p["module"]: p for p in CURRENT_PROVIDER_SPECS[:23]}
    actual = {}
    for i, role in enumerate(("machine", "execution", "prefix")):
        p, fixed = STAGE33_THREE_PROVIDER_SPECS[i], STAGE33_THREE_ORIGIN_SPECS[i]
        if ({k: p[k] for k in fixed} != fixed or p["module"] in available
                or any(x not in available for x in p["imports"])):
            raise RuntimeError("Exact accepted copied source/object frontier differs")
        r, custody = d[role + "_receipt"], d[role + "_creation"]
        target, row, adopted = catalog["sources"][i], summary["targets"][i], adoption["source_results"][i]
        entry, binding = r["original_entry"], r["original_entry"]["binding"]
        if (r["schema"] != p["original_receipt_schema"] or r["module"] != p["module"]
                or r["source"] != p["source"] or r["source_after"] != p["source"]
                or r["object"] != p["object"] or r["imports"] != p["imports"]
                or r["source_commit"] != p["original_head"]
                or r["input_manifest"] != STAGE33_THREE_ORIGINAL_PINS["original_manifest"]
                or r["source_catalog"] != STAGE33_THREE_ORIGINAL_PINS["original_source_catalog"]
                or type(r["source_catalog_index"]) is not int or r["source_catalog_index"] != i
                or type(r["invocations"]) is not int or r["invocations"] != 1
                or r["status"] != PASS or r["verification_status"] != PASS
                or r["entry_kind"] != p["original_entry_kind"]
                or r["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"
                or any(r[k] is not True for k in ("source_entry_claim_created", "root_original_binding_exists",
                    "root_current_binding_exists", "root_original_binding_validated", "local_exclusive_intent_created",
                    "compile_preserved_before_checker", "provider_source_objects_unchanged"))
                or r["source_entry_claim_created_by_runner"] is not False
                or r["accepted_provider_compiles"] != 0 or r["accepted_provider_replays"] != 0
                or r["expected_public_theorem_audits"] != len(p["ordered_audits"])
                or r["expected_imported_axiom_reports"] != len(p["ordered_audits"])
                or r["expected_existing_api_type_checks"] != []
                or len(r["object_versions"]) != 1 or r["object_versions"][0]["stage"] != "compile"
                or r["object_versions"][0]["identity"] != p["object"]):
            raise RuntimeError("Support26 original native source/object receipt differs")
        checked(r["exact_source_utf8"].encode(), p["source"], "Complete original accepted source")
        if re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) != p["imports"]:
            raise RuntimeError("Original accepted source imports differ")
        for key, value in (("module", p["module"]), ("source_identity", p["source"]),
                           ("full_source_utf8", r["exact_source_utf8"]), ("imports", p["imports"]),
                           ("exact_ordered_audit_names", p["ordered_audits"]),
                           ("proof_claim", r["proof_claim"]), ("verification_scope", r["verification_scope"])):
            if target[key] != value:
                raise RuntimeError("Original source-catalog full record differs")
        if (row["module"] != p["module"] or row["source"] != p["source"]
                or row["status"] != PASS or row["verification_status"] != PASS
                or row["invocations"] != 1 or row["original_entry"] != entry
                or adopted["module"] != p["module"] or adopted["source"] != p["source"]
                or adopted["object"] != p["object"] or adopted["status"] != PASS
                or adopted["receipt"] != p["qualified_receipt"] or adopted["invocations"] != 1
                or adopted["mathematical_acceptance"] is not True
                or adopted["proof_claim"] != r["proof_claim"]):
            raise RuntimeError("Original summary and differently shaped adoption row do not join")
        audit_source = "import " + p["module"] + "\n\n" + "\n\n".join(
            "#print axioms " + name for name in p["ordered_audits"]) + "\n"
        audit_types = r["imported_api_type_checks"]
        if (r["imported_audit_source_utf8"] != audit_source or p["imported_audit_source_utf8"] != audit_source
                or audit_types["names"] != [] or audit_types["passed"] is not True
                or audit_types["command_template"] != "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"
                or set(r["stages"]) != {"compile", "official_checker", "imported_axiom_audit"}):
            raise RuntimeError("Exact ordered original imported audit contract differs")
        checked(audit_source.encode(), audit_types["source"], "Original imported audit full source")
        for name, stage in r["stages"].items():
            if (stage["status"] != "COLLECTED" or stage["process_created"] is not True
                    or type(stage["exit_code"]) is not int or stage["exit_code"] != 0
                    or stage["wall_timeout"] is not False
                    or adopted["stages"][name] !=
                       {k: stage[k] for k in ("exit_code", "wall_timeout", "elapsed_seconds")}):
                raise RuntimeError("Original compile, same-object checker or imported audit failed")
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"], "Original stage " + stream)
        if r["stages"]["official_checker"]["stdout"] != "replaying " + p["module"] + "\n":
            raise RuntimeError("Original official checker replayed a different module")
        for key, stage in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
            got = audit_output(r["stages"][stage], p["ordered_audits"])
            if not got["passed"] or got != r[key] or got["reports"] != adopted["ordered_public_audits"]:
                raise RuntimeError("Original exact ordered axiom audit differs")
        rt = r["runtime_integrity_before"]
        if (rt != r["runtime_integrity_after"] or rt["status"] != "EXACT"
                or rt["standard_catalog"] != COPY_RUNTIME["standard_object_catalog"]
                or rt["standard_catalog"] != M["standard_object_catalog"] or rt["standard_object_count"] != 1471
                or rt["lean_sha256"] != PINNED_RUNTIME["lean_binary_sha256"]
                or rt["checker_identity"]["sha256"] != COPY_RUNTIME["checker_sha256"]):
            raise RuntimeError("Original compiler/checker/standard runtime identity differs")
        if (entry["binding_identity"] != p["original_binding_identity"]
                or entry["binding_path"] != p["original_binding_path"]
                or entry["commit"] != p["original_binding_commit"]
                or entry["created_by_this_controller"] is not False or entry["repository_write_by_runner"] is not False
                or entry["readback_complete"] is not True or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                or type(entry["source_invocations"]) is not int or entry["source_invocations"] != 0
                or entry["once_only_claim_remains_held_on_any_failure"] is not True
                or binding["repository"] != REPO or binding["branch"] != "main"
                or type(binding["run_id"]) is not str or binding["run_id"] != str(p["original_run"])
                or type(binding["job_id"]) is not int or binding["job_id"] != p["original_job"]
                or type(binding["run_attempt"]) is not int or binding["run_attempt"] != 1
                or binding["head"] != p["original_head"] or binding["module"] != p["module"]
                or binding["source"] != p["source"] or binding["ordered_audits"] != p["ordered_audits"]
                or binding["manifest"] != r["input_manifest"] or binding["source_catalog"] != r["source_catalog"]
                or binding["provider_catalog"] != STAGE33_PRIOR23_CATALOG_PIN
                or binding["controller"] != STAGE33_PRIOR_CONTROLLER_PIN
                or binding["owner_anchor"] != 8211901373 or binding["max_original_compiler_entries"] != 1
                or binding["root_create_only_file_required"] is not True
                or binding["global_entry_path"] != entry["binding_path"]
                or binding["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"
                or summary["root_bindings"][p["source"]["git_blob"]] != entry["commit"]):
            raise RuntimeError("Original source-entry binding does not join the actual receipt")
        if i == 0:
            if (len(binding) != 31 or binding["schema"] != "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
                    or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"):
                raise RuntimeError("Original Machine fresh entry changed")
        elif (len(binding) != 36 or binding["schema"] != "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"
                or binding["status"] != "ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT"
                or binding["maximum_total_selected_source_native_entries"] != 1
                or binding["recursive_continuation"] is not False
                or entry["maximum_total_selected_source_native_entries"] != 1
                or entry["recursive_continuation"] is not False
                or entry["original_run_source_invocations"] != 0):
            raise RuntimeError("Original accepted continuation authority changed")
        if i > 0:
            old = entry["original_run_authority"]
            expected_old = {
                "run_id": old["original_run_id"], "run_attempt": old["original_binding"]["run_attempt"],
                "head": old["original_head"], "job_id": old["original_job_id"],
                "binding_path": old["original_binding_path"], "binding_identity": old["original_binding_identity"],
                "binding_commit": old["original_binding_commit"], "binding_schema": old["original_binding"]["schema"],
                "summary_record": old["original_summary_record"], "evidence": old["zero_entry_evidence"],
                "original_native_entries": old["original_native_entries"], "status": old["original_summary_row"]["status"]}
            if (len(old) != 25 or binding["original_run_authority"] != expected_old
                    or old["source"] != p["source"] or old["module"] != p["module"]
                    or old["ordered_audits"] != p["ordered_audits"] or old["original_native_entries"] != 0
                    or old["current_dependency_plan"] != binding["direct_project_dependency_plan"]
                    or old["recursive_continuation"] is not False
                    or old["original_binding_run_id_preserved_as_string"] is not True
                    or old["original_failure_status_preserved"] is not True
                    or old["zero_entry_evidence"] != original["zero_entry_continuation_policy"]["pins"]):
                raise RuntimeError("Original expanded authority and its typed binding projection differ")
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        readback = custody["full_file_readback"]["structuredContent"]
        if (custody["tool"] != "mcp__codex_apps__github_create_file"
                or custody["source_git_blob"] != p["source"]["git_blob"]
                or args["repository_full_name"] != REPO or args["branch"] != "main"
                or args["path"] != entry["binding_path"] or "sha" in args
                or response["isError"] is not False or response["structuredContent"] != {"commit_sha": entry["commit"]}
                or readback["encoding"] != "utf-8" or readback["sha"] != entry["binding_identity"]["git_blob"]
                or args["content"] != readback["content"] or json.loads(args["content"]) != binding
                or custody["binding"] != binding or custody["binding_identity"] != entry["binding_identity"]
                or json.loads(custody["full_commit_response"]["structuredContent"]["content"]) != commit
                or commit["sha"] != entry["commit"] or len(commit["parents"]) != 1 or len(commit["files"]) != 1
                or commit["files"][0]["status"] != "added" or commit["files"][0]["filename"] != entry["binding_path"]
                or commit["files"][0]["sha"] != entry["binding_identity"]["git_blob"]
                or commit["files"][0]["deletions"] != 0):
            raise RuntimeError("Original supported create response, sole added commit or full readback differs")
        checked(args["content"].encode(), entry["binding_identity"], "Original complete binding UTF8")
        authority = entry["creation_authority"]
        expected_owner_entry = {"source_git_blob": p["source"]["git_blob"],
            "tool": "mcp__codex_apps__github_create_file",
            "request": {"repository_full_name": REPO, "branch": "main", "path": entry["binding_path"],
                        "content_identity": entry["binding_identity"], "sha_argument_supplied": False},
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": {"commit_sha": entry["commit"]}}
        if (owner["entries"][i] != expected_owner_entry
                or authority["original_connector_record"] != expected_owner_entry
                or authority["commit"] != entry["commit"] or authority["single_added_file_commit_verified"] is not True
                or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"):
            raise RuntimeError("Full original owner admission differs from supported creation custody")
        plans, resolved = binding["direct_project_dependency_plan"], entry["resolved_project_providers_before_entry"]
        if [q["module"] for q in plans] != p["imports"] or len(plans) != len(resolved):
            raise RuntimeError("Original direct imports lost their same-run ordering")
        for plan, resolved_parent in zip(plans, resolved):
            q = old_by_module[plan["module"]]
            if (plan["source"] != q["source"] or resolved_parent["module"] != q["module"]
                    or resolved_parent["source"] != q["source"] or resolved_parent["object"] != q["object"]
                    or any(resolved_parent[k] != v for k, v in plan.items())):
                raise RuntimeError("Original exact imported source/object resolution differs")
            if plan["kind"] == "COPIED_EXACT_PROVIDER":
                if (plan["object"] != q["object"]
                        or resolved_parent["resolution"] != "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED"):
                    raise RuntimeError("Original copied parent resolution differs")
            else:
                parent = actual[q["module"]]
                if (plan["kind"] != "PLANNED_EARLIER_FRESH_TARGET"
                        or plan["target_index"] != q["source_catalog_index"] + 1
                        or plan["required_status"] != "REQUIRE_FULL_PASS"
                        or resolved_parent["resolution"] != "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"
                        or resolved_parent["original_binding_commit"] != parent["original_entry"]["commit"]
                        or resolved_parent["compile_carrier"] != parent["compile_carrier"]
                        or resolved_parent["final_carrier"] != parent["final_carrier"]):
                    raise RuntimeError("Original selected parent was not the same-run accepted object")
        available.add(p["module"])
        old_by_module[p["module"]] = p
        actual[p["module"]] = r
    return d

def validate_stage33_qualified_three_transports(originals):
    """Bind actual artifact transport and full supported physical readback, without proof replay."""
    d = {}
    for name, pin in STAGE33_THREE_TRANSPORT_PINS.items():
        d[name], _ = pinned_json(pin, "Support26 complete physical carrier authority " + name)
    for i, role in enumerate(("machine", "execution", "prefix")):
        p, expected = STAGE33_THREE_PROVIDER_SPECS[i], STAGE33_THREE_TRANSPORT_EXPECTATIONS[i]
        tr, ph, rec, manifest = (d[role + "_transport"], d[role + "_physical"],
                                 d[role + "_reconstruction"], d[role + "_transport_manifest"])
        native = originals[role + "_receipt"]
        carrier = native["compile_carrier"]
        compressed = expected["mode"] == "BOUNDED_ZLIB_GIT"
        if (expected["role"] != role or p["physical_copy_available"] is not True
                or p["transport"]["kind"] != expected["mode"]
                or p["transport"]["payload"] != expected["payload"]
                or p["exact_transport_receipt"] != STAGE33_THREE_TRANSPORT_PINS[role + "_transport"]
                or p["full_binary_readback"] != STAGE33_THREE_TRANSPORT_PINS[role + "_physical"]
                or p["root_reconstruction"] != STAGE33_THREE_TRANSPORT_PINS[role + "_reconstruction"]
                or p["payload_publication"] != {"commit": expected["physical_commit"], "path": expected["physical_path"]}
                or tr["repository"] != REPO or tr["source"] != p["source"] or tr["object"] != p["object"]
                or tr["original_full_PASS_receipt"] != p["qualified_receipt"] or tr["Root_adoption"] != p["root_adoption"]
                or type(tr["original_run"]) is not int or tr["original_run"] != p["original_run"]
                or tr["original_head"] != p["original_head"]
                or type(tr["current_run"]) is not str or tr["current_run"] != expected["run"]
                or type(tr["current_attempt"]) is not int or tr["current_attempt"] != 1
                or tr["current_head"] != expected["head"] or tr["controller"] != expected["controller"]
                or tr["manifest"] != expected["manifest"]
                or tr["manifest"] != STAGE33_THREE_TRANSPORT_PINS[role + "_transport_manifest"]
                or tr["artifact_id"] != carrier["artifact_id"] or tr["artifact_name"] != carrier["artifact_name"]
                or tr["outer_archive"] != carrier["outer_archive"] or tr["package"] != carrier["package"]
                or tr["package_member"] != carrier["package_member"]
                or tr["extracted_member"] != "object/" + p["module"].replace(".", "/") + ".olean"
                or tr["chunk_bytes"] != 16384 or tr["chunk_count"] != expected["chunk_count"]
                or tr["limits"] != expected["limits"] or tr["tar_members"] != expected["tar_members"]
                or tr["signed_redirect_authorization_forwarded"] is not False
                or any(tr[k] != 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds",
                    "source_entries", "repository_mutations", "request_retries", "original_job_log_endpoint_reads",
                    "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))):
            raise RuntimeError("Support26 original proof carrier and separate transport do not join")
        if (manifest["status"] != "ROOT_FROZEN_FOR_ONE_TRANSPORT" or manifest["repository"] != REPO
                or manifest["prefix"] != expected["prefix"] or manifest["workflow_path"] != expected["workflow_path"]
                or manifest["controller"] != tr["controller"] or manifest["source"] != p["source"]
                or manifest["object"] != p["object"] or manifest["original_receipt"] != p["qualified_receipt"]
                or manifest["root_adoption"] != p["root_adoption"] or manifest["original_run"] != p["original_run"]
                or manifest["original_head"] != p["original_head"] or manifest["artifact_id"] != tr["artifact_id"]
                or manifest["artifact_name"] != tr["artifact_name"] or manifest["outer_archive"] != tr["outer_archive"]
                or manifest["package"] != tr["package"] or manifest["package_member"] != tr["package_member"]
                or manifest["object_member"] != tr["extracted_member"] or manifest["limits"] != tr["limits"]
                or sorted(x["name"] for x in tr["tar_members"]) != manifest["allowed_members"]
                or manifest["distinct_root_review"]["git_blob"] != "8b4219cdc445970397f24a5b7bdd77e16a403a75"
                or manifest["no_proof_execution"] is not True):
            raise RuntimeError("The exact frozen object-only transport differs")
        requests, meta = tr["requests"], tr["artifact_metadata"]
        if (len(requests) != 4 or [x["method"] for x in requests] != ["GET"] * 4
                or [x["status"] for x in requests] != [200, 200, 302, 200]
                or [x["label"] for x in requests] != ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"]
                or [x["authorization_attached"] for x in requests] != [True, True, True, False]
                or requests[-1]["bytes"] != carrier["outer_archive"]["bytes"]
                or meta["id"] != carrier["artifact_id"] or meta["name"] != carrier["artifact_name"]
                or meta["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or meta["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]
                or meta["workflow_run"]["id"] != p["original_run"]
                or meta["workflow_run"]["head_sha"] != p["original_head"] or meta["expired"] is not False):
            raise RuntimeError("Original object-only transport request or artifact metadata differs")
        if (rec["mode"] != expected["mode"] or type(rec["run"]) is not int or str(rec["run"]) != tr["current_run"]
                or type(rec["job"]) is not int or rec["job"] != expected["job"] or rec["head"] != tr["current_head"]
                or rec["object"] != p["object"] or rec["receipt"] != p["exact_transport_receipt"]
                or rec["manifest"] != tr["manifest"] or rec["original_receipt"] != p["qualified_receipt"]
                or rec["root_adoption"] != p["root_adoption"] or rec["no_new_mathematical_credit"] is not True
                or rec["physical_readback_pending"] is not True
                or len(rec["chunks"]) != tr["chunk_count"]
                or [x["index"] for x in rec["chunks"]] != list(range(1, tr["chunk_count"] + 1))
                or [x["offset"] for x in rec["chunks"]] != [16384 * j for j in range(tr["chunk_count"])]
                or sum(x["bytes"] for x in rec["chunks"]) != expected["payload"]["bytes"]):
            raise RuntimeError("The original reconstruction or its pre-physical historical status differs")
        if (ph["schema"] != "P196_EXACT_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1" or ph["repository"] != REPO
                or ph["commit"] != expected["physical_commit"] or ph["path"] != expected["physical_path"]
                or ph["mode"] != expected["mode"] or ph["object"] != p["object"]
                or ph["physical_payload"] != expected["payload"] or ph["descriptor"] != expected["descriptor"]
                or ph["transport_receipt"] != p["exact_transport_receipt"] or ph["root_reconstruction"] != p["root_reconstruction"]
                or ph["root_decoder"] != expected["root_decoder"] or ph["original_PASS_receipt"] != p["qualified_receipt"]
                or ph["Root_adoption"] != p["root_adoption"] or ph["all_decoded_bytes_equal"] is not True
                or ph["proof_credit_added"] is not False or ph["raw_git_availability_asserted"] is not (not compressed)):
            raise RuntimeError("The later complete physical readback does not bind the exact accepted carrier")
        response = ph["supported_full_base64_response"]
        captured = response["structuredContent"]
        if (response["isError"] is not False or captured["encoding"] != "base64"
                or captured["sha"] != expected["payload"]["git_blob"]
                or captured["display_url"] != "https://github.com/" + REPO + "/blob/" + ph["commit"] + "/" + ph["path"]):
            raise RuntimeError("The supported full physical response has a different object or location")
        payload = base64.b64decode(re.sub(r"\s+", "", captured["content"]), validate=True)
        checked(payload, expected["payload"], "Complete supported physical payload readback")
        if compressed:
            desc = d[role + "_descriptor"]
            output = {"algorithm": "zlib", "kind": "BOUNDED_ZLIB_GIT", "level": 9,
                      "maximum_decoded_bytes": p["object"]["bytes"] + 1, "maximum_payload_bytes": 4194304, "wbits": 15}
            if (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1"
                    or tr["status"] != "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"
                    or manifest["schema"] != "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_MANIFEST_V1"
                    or tr["compressed_payload"] != expected["payload"] or tr["descriptor"] != expected["descriptor"]
                    or tr["compressed_roundtrip_verified"] is not True or tr["output_transport"] != output
                    or manifest["output_transport"] != output or expected["payload"]["bytes"] > output["maximum_payload_bytes"]
                    or p["transport"] != {"kind": "BOUNDED_ZLIB_GIT", "payload": expected["payload"],
                        "descriptor": expected["descriptor"], "maximum_decoded_bytes": p["object"]["bytes"] + 1}
                    or rec["schema"] != "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1"
                    or rec["compressed_payload"] != expected["payload"] or rec["descriptor"] != expected["descriptor"]
                    or rec["all_compressed_byte_hashes_exact"] is not True or rec["raw_git_availability_asserted"] is not False
                    or desc["schema"] != "p196-exact-zlib-object-carrier-v1" or desc["algorithm"] != "zlib"
                    or desc["byte_verification"] != "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED"
                    or desc["compressed"] != expected["payload"] or desc["object"] != p["object"]
                    or desc["Root_adoption"] != p["root_adoption"] or desc["original_full_PASS_receipt"] != p["qualified_receipt"]
                    or desc["original_path"] != tr["extracted_member"]
                    or desc["payload_path"] != "object/" + p["object"]["git_blob"] + ".olean.zlib"):
                raise RuntimeError("Exact compressed carrier descriptor or bounded decoding contract differs")
        elif (tr["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
                or tr["status"] != "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
                or manifest["schema"] != "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_MANIFEST_V1"
                or expected["payload"] != p["object"] or expected["descriptor"] is not None
                or p["transport"] != {"kind": "RAW_GIT", "payload": p["object"]}
                or rec["schema"] != "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"
                or rec["all_byte_hashes_exact"] is not True):
            raise RuntimeError("Exact raw carrier identity differs")
    return d

def validate_legacy_copy_catalog():
    if (PROVIDERS["schema"] != "ORIGINAL196_LITERAL_STAGE33_FOUR_COPY_CATALOG_V1"
            or PROVIDERS["count"] != 4 or PROVIDERS["accepted_pairs"] != PROVIDER_SPECS
            or PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC] or PROVIDERS["native_inline_providers"] != []
            or PROVIDERS["donors"] != [] or PROVIDERS["authorities"] != COPY_AUTHORITIES
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [MOD11_PROVIDER_SPEC["module"], WORDS_PROVIDER_SPEC["module"]]
            or PROVIDERS["required_union"] != 4 or PROVIDERS["unused_providers"] != 0
            or [p["canonical_provider_index"] for p in PROVIDER_SPECS] != [1, 2]):
        raise RuntimeError("Only exact canonical Foundation/Defs and the separately qualified seed1da8 and Words544a may be copied")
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
    if (len(available) != 2 or len(edges) != 1
            or PROVIDERS["project_edges"] != edges + [{"module": p["module"], "dependency": m} for p in (MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC) for m in p["imports"]]):
        raise RuntimeError("Exact Foundation/Defs plus seed1da8 and Words544a topology differs")
    if (portability["schema"] != "ROOT361_CURRENT_OBSERVER_BINARY_PORTABILITY_V1"
            or portability["status"] != "SIX_EXACT_ORIGINAL_OBJECTS_FULL_BINARY_READBACK_VERIFIED"
            or portability["attachment_commit"] != "bce97e6c9a7d888d32c918ff2c9f9e7cbe4c6379"
            or portability["total_raw_bytes"] != 3303552 or len(portability["rows"]) != 6
            or portability["native_processes"] != 0 or portability["source_rebuilds"] != 0
            or portability["proof_replays"] != 0):
        raise RuntimeError("Original six-object portability custody differs")
    for provider in (p for p in PROVIDER_SPECS if p["canonical_provider_index"] >= 7):
        matches = [r for r in portability["rows"] if r["module"] == provider["module"]]
        if len(matches) != 1:
            raise RuntimeError("Missing unique selected original binary portability row")
        row = matches[0]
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
    validate_mod11_original_pass()
    available.add(MOD11_PROVIDER_SPEC["module"])
    validate_stage33_words_original(available)
    available.add(WORDS_PROVIDER_SPEC["module"])
    if len(available) != 4:
        raise RuntimeError("Exact four copied modules are required")
    return available

def hydrate_providers():
    validate_legacy_copy_catalog()
    canonical, _ = pinned_json(COPY_AUTHORITIES["current_provider_catalog"],
                               "Complete original qualification for the two canonical copies")
    restoration = []
    for index, provider in enumerate(CURRENT_PROVIDER_SPECS, 1):
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], provider["module"] + " copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], provider["module"] + " retained object payload")
        if transport["kind"] == "BOUNDED_ZLIB_GIT":
            decoder = zlib.decompressobj()
            obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
            if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail or decoder.flush()):
                raise RuntimeError("Copied compressed carrier is truncated, oversized or has trailing data")
        elif transport["kind"] == "RAW_GIT":
            obj = payload
        else:
            raise RuntimeError("Unreviewed copied-object transport")
        checked(obj, provider["object"], provider["module"] + " exact original object")
        if index <= 2:
            evidence = {
                "kind": "EXACT_CURRENT9074621_QUALIFIED_COPY",
                "canonical_authority": COPY_AUTHORITIES["current_provider_catalog"],
                "canonical_provider_index": provider["canonical_provider_index"],
                "complete_original_qualification": canonical["providers"][index - 1],
                "original_guard6_cache": COPY_AUTHORITIES["original_guard6_cache"],
                "qualified_receipt": provider["qualified_receipt"],
                "later_six_portability": COPY_AUTHORITIES["later_object_portability"] if index >= 7 else None,
                "retained_transport": transport, "new_official_checker_credit": False,
                "no_compile": True, "no_replay": True}
        elif provider["module"] == MOD11_PROVIDER_SPEC["module"]:
            evidence = validate_mod11_original_pass()
        else:
            evidence = {
                "kind": "EXACT_STAGE33_ORIGINAL_THREE_GATE_PASS_COPY",
                "qualified_receipt": provider["qualified_receipt"],
                "root_adoption": provider["root_adoption"],
                "original_native_invocations": 1, "original_separate_official_checker": True,
                "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
                "retained_transport": transport, "no_compile": True, "no_replay": True}
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"], evidence))
    if len(PROVIDER_PINS) != 4 or len(INITIAL_PROVIDER_MODULES) != 4:
        raise RuntimeError("The exact four copied providers are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "P196_LITERAL_STAGE33_FOUR_COPY_CONTEXT_V1",
        "accepted": 2, "owned_actual_PASS": 2, "native_inline_only": 0, "installed": restoration,
        "original_authorities": COPY_AUTHORITIES, "archive_donor_downloads": 0,
        "mod11_copy_authority": MOD11_COPY_POLICY_PIN,
        "words_original_evidence": WORDS_EVIDENCE_PINS,
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
    })
    return restoration

def build_imported_audit(target):
    if target["module"] == TARGET_SPECS[0]["module"]:
        specification = TARGET_SPECS[0]
        if (target["source_identity"] != specification["source"]
                or target["audit_bindings"] != LITERAL_TYPED_AUDIT_BINDINGS
                or target["expected_audit_count"] != 3 or target["expected_imported_audit_count"] != 3
                or target["exact_ordered_audit_names"] != specification["audits"]
                or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != []
                or target["imported_audit_source_utf8"] != LITERAL_TYPED_AUDIT_SOURCE
                or target["imported_audit_source_identity"] != LITERAL_TYPED_AUDIT_IDENTITY):
            raise RuntimeError("Exact literal three-contract imported driver differs")
        checked(LITERAL_TYPED_AUDIT_SOURCE.encode(), LITERAL_TYPED_AUDIT_IDENTITY,
                "Literal source-author typed audit driver")
        return LITERAL_TYPED_AUDIT_SOURCE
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
            or M["prior_source_current_disposition"] != "ONE_FRESH_LITERAL_STAGE33_EXACT_FOUR_ACCEPTED_COPIES_NO_REPLAY"):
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact one-source literal196 stage33 catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact four original qualified copy catalog")
    if CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 1 or len(TARGET_SPECS) != 1:
        raise RuntimeError("Exactly one fresh reviewed literal196 stage33 source is selected")
    if M["current_snapshots"] != DENIAL_SNAPSHOT_PINS:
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
                or target["full_topological_sequence"] != index
                or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
                or target["native_entries_at_preparation"] != 0 or target["data_only"] is not False):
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
                or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != specification["type_checks"]
                or len(target["audit_bindings"]) != len(specification["audits"])
                or any(b["declaration_visibility"] != "public" for b in target["audit_bindings"])
                or [b["source_directive"] for b in target["audit_bindings"]] != directives):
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
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [3]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact empty selected graph or three-audit ordering differs")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    configure_deadline()
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 1, "inline_audits": 3, "imported_audits": 3,
        "accepted": 2, "owned_PASS": 2, "native_inline_only": 0,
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
    name = "original196-stage33-literal-entry-repair01-one-source-current4-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_LITERAL_STAGE33_FOUR_ORIGINAL_COPY_ONLY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 2, "original_FULL_PASS_providers": 2,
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
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/deefa852a33bb36b3453898fae41bbe482581f65.json?ref=main"
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json?ref=main"
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/eb6427cbfece9037750ae3695212b676c13b1303.json?ref=main"
        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/d144cb12e030ff07054a1e98d8aeba520c99434f.json?ref=main"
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
    if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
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
        CONTROL_STAGE = "EXACT_TWENTY_SIX_QUALIFIED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_ONE_FRESH_SUPPORT67CA_SOURCE_CHECK"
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
