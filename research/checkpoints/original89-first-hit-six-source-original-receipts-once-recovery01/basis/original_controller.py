#!/usr/bin/env python3
"""Six fixed literal89 sources over thirty-three exact accepted copies.
Inert preparation; Root alone freezes, activates and creates original source bindings.
All supplied full-type drivers and fully qualified audit names remain exact.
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
PREFIX = "research/checkpoints/original89-first-hit-six-source-current33-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original89-first-hit-six-source-current33-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8302706624
CLAIM_MARKER = "ORIGINAL89_FIRST_HIT_SIX_SOURCE_CURRENT33_HOSTED_RESERVED"
TARGET_SOURCES = ("b8793e9fed75c86dab6dc105d5de0cca80a4bb6e", "c842eb7d70e36df9323422fc58bc3d663440352f", "b37e9c8f027c62caea1303e2ff60627435e086c9", "317723ae45bcec0ee9ad1ebca71a80f36ed19e46", "8509c9be71558534f3da646b2010ff8261c9d106", "0e83e3138abd098a9586d01fefed7f1e11720399")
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

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3", "bcc6e37845e38b79d19f76624d9a71be148ff7c9", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "4352d49a986003e9fe1dab52714233109faf099a", "3909b7a1d8a2e90fd84dc0aa376965aa60342407", "48e519de0dbdbcdeb43144a855bc56de75e0bb3e", "ebc1388c7ac2776911ea7f8224180d89d18bf9fb", "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "b8cbeabbe2e037a3d2c899002acb4b447609b163", "e44b8bfe5361720837db4ebccad28e9d7ac8a2da", "aa53a52fc6d4303d5159678e05e26d092df3f56d", "cec139129bd249c277312632f7dc9a6589dd71ab", "0bbb3d636457794a2c78b871bd5b1232e62509af", "4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb", "936e2df6389e74e4d020f2faee2bf9aea77d8f0f", "9db953ecf6fdbe4ab107beeda095cc908102065d", "d4345497be977509ee01f9f9fad20ac249d169c5", "4bc0ed5e9cd28ce8f1eda68126aa948730d789e1", "7a6c51b38ea907c087e0b225400186ec61bffb79", "9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab", "6c50ae21375785baf7a50bb111901d632795f878", "72f84996bd55006839ad1d316733b646d7b154b0", "994a7e69a80cafe30ba2e1c873d86e76fa3ee70b", "deefa852a33bb36b3453898fae41bbe482581f65", "81c24ad8b1b0c5de670a61e5593f8c045ab45866", "fd1088211e103ef6515b33f4a6dbf776a8517bca", "b1541ba84c30f9b2231fa7801b059e185fb31495", "e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71", "27a2eeb40209a286211c29655cb4267722821a76", "0090cae452815e673d5cae15f407dfadf7060fd1", "eb6427cbfece9037750ae3695212b676c13b1303", "d144cb12e030ff07054a1e98d8aeba520c99434f", "ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df", "f3a427d6ce67df47a97ba017262a57f2b4ae0703", "11f662e83c3c16df27b27e6f4b54f593f7ec8532", "e8a024aa48c4b31741c0ecfbd69d05a3580af427", "2d9ffa9ee27f4d9b3e86cbec3471f25ca21f672a", "8caeee1750a4a215143583713f785010618b5e02", "8cc71805ad7009bd698a8f78d9960bd8eceff325", "ee5198cc2dae7b14bb2b6075bf717bf83cae8238", "8a865176625283648a8a20dd2411ed77670eb0a2", "7742b0b922e0e2de96fa9fba46253f11d211bac2", "c7405852744dc641967344df5da46c808046bad2", "3d8a1f4a7d7b6c28a82c800b622e1dfec2bbced2", "377db9fe9000bb12d373e543c10f0dbcbd52c2d7", "a6a89976186fb34f7082d3cf6e5549f718216f6e", "7754304e87fa3d9c6741827abca2c1e10de7c838", "e2f8778a589af0f6ff302d2490cbb5a00c8d3ade", "fc28b55eeba930a908f10acdf017c1641eb97929", "7943a1ed61ec544abbcfd7c6c8d3f7c9934bb51e", "17176b4bdfd78391adb319c1f1188b84f23479ec", "fc449d9439d46150ef53831c387c9193625c0b7a", "0da6458bd5f104e230522520da5220d7a671663a", "544a3eaefcee1d7be43e7379253c783bea3f09a0", "039d278a466d6a2187e24bd19e49291d6eb5d022", "0c6439f9430276197b75b7cc83476517cce30a10", "67ca3fa2530fac439e961c9697d3ed2e6b6cf417", "cf685a091b22e7116c322823da51fb8f976e2d20", "344ae6a960590aee0f2db4039118f4e4cc49a795", "475ddd78923ee3db29c8fad5dbce0f402c3e9d9e")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0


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

ORIGINAL17_CATALOG_PIN = {"bytes":646222,"sha256":"d35790e3b4e333746b106e4c51c55f7c5a60d4fa5972a94087dc67a4e233cb7e","git_blob":"a037b6f10a2d1dd7f961cd69cfe40276bd3e19f0"}

ORIGINAL_GENERIC_TWO_CATALOG_PIN = {"bytes":148889,"sha256":"684ac07f5e84549dff52dae6cbe1873e6211100cbdda32325076c9fa6c3083ea","git_blob":"d55c19e9c8adbfc368722757e81e985c08ac9e0e"}

CURRENT17_PROOF_COPY_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"source\":{\"bytes\":11044,\"sha256\":\"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c\",\"git_blob\":\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\"},\"object\":{\"bytes\":604192,\"sha256\":\"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\"git_blob\":\"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":604192,\"sha256\":\"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\"git_blob\":\"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":42712,\"sha256\":\"da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235\",\"git_blob\":\"63d149cd78843efadd2b8181eac667a66970acd3\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\",\"P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\",\"P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\",\"P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\",\"P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.WeightedPrefixComputation\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9966,\"sha256\":\"8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9\",\"git_blob\":\"f61b5473d5b93fc60add7d9cbf44f0174b17555c\"},\"original_binding_commit\":\"bfb95cd75a411493b9e0b5ee2e012fd3a5e35fda\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/48e519de0dbdbcdeb43144a855bc56de75e0bb3e.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4872,\"sha256\":\"35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce\",\"git_blob\":\"ae9dd8980c6016d29c4f31698214bd9ab1f360bc\"},\"full_binary_readback\":{\"bytes\":1809,\"sha256\":\"16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a\",\"git_blob\":\"3c838e6753da4173017dd616386478b8a9ef0645\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/weighted_prefix/object/edf1bb711d6d28fb99224d5562a08e1cece3c9f8.olean\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.RawPrefixProjection\",\"source\":{\"bytes\":15270,\"sha256\":\"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8\",\"git_blob\":\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\"},\"object\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\",\"P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.RawPrefixProjection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9869,\"sha256\":\"b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678\",\"git_blob\":\"b4deb5a471529211f263bcc0ad2d8468b0cecbf2\"},\"original_binding_commit\":\"ab6ec3595307e98fad1fc2295c7cb64d1c3185ec\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ebc1388c7ac2776911ea7f8224180d89d18bf9fb.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4855,\"sha256\":\"254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d\",\"git_blob\":\"ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b\"},\"full_binary_readback\":{\"bytes\":1802,\"sha256\":\"1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a\",\"git_blob\":\"3adfe438f2f960f3c86f9e96ef0fecee70323688\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/raw_projection/object/3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2.olean\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"source\":{\"bytes\":48078,\"sha256\":\"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\"git_blob\":\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"},\"object\":{\"bytes\":5414912,\"sha256\":\"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\"git_blob\":\"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"},\"imports\":[\"P196.OriginalCountObserver.RawPrefixProjection\",\"P196.OriginalCountObserver.FixedDepthTwoBase\",\"P196.OriginalCountObserver.CarryParityFactor\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1072,\"sha256\":\"6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42\",\"git_blob\":\"0c6dbbabc5538c5f3dc65d7db1341ef82d11686e\"},\"payload\":{\"bytes\":1241827,\"sha256\":\"512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6\",\"git_blob\":\"5853b497609c1f4a5b0a177aaccf84c6ffdc568f\"},\"maximum_decoded_bytes\":5414913},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FixedDepthTwoImageProjection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":18605,\"sha256\":\"b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252\",\"git_blob\":\"0c4100818d42d0c65e29e207373818a7d8a00267\"},\"original_binding_commit\":\"6f173fe1f31ceba760c43f0ef612bcb0a8bc45ed\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":5512,\"sha256\":\"83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d\",\"git_blob\":\"20b3c77f405f71005e059885b7dc43dc1dd3156b\"},\"full_binary_readback\":{\"bytes\":2149,\"sha256\":\"c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7\",\"git_blob\":\"6168115d83c5df27e73c7d776bfbe00493696243\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/image_projection/object/6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb.olean.zlib\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}}]")

CURRENT17_PROOF_EVIDENCE_PINS = json.loads("{\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"manifest\":{\"bytes\":199012,\"sha256\":\"2931e6288fe29befde7983098d6fc84f3390a3f072bd09ae1a7ef41ea2f988bc\",\"git_blob\":\"c542cdb0707b80d885b142215f21753b43200983\"},\"source_catalog\":{\"bytes\":255571,\"sha256\":\"00101d7bfeb733107642cb25a505c00aaab3af72b37eb0471d4c4f1ef96c522e\",\"git_blob\":\"f6f6aaf1a4908c71e6b39ccd07c8102e56438b5e\"},\"entry_custody\":{\"bytes\":3562,\"sha256\":\"77c6d6f3cc87b2e5175da9d03cd24677b6289a760f2fe7c27b4cc1a43173c720\",\"git_blob\":\"e333efd693eb43e6f9e98ba36041238f381492f5\"},\"admission\":{\"bytes\":3836,\"sha256\":\"325a524878235c963484372f33d86a5c61e1acbfc2bccc732337111c1f7f1d95\",\"git_blob\":\"68a1721a37cbb2f0432ba53c4cd72f1c2ba1a8ad\"},\"summary\":{\"bytes\":219654,\"sha256\":\"d5fa4e5b109428a80ae5c12cca23aca60d2705af866e7962012a3eb7cd043e10\",\"git_blob\":\"bd561b06927dcb47c5833541191e640687871291\"},\"frame_index\":{\"bytes\":110622,\"sha256\":\"3fcfa730c34911a076edca160f05f1feb037148b6966e1d1245d89c695f86dac\",\"git_blob\":\"c6eb6953e5bb6dbbf95770669d96a753af0d6ff3\"},\"run\":{\"bytes\":13949,\"sha256\":\"0efd7b1ff4d5faef84e52390c52dd3029af067a516e34d407079248df309e3c2\",\"git_blob\":\"35a8d903764c751d0d1c03d706113b091d4f7076\"},\"jobs\":{\"bytes\":3235,\"sha256\":\"e7be05da8bfa6bf46bb514157e4052bd9d426909eeddb67d9878fdda2c3d6751\",\"git_blob\":\"0434f6a3424f14f31f6c910a10973cd74c22a1be\"},\"artifacts\":{\"bytes\":10546,\"sha256\":\"a6b942daa8fa88d3a4e0768d0ce6f6a2ccefe39a1aa44ea164af92675a854ff9\",\"git_blob\":\"bf79321805bf80aeb908305320bbe078f3682200\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"},\"receipt_1\":{\"bytes\":42712,\"sha256\":\"da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235\",\"git_blob\":\"63d149cd78843efadd2b8181eac667a66970acd3\"},\"receipt_2\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"receipt_3\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"binding_1\":{\"bytes\":9966,\"sha256\":\"8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9\",\"git_blob\":\"f61b5473d5b93fc60add7d9cbf44f0174b17555c\"},\"binding_2\":{\"bytes\":9869,\"sha256\":\"b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678\",\"git_blob\":\"b4deb5a471529211f263bcc0ad2d8468b0cecbf2\"},\"binding_3\":{\"bytes\":18605,\"sha256\":\"b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252\",\"git_blob\":\"0c4100818d42d0c65e29e207373818a7d8a00267\"},\"create_1\":{\"bytes\":83608,\"sha256\":\"de54dd8a10530a9f33687a754691f1d106cc716cc3ab1594fe6d193ecb81275a\",\"git_blob\":\"0adb112c97694fa382d377d26cced9b4d4efe137\"},\"create_2\":{\"bytes\":82996,\"sha256\":\"46253e0f96ba5dc5550a3380c3c054f2bf75357f14f13ca70a7af4fe758c8d70\",\"git_blob\":\"2929b8756cc6a4b3c4f70130c78f9145ca215343\"},\"create_3\":{\"bytes\":142043,\"sha256\":\"bff25e5015439e62157108055ea8659c68794c46e7654cb0cf1d85200a74af29\",\"git_blob\":\"211a758914884e531306eb10e2162f59b2d1509e\"},\"transport_1\":{\"bytes\":4872,\"sha256\":\"35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce\",\"git_blob\":\"ae9dd8980c6016d29c4f31698214bd9ab1f360bc\"},\"transport_2\":{\"bytes\":4855,\"sha256\":\"254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d\",\"git_blob\":\"ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b\"},\"transport_3\":{\"bytes\":5512,\"sha256\":\"83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d\",\"git_blob\":\"20b3c77f405f71005e059885b7dc43dc1dd3156b\"},\"physical_1\":{\"bytes\":1809,\"sha256\":\"16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a\",\"git_blob\":\"3c838e6753da4173017dd616386478b8a9ef0645\"},\"physical_2\":{\"bytes\":1802,\"sha256\":\"1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a\",\"git_blob\":\"3adfe438f2f960f3c86f9e96ef0fecee70323688\"},\"physical_3\":{\"bytes\":2149,\"sha256\":\"c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7\",\"git_blob\":\"6168115d83c5df27e73c7d776bfbe00493696243\"},\"descriptor_3\":{\"bytes\":1072,\"sha256\":\"6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42\",\"git_blob\":\"0c6dbbabc5538c5f3dc65d7db1341ef82d11686e\"}}")

STAGE33_GENERIC_COPY_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\",\"source\":{\"bytes\":14011,\"sha256\":\"947fdec075b9d800a986783c65a318bf4f96892c746f656e4c09a92f2efdccec\",\"git_blob\":\"0da6458bd5f104e230522520da5220d7a671663a\"},\"object\":{\"bytes\":405176,\"sha256\":\"d068142a1c7e2f6f25f0ae2e79a082154d350853aab079bebceb2a9f8356f2d7\",\"git_blob\":\"29bb1df349622f89da507ba69ac6d2dac0af3b56\"},\"imports\":[\"P196.OriginalCountObserver.SubsetFibreInverse\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":405176,\"sha256\":\"d068142a1c7e2f6f25f0ae2e79a082154d350853aab079bebceb2a9f8356f2d7\",\"git_blob\":\"29bb1df349622f89da507ba69ac6d2dac0af3b56\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":50610,\"sha256\":\"f2f59f30bb173f178fc8a0f911ef2c46987714b836ef6fc755edcbb4a5184f76\",\"git_blob\":\"1ad032d135950aae27f64337d20ec17e7062bacf\"},\"root_adoption\":{\"bytes\":6965,\"sha256\":\"3e8c1c3f354821bf196a28772e23b5ada244dafd6f83cdc60e54813d3dc9248f\",\"git_blob\":\"03c7237d83c0d866248dad50c70a11b2a4c2d55b\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.pullback_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prune_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.supported_succ\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prefix_family_complete\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.leaf_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.filtered_leaf_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.split_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.same_index_test\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FiniteFibreDecisionCertificate\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.pullback_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prune_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.supported_succ\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prefix_family_complete\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.leaf_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.filtered_leaf_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.split_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.same_index_test\\n\",\"original_run\":53212757553,\"original_head\":\"56fd15aae371d6561cb0601bce566b9b4291980d\",\"original_job\":164785214019,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ROOT_CREATED_GLOBAL_ORIGINAL\",\"original_binding_identity\":{\"bytes\":11472,\"sha256\":\"5bb1711be8885ed24ec7f1a399c9579adaed438f556d72f09db4008477ae5652\",\"git_blob\":\"d06d5ead367880f6fc033cb9d3e49a985825f038\"},\"original_binding_commit\":\"046233f4e7474e50cd8d589c1ed80517140b2471\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/0da6458bd5f104e230522520da5220d7a671663a.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"physical_copy_available\":true,\"qualification\":\"Exact original compile, official same-object checker, and eight ordered imported audits passed. Separate transport and complete physical Git readback bind the same original object without proof execution.\",\"exact_transport_receipt\":{\"bytes\":4848,\"sha256\":\"fe73dd5a9f2a2cff209f6978649e62f5f67e8b23c4ba73cc4da91b1a4363d7a7\",\"git_blob\":\"9fb12949de62dd070fda0e77a2b22f95c2f1f744\"},\"full_binary_readback\":{\"bytes\":1729,\"sha256\":\"e7207a5f4cbfeb95c756b4da4c5074d661a3c3190bfbcbb5c00a06e51ff290b5\",\"git_blob\":\"bc9af5bcd0dfc99b395250a7a87bba193976b8fe\"},\"raw_object_publication\":{\"commit\":\"03f0cfb7990436bbd3f617d04c184e5c35d2033f\",\"path\":\"research/checkpoints/original196-generic-fibre-repair01-object-once-transport01/object/29bb1df349622f89da507ba69ac6d2dac0af3b56.olean\"},\"materialization\":{\"bytes\":1793,\"sha256\":\"9310a56f30806f6e80e229bec08d6d653813bf243ef7c825b1f192aec38c944a\",\"git_blob\":\"addebc31d3b9c64e88e82ddc55f47128d882b341\"}}")

STAGE33_GENERIC_EVIDENCE_PINS = json.loads("{\"root_adoption\":{\"bytes\":6965,\"sha256\":\"3e8c1c3f354821bf196a28772e23b5ada244dafd6f83cdc60e54813d3dc9248f\",\"git_blob\":\"03c7237d83c0d866248dad50c70a11b2a4c2d55b\"},\"receipt\":{\"bytes\":50610,\"sha256\":\"f2f59f30bb173f178fc8a0f911ef2c46987714b836ef6fc755edcbb4a5184f76\",\"git_blob\":\"1ad032d135950aae27f64337d20ec17e7062bacf\"},\"summary\":{\"bytes\":33295,\"sha256\":\"64dfb50d03527d0c038a2d6541c9a78ee4e83970c9a76be07d8b9a23078e7e42\",\"git_blob\":\"81a72ee293af17375db816a68bdb80ba6e36e44a\"},\"binding\":{\"bytes\":11472,\"sha256\":\"5bb1711be8885ed24ec7f1a399c9579adaed438f556d72f09db4008477ae5652\",\"git_blob\":\"d06d5ead367880f6fc033cb9d3e49a985825f038\"},\"creation\":{\"bytes\":93665,\"sha256\":\"807d2d277f213dbaa0f5409b5bec6d89b95688260c96094ab99f8205d3afe9dd\",\"git_blob\":\"403f7ef58bc5f5bfe5505f569b3142091f34b584\"},\"admission\":{\"bytes\":1312,\"sha256\":\"60131f40c98d611ecace6070a160070ce16be02886f061ae2d065ce61178e8ce\",\"git_blob\":\"28cc10717f2be2a01cfba6e4f67acf8b55825782\"},\"manifest\":{\"bytes\":52944,\"sha256\":\"f62eb3644747053cddab6708c46fab56172756d164b56c73b3ee842175a36137\",\"git_blob\":\"3a4eb18de1f052f4d209c5563ab989196bff8ae1\"},\"source_catalog\":{\"bytes\":28955,\"sha256\":\"6a2b397bbf90648f71fea449f30f31f75f11b34d0414b35939c4719e83f6a6f7\",\"git_blob\":\"fea0ad14d912ace7637953f92c33f3387325b73b\"},\"materialization\":{\"bytes\":1793,\"sha256\":\"9310a56f30806f6e80e229bec08d6d653813bf243ef7c825b1f192aec38c944a\",\"git_blob\":\"addebc31d3b9c64e88e82ddc55f47128d882b341\"},\"physical\":{\"bytes\":1729,\"sha256\":\"e7207a5f4cbfeb95c756b4da4c5074d661a3c3190bfbcbb5c00a06e51ff290b5\",\"git_blob\":\"bc9af5bcd0dfc99b395250a7a87bba193976b8fe\"},\"transport\":{\"bytes\":4848,\"sha256\":\"fe73dd5a9f2a2cff209f6978649e62f5f67e8b23c4ba73cc4da91b1a4363d7a7\",\"git_blob\":\"9fb12949de62dd070fda0e77a2b22f95c2f1f744\"}}")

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

CURRENT_PROVIDER_SPECS = PROVIDER_SPECS + COMPILED_PROVIDER_SPECS[:4] + CURRENT17_PROOF_COPY_SPECS + GENERIC_PROVIDER_SPECS + [STAGE33_GENERIC_COPY_SPEC, WORDS_PROVIDER_SPEC] + STAGE33_THREE_PROVIDER_SPECS

MOD11_ORIGINAL_PROVIDER_SPECS = json.loads("[{\"module\":\"P196.Foundations.LychrelDigitSums\",\"source\":{\"bytes\":218799,\"git_blob\":\"8a865176625283648a8a20dd2411ed77670eb0a2\",\"sha256\":\"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57\"},\"object\":{\"bytes\":13922984,\"git_blob\":\"63f80c5d3211e3835241337b7622593246519fb3\",\"sha256\":\"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4\"},\"imports\":[\"Std\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1191,\"sha256\":\"da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef\",\"git_blob\":\"d5a201c7e0d15f6f522e3f722c53236267468207\"},\"payload\":{\"git_blob\":\"2872ff56eb3ebb460810ea86a150f475adc8d97a\",\"bytes\":4623361,\"sha256\":\"c231dd4b9d490066458d1a632fb34619b6439cbee68ee08dde7e19e5890f3e14\"},\"maximum_decoded_bytes\":13922985}},{\"module\":\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\",\"source\":{\"bytes\":3209,\"git_blob\":\"7742b0b922e0e2de96fa9fba46253f11d211bac2\",\"sha256\":\"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014\"},\"object\":{\"bytes\":360240,\"git_blob\":\"9fbc6057e834119daa7e89f4c6dfc5c60e35da1b\",\"sha256\":\"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878\"},\"imports\":[\"P196.Foundations.LychrelDigitSums\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":360240,\"git_blob\":\"9fbc6057e834119daa7e89f4c6dfc5c60e35da1b\",\"sha256\":\"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878\"}}}]")

MOD11_ORIGINAL_COPY_AUTHORITIES = json.loads("{\"providers528\":{\"bytes\":26801,\"sha256\":\"7d0cec5137841a630da245c676c5e554140131f60ffdd064277d0ee75ba151b0\",\"git_blob\":\"9224e2259f951d2ec4aa0f55b87bad75aec8e8dc\"},\"retiming628\":{\"bytes\":37310,\"sha256\":\"41951b80a89b2df39ae5f342b0fb60ee9842f807a2312af360a2b0412c59b2fb\",\"git_blob\":\"6781df1e0801da3b8d3cd719e6768026b3a63b45\"},\"foundation_carrier_descriptor\":{\"bytes\":1191,\"sha256\":\"da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef\",\"git_blob\":\"d5a201c7e0d15f6f522e3f722c53236267468207\"},\"foundation_original_authority\":{\"bytes\":259160,\"sha256\":\"736e90b59a5aaf21c48249fcaaa2d4240786b7992822baea1dddaf8b807161b0\",\"git_blob\":\"854a524d1a0e46489870088fcd4cb9122cda5458\"}}")

MOD11_PROVIDER_SPEC = json.loads("{\"module\":\"P196.Original196FirstCountFourModEleven\",\"source\":{\"bytes\":12310,\"sha256\":\"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2\",\"git_blob\":\"1da8e621ef4539a14761c2170cda665835745d38\"},\"object\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"policy\":{\"bytes\":11485,\"sha256\":\"747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b\",\"git_blob\":\"e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34\"},\"original_receipt\":{\"bytes\":44499,\"sha256\":\"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7\",\"git_blob\":\"48ecd45487fb9ac6e7d98e9e64367f704e64fe35\"},\"Root_adoption\":{\"bytes\":26023,\"sha256\":\"40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e\",\"git_blob\":\"851494979059adae0eb3180c4572c0d0113328e4\"},\"physical_readback\":{\"bytes\":1527,\"sha256\":\"52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857\",\"git_blob\":\"2d17ad67101704341a2825fb4587bcf3be7bc5df\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}}")

MOD11_COPY_POLICY_PIN = json.loads("{\"bytes\":11485,\"sha256\":\"747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b\",\"git_blob\":\"e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34\"}")

MOD11_COPY_POLICY = json.loads("{\"schema\":\"ORIGINAL196_ACCEPTED_MOD11_COPY_AUTHORITY_V1\",\"status\":\"PREPARED_EXACT_ORIGINAL_FULL_PASS_COPY_ONLY\",\"original_run_id\":\"53156075732\",\"original_job_id\":164605849754,\"original_head\":\"c84335ba2121bf69c5fdfac6de1b9368aeef7b17\",\"original_attempt\":1,\"original_target_index\":1,\"original_binding_schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"original_admission_schema\":\"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1\",\"original_admission_begin\":\"<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->\",\"original_admission_end\":\"<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->\",\"pins\":{\"original_manifest\":{\"bytes\":50662,\"sha256\":\"d528718dd83d49c3c1736a36297cd07e42986915c01cca5c7bc26b5ec99c77c4\",\"git_blob\":\"432125550fecb803d6017bd0ede996ace8f9f1d4\"},\"original_controller\":{\"bytes\":111904,\"sha256\":\"f9267c859ed680207115d71f7adc5247946325718214b200a7304a7f3b20a3bc\",\"git_blob\":\"5f3c8efd1ff73f9596b14e88bc1c140b898a8033\"},\"original_source_catalog\":{\"bytes\":42806,\"sha256\":\"471772988f8e64f1a5076863da79e75d81072fbcbcc96c81e8a38a697693500c\",\"git_blob\":\"b4317d65157093a4f19d6dd1bf7672f6841b3310\"},\"original_provider_catalog\":{\"bytes\":4229,\"sha256\":\"55eae3d94b03a577d7a4c5f621db943a634d4dbb9580e87453d28f70099f3f90\",\"git_blob\":\"8f1985034f0615e28fb1d80365e8d227e322d53f\"},\"original_receipt\":{\"bytes\":44499,\"sha256\":\"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7\",\"git_blob\":\"48ecd45487fb9ac6e7d98e9e64367f704e64fe35\"},\"Root_adoption\":{\"bytes\":26023,\"sha256\":\"40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e\",\"git_blob\":\"851494979059adae0eb3180c4572c0d0113328e4\"},\"terminal_metadata\":{\"bytes\":72972,\"sha256\":\"71385f681fdf71e70b57eaca339c771ede909ae1846b1c0dda915685b5ea11b2\",\"git_blob\":\"5793c4f5bef6ae71b75b8cf771ce7f74b647a218\"},\"terminal_summary\":{\"bytes\":43430,\"sha256\":\"97736dcb4fa381662058c38c2bf156c7f2895c319c46123b1edbd94b8d3e91b1\",\"git_blob\":\"dbdc6de4ce674669b2aacd9feaedaadded6632e5\"},\"frame_index\":{\"bytes\":66014,\"sha256\":\"802d6019b23479ad740a25cced3fdf96d49190ef5c726867c3fdec8b1b8ae053\",\"git_blob\":\"f11ecfcf6a71d22836ffe328b6116c456d11da9f\"},\"original_creation_custody\":{\"bytes\":70501,\"sha256\":\"8020c49d2dc59647f5bffaa5f6d5667b24df9801366ea2e0a402c043848f9f30\",\"git_blob\":\"c100026b56c4976bf601caf80b777f8cb4c28c7c\"},\"original_admission_custody\":{\"bytes\":503221,\"sha256\":\"1b462f0e113c7a2bc3bef943ed95c1e65b8527a55dc2a025a10d5a06d066fc22\",\"git_blob\":\"68a67068c3aaadba991865b08bc053b6b47410e1\"},\"transport_receipt\":{\"bytes\":4785,\"sha256\":\"69a781a2575a99106ff3d6844fd13c4effcbc74fd50932b9e4518788cb80fcaf\",\"git_blob\":\"dfd460ee0a1b9eff452378caf13668c2f6ecfa38\"},\"transport_reconstruction\":{\"bytes\":11453,\"sha256\":\"601d82900b841d08861f3aa5928c58c1195e6ffeed4f9c67b8db33a0acc0a276\",\"git_blob\":\"7b71b9c5ae9a7b308f2a0a53b13854e2e9b983c3\"},\"physical_readback\":{\"bytes\":1527,\"sha256\":\"52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857\",\"git_blob\":\"2d17ad67101704341a2825fb4587bcf3be7bc5df\"}},\"expected_provider\":{\"module\":\"P196.Original196FirstCountFourModEleven\",\"source\":{\"bytes\":12310,\"sha256\":\"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2\",\"git_blob\":\"1da8e621ef4539a14761c2170cda665835745d38\"},\"object\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"}}},\"ordered_audits\":[\"Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_original_predecessor\",\"Agent107.FoldedTransducer.FirstCountFourModEleven.first_alias_not_from_mod11_valid_source\",\"Agent107.FoldedTransducer.FirstCountFourModEleven.original196_source_mod11_after_five\",\"Agent107.FoldedTransducer.FirstCountFourModEleven.original196_first_alias_ne_after_six\",\"Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_after_six\",\"Agent107.FoldedTransducer.FirstCountFourModEleven.literal196_first_alias_ne_all_times\"],\"verification_scope\":\"PUBLIC_THEOREM_AUDITS\",\"proof_claim\":\"EXACT_ORDERED_AUDITED_THEOREMS_ONLY\",\"required_status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"required_invocations\":1,\"required_stage_names\":[\"compile\",\"official_checker\",\"imported_axiom_audit\"],\"required_reports\":6,\"runtime\":{\"lean\":\"4.19.0 (6caaee842e94)\",\"toolchain\":\"leanprover/lean4:v4.19.0\",\"compiler_sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\",\"checker_sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"checker_revision\":\"e11f65c651edd58d68ba260015d2bfde5102cd7f\",\"standard_object_catalog\":{\"bytes\":260922,\"git_blob\":\"c61513526f4dbc8d56dbc2e006df20a49d046dfc\",\"sha256\":\"1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2\"}},\"original_compile_carrier\":{\"artifact_id\":18408326917,\"artifact_name\":\"original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-compile\",\"run\":\"53156075732\",\"head\":\"c84335ba2121bf69c5fdfac6de1b9368aeef7b17\",\"outer_archive\":{\"bytes\":343633,\"sha256\":\"087fc513ee26310ffeb3efa3f4a25df5482265fb7646fa4de558e0fab892d7bd\"},\"package\":{\"bytes\":343471,\"sha256\":\"5b5e27677f9ce4afcb61917a18e2a0e55ac77f1874f294af26eaaa8f72d18e2e\",\"git_blob\":\"c4c1ed5a02675b8cc475eaad669770f1cfd3b134\"},\"package_member\":\"target001-compile.tar.gz\",\"transport\":{\"label\":\"target001-compile\",\"artifact_name\":\"original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-compile\",\"package\":{\"bytes\":343471,\"sha256\":\"5b5e27677f9ce4afcb61917a18e2a0e55ac77f1874f294af26eaaa8f72d18e2e\",\"git_blob\":\"c4c1ed5a02675b8cc475eaad669770f1cfd3b134\"},\"exit_code\":0,\"wall_timeout\":false,\"elapsed_seconds\":1.5689201350000133,\"logs\":{\"stdout\":{\"original_identity\":{\"bytes\":3952,\"sha256\":\"f00f443f8c0ccfb36559a361876006ac8a45bf4a9c70bee7b0af4c2b64c5f911\",\"git_blob\":\"3e814571dbf47400ebaf916f5eb5228c5008017b\"},\"published_identity\":{\"bytes\":3416,\"sha256\":\"82e1dc6662a5619d1d2f99f052ee010d9d03773486bbc236a8a2bf06259c71c5\",\"git_blob\":\"291a2b707596c8dc51924ab9b397a5a645db7b06\"},\"redactions\":1,\"published_path\":\"transport/target001-compile.stdout.txt\"},\"stderr\":{\"original_identity\":{\"bytes\":422,\"sha256\":\"322624f7bcd6c8e1bcb4dd03f4e303bbd23a7ba5d178814f281bc7d0f49b0154\",\"git_blob\":\"46200c929d7d01700b05e6259a033d4809bf4735\"},\"published_identity\":{\"bytes\":422,\"sha256\":\"322624f7bcd6c8e1bcb4dd03f4e303bbd23a7ba5d178814f281bc7d0f49b0154\",\"git_blob\":\"46200c929d7d01700b05e6259a033d4809bf4735\"},\"redactions\":0,\"published_path\":\"transport/target001-compile.stderr.txt\"}}},\"immutable_overwrite\":false},\"original_result_carrier\":{\"artifact_id\":18408666986,\"artifact_name\":\"original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-result\",\"run\":\"53156075732\",\"head\":\"c84335ba2121bf69c5fdfac6de1b9368aeef7b17\",\"outer_archive\":{\"bytes\":12527,\"sha256\":\"ff6970c0f5ac48d50e5b6f8e03927ef08ebbd07c4950398fbade62800d5b2edb\"},\"package\":{\"bytes\":12367,\"sha256\":\"36f8d332805e4906ab039e97db391cfad5506af48a123a25617eb265327d5678\",\"git_blob\":\"ba29b5168baba924d4e8b706c3e3b7fad199572a\"},\"package_member\":\"target001-result.tar.gz\",\"transport\":{\"label\":\"target001-result\",\"artifact_name\":\"original196-mod11-count-nine-two-source-minimal2-artifact-only-53156075732-target001-result\",\"package\":{\"bytes\":12367,\"sha256\":\"36f8d332805e4906ab039e97db391cfad5506af48a123a25617eb265327d5678\",\"git_blob\":\"ba29b5168baba924d4e8b706c3e3b7fad199572a\"},\"exit_code\":0,\"wall_timeout\":false,\"elapsed_seconds\":1.2683768760000191,\"logs\":{\"stdout\":{\"original_identity\":{\"bytes\":3962,\"sha256\":\"4b5a40cf2c7fc5dcf965b24fdbe1a85451110f1b3ee32a6098222ac5e05f1c11\",\"git_blob\":\"2db2c3c43e339db9aba38a8a4f9ad9b9f407c80d\"},\"published_identity\":{\"bytes\":3418,\"sha256\":\"d930ac82e91c176cb271866b45e57cb9d930678c973a8d2fb85702af8a70eb12\",\"git_blob\":\"733bff0aa730df46c1cd2df08236a25d414fa254\"},\"redactions\":1,\"published_path\":\"transport/target001-result.stdout.txt\"},\"stderr\":{\"original_identity\":{\"bytes\":422,\"sha256\":\"673d3f9b3a368d84977e1e2bf13e275f5818cfb1e01602e8579dd9802e7c5749\",\"git_blob\":\"5458597686c02120d68583f866d4e0a3a4316283\"},\"published_identity\":{\"bytes\":422,\"sha256\":\"673d3f9b3a368d84977e1e2bf13e275f5818cfb1e01602e8579dd9802e7c5749\",\"git_blob\":\"5458597686c02120d68583f866d4e0a3a4316283\"},\"redactions\":0,\"published_path\":\"transport/target001-result.stderr.txt\"}}},\"immutable_overwrite\":false},\"physical_object_path\":\"research/checkpoints/original196-mod11-object-once-transport01/object/P196/Original196FirstCountFourModEleven.olean\",\"physical_object_commit\":\"c230b066bf419e461bcf058008e0b0cc665cb723\",\"transport_run_id\":\"53162057912\",\"transport_job_id\":164624624940,\"transport_head\":\"f0713f69a8f185be0b46da0a1f868791309dde58\",\"copy_context\":{\"retained_legacy_providers\":2,\"original_FULL_PASS_providers\":1,\"total\":3,\"donors\":0,\"required\":3,\"unused\":0},\"limits_and_authority\":{\"accepted_source_compilers\":0,\"accepted_provider_replays\":0,\"original_job_log_endpoint_reads\":0,\"author_binary_acquisitions\":0,\"claim_mutations\":0},\"qualification\":\"The proof provider is qualified by its original strict compiler, same-object official checker and imported audit receipt. The later transport only restores those exact bytes and supplies no new proof acceptance. The other accepted original cohort source eda26 is not copied here.\"}")

HISTORY_PROVIDER_SPEC = json.loads("{\"module\":\"P196.Original196ModElevenHistoryDomain\",\"source\":{\"bytes\":3436,\"sha256\":\"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2\",\"git_blob\":\"9a24550d2de2a7721d012966a395d3d244a88d6b\"},\"object\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"},\"imports\":[\"P196.Original196FirstCountFourModEleven\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"original_receipt\":{\"bytes\":77150,\"sha256\":\"304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063\",\"git_blob\":\"e54c8bae590c1fc51a758b833af62016b989a28c\"},\"Root_adoption\":{\"bytes\":20553,\"sha256\":\"765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96\",\"git_blob\":\"d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9\"},\"transport_receipt\":{\"bytes\":4784,\"sha256\":\"a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46\",\"git_blob\":\"6ce9cc4122f50634c125345ef5e89ce256dd5979\"},\"transport_reconstruction\":{\"bytes\":2299,\"sha256\":\"ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2\",\"git_blob\":\"381d69ca92a65b09cbc65baf28b03e628b7718c8\"},\"physical_readback\":{\"bytes\":1630,\"sha256\":\"65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d\",\"git_blob\":\"c651ca507d3bbdf3b4f7e298322b3ac22ef7818d\"},\"original_source_invocations\":1,\"raw_object_available\":true,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}}")

HISTORY_EVIDENCE_PINS = json.loads("{\"native_receipt\":{\"bytes\":77150,\"sha256\":\"304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063\",\"git_blob\":\"e54c8bae590c1fc51a758b833af62016b989a28c\"},\"Root_adoption\":{\"bytes\":20553,\"sha256\":\"765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96\",\"git_blob\":\"d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9\"},\"transport_receipt\":{\"bytes\":4784,\"sha256\":\"a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46\",\"git_blob\":\"6ce9cc4122f50634c125345ef5e89ce256dd5979\"},\"transport_reconstruction\":{\"bytes\":2299,\"sha256\":\"ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2\",\"git_blob\":\"381d69ca92a65b09cbc65baf28b03e628b7718c8\"},\"physical_readback\":{\"bytes\":1630,\"sha256\":\"65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d\",\"git_blob\":\"c651ca507d3bbdf3b4f7e298322b3ac22ef7818d\"}}")

D434_ORIGINAL_PROVIDER_CATALOG_PIN = json.loads("{\"bytes\":284296,\"sha256\":\"05a0b0757af683a60066236898a0a1d6fe5a6ad7620979ddf85947e99c0b4976\",\"git_blob\":\"267fc925006e9ad2819043c9078108c32990ec0a\"}")

D434_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\",\"source\":{\"bytes\":15368,\"sha256\":\"decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f\",\"git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\"},\"object\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"},\"imports\":[\"P196.OriginalForwardImage.TransducerLists\",\"P196.Original196ModElevenHistoryDomain\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"policy\":{\"bytes\":25731,\"sha256\":\"83067f209d34b4456d2277f99a06cc7e69c009eb2b565cadc9ec225171eeac25\",\"git_blob\":\"a051811d3fda2716ed51a16ae6607a7edb166637\"},\"original_receipt\":{\"bytes\":61581,\"sha256\":\"0d6669a2da496f83c8481369b920e313473d1a74f77af63cda5041663c8cbd94\",\"git_blob\":\"b5ef7e493345401a47a77b774b2dbf7ed9b340d9\"},\"Root_adoption\":{\"bytes\":19510,\"sha256\":\"6bf03ea6aa14606726f8c280feaf9bf73408a9ecf7833cf64aa1f37be402fefe\",\"git_blob\":\"ea1740b1a54e353dfa769c006948e8e2268035ed\"},\"original_creation_custody\":{\"bytes\":98703,\"sha256\":\"83dbd94bdc729c467df62d88d0a56c59cc05a3bcc48bd3d375f091c03221ad0d\",\"git_blob\":\"5898ecd154bfc202433b45cd24bb00e3e78948cb\"},\"original_raw_admission\":{\"bytes\":3989,\"sha256\":\"5174da959f9a2b37f95ad660d1d7a5355a01ad44283dd1e8bf35ef06f0ac7118\",\"git_blob\":\"7e5a9e4a333b7d93431bdca2a4fa450761c41b61\"},\"transport_receipt\":{\"bytes\":4900,\"sha256\":\"f83df6be189305250a8fbb2286f94761d3dd908c437d7b119d15c55a28428670\",\"git_blob\":\"f4058e408499adfbc51d67b99e2421fe25a1a762\"},\"physical_readback\":{\"bytes\":1744,\"sha256\":\"ac5c4a4bde80a09e360cc2763871b84d67bf784b0ed7b984f0a98edc2056319f\",\"git_blob\":\"a5ab246f861886c7b6317d18eea5b180ac1ec78c\"},\"materialization\":{\"bytes\":1803,\"sha256\":\"0d9e588473b5a25d5e6d3624b7b8e0cc1fd468fb3d8f314624e4dad87f4a25b1\",\"git_blob\":\"b4969ae94cc40ede100f1a421c7c4db7a013cb49\"},\"original_source_invocations\":1,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}}")

D434_COPY_POLICY_PIN = json.loads("{\"bytes\":25731,\"sha256\":\"83067f209d34b4456d2277f99a06cc7e69c009eb2b565cadc9ec225171eeac25\",\"git_blob\":\"a051811d3fda2716ed51a16ae6607a7edb166637\"}")

D434_COPY_POLICY = json.loads("{\"schema\":\"P196_H10_D434_ORIGINAL_FULL_PASS_COPY_POLICY_V1\",\"status\":\"PINNED_ORIGINAL_ACCEPTANCE_AND_PHYSICAL_COPY_ONLY\",\"repository\":\"taco-jpg/p196-algorithm\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\",\"source\":{\"bytes\":15368,\"sha256\":\"decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f\",\"git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\"},\"object\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"},\"imports\":[\"P196.OriginalForwardImage.TransducerLists\",\"P196.Original196ModElevenHistoryDomain\"],\"pins\":{\"source\":{\"bytes\":15368,\"sha256\":\"decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f\",\"git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\"},\"original_manifest\":{\"bytes\":234753,\"sha256\":\"5768c520aa2fbceb1b233fe142edc2f6acb6356d9ca9025cb24797bc4647e3ba\",\"git_blob\":\"7d514e5fed8df6ae8ca1f619c28e2ede4f4a44d4\"},\"original_providers\":{\"bytes\":284296,\"sha256\":\"05a0b0757af683a60066236898a0a1d6fe5a6ad7620979ddf85947e99c0b4976\",\"git_blob\":\"267fc925006e9ad2819043c9078108c32990ec0a\"},\"original_source_catalog\":{\"bytes\":119693,\"sha256\":\"7db8108a2fe6f3edab830fcac33e1ae979d2ab63304b4fa800df118729a19a4a\",\"git_blob\":\"8405e7ece23e494a3e931cc790be63e6dcdb2ff5\"},\"original_controller\":{\"bytes\":428042,\"sha256\":\"ec65dcbb5a574e544adc8ff06f5b78fd9fec59b21ae29e3d881d614a0097ad44\",\"git_blob\":\"cf154f206dcb944646d6cea302986f4149f9110d\"},\"receipt\":{\"bytes\":61581,\"sha256\":\"0d6669a2da496f83c8481369b920e313473d1a74f77af63cda5041663c8cbd94\",\"git_blob\":\"b5ef7e493345401a47a77b774b2dbf7ed9b340d9\"},\"Root_adoption\":{\"bytes\":19510,\"sha256\":\"6bf03ea6aa14606726f8c280feaf9bf73408a9ecf7833cf64aa1f37be402fefe\",\"git_blob\":\"ea1740b1a54e353dfa769c006948e8e2268035ed\"},\"terminal_summary\":{\"bytes\":122097,\"sha256\":\"7312396ed09e8af756ca298842748c02d49dd175753a9b6615862fea569d4923\",\"git_blob\":\"d0b29591e29e9cd367f563257992045eb14d5989\"},\"creation\":{\"bytes\":98703,\"sha256\":\"83dbd94bdc729c467df62d88d0a56c59cc05a3bcc48bd3d375f091c03221ad0d\",\"git_blob\":\"5898ecd154bfc202433b45cd24bb00e3e78948cb\"},\"raw_admission\":{\"bytes\":3989,\"sha256\":\"5174da959f9a2b37f95ad660d1d7a5355a01ad44283dd1e8bf35ef06f0ac7118\",\"git_blob\":\"7e5a9e4a333b7d93431bdca2a4fa450761c41b61\"},\"transport\":{\"bytes\":4900,\"sha256\":\"f83df6be189305250a8fbb2286f94761d3dd908c437d7b119d15c55a28428670\",\"git_blob\":\"f4058e408499adfbc51d67b99e2421fe25a1a762\"},\"physical\":{\"bytes\":1744,\"sha256\":\"ac5c4a4bde80a09e360cc2763871b84d67bf784b0ed7b984f0a98edc2056319f\",\"git_blob\":\"a5ab246f861886c7b6317d18eea5b180ac1ec78c\"},\"materialization\":{\"bytes\":1803,\"sha256\":\"0d9e588473b5a25d5e6d3624b7b8e0cc1fd468fb3d8f314624e4dad87f4a25b1\",\"git_blob\":\"b4969ae94cc40ede100f1a421c7c4db7a013cb49\"}},\"required_input_names\":[\"source\",\"original_manifest\",\"original_providers\",\"original_source_catalog\",\"original_controller\",\"receipt\",\"Root_adoption\",\"terminal_summary\",\"creation\",\"raw_admission\",\"transport\",\"physical\",\"materialization\"],\"original\":{\"run_id\":53220103949,\"run_id_string\":\"53220103949\",\"attempt\":1,\"job_id\":164808419417,\"head\":\"cb4451a4a94a03f4e0471892559d4cd751ea2856\",\"source_catalog_index\":0,\"target_index\":1,\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"source_entries\":1,\"creation_commit\":\"c70f294a01ccd6b0a75be20d50d107e86c70a3d4\",\"absence_head\":\"6971f0b52a66f8213b24760bface82fab74b9c08\",\"binding_identity\":{\"bytes\":12280,\"sha256\":\"50849f751d9614192358a5b0f130d422828210c383e4da60ea567bf2935230cb\",\"git_blob\":\"564f6a19ebfa2341c6248cfc10f63dda99654375\"},\"binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53220103949\",\"run_attempt\":1,\"head\":\"cb4451a4a94a03f4e0471892559d4cd751ea2856\",\"workflow_id\":477255561,\"workflow_path\":\".github/workflows/original196-causal-repair-three-continuations-four-source-current12-ledger-repair01-artifact-only.yml\",\"job_id\":164808419417,\"job_name\":\"Original196 causal repair three continuations current12 ledger repair01 artifact-only\",\"owner_anchor\":8211901373,\"claim_marker\":\"ORIGINAL196_CAUSAL_REPAIR_THREE_CONTINUATIONS_FOUR_SOURCE_CURRENT12_LEDGER_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED\",\"manifest\":{\"bytes\":234753,\"sha256\":\"5768c520aa2fbceb1b233fe142edc2f6acb6356d9ca9025cb24797bc4647e3ba\",\"git_blob\":\"7d514e5fed8df6ae8ca1f619c28e2ede4f4a44d4\"},\"controller\":{\"bytes\":428042,\"sha256\":\"ec65dcbb5a574e544adc8ff06f5b78fd9fec59b21ae29e3d881d614a0097ad44\",\"git_blob\":\"cf154f206dcb944646d6cea302986f4149f9110d\"},\"source_catalog\":{\"bytes\":119693,\"sha256\":\"7db8108a2fe6f3edab830fcac33e1ae979d2ab63304b4fa800df118729a19a4a\",\"git_blob\":\"8405e7ece23e494a3e931cc790be63e6dcdb2ff5\"},\"provider_catalog\":{\"bytes\":284296,\"sha256\":\"05a0b0757af683a60066236898a0a1d6fe5a6ad7620979ddf85947e99c0b4976\",\"git_blob\":\"267fc925006e9ad2819043c9078108c32990ec0a\"},\"module\":\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\",\"source\":{\"bytes\":15368,\"sha256\":\"decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f\",\"git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\"},\"ordered_audits\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.original_predecessor_mem\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_predecessor_list\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_predecessor_list\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_original_predecessor\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_original_predecessor\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_grandparent_no_valid_parent\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_third_image\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_has_valid_two_step_history\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.actual_has_valid_third_history\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_has_bad_word\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_closed\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_original_closed\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.canonical_after_eight\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_original_closed\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_literal_all_times\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_history_domain\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.literal196_alias_ne_all_times\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Original196 causal three-predecessor alias separation with exact all-width inverse coverage and original transition semantics; no global safety or CountEscape conclusion.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18433930800,\"initial_context_artifact\":18432094861,\"direct_project_dependency_plan\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalForwardImage.TransducerLists\",\"source\":{\"git_blob\":\"7943a1ed61ec544abbcfd7c6c8d3f7c9934bb51e\",\"bytes\":11120,\"sha256\":\"dec0e3260222c99bc96ca742eee3f62c0c57d7f07e3de283c3a8f982a03adea3\"},\"object\":{\"bytes\":470864,\"git_blob\":\"f764590cf6e6ce840c620a326e0f0ebc9ef6aa7c\",\"sha256\":\"b5952dc7720e29a897ace5fa6ff14ebe9912c938fafed1e9dcf4c4d371459d10\"}},{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.Original196ModElevenHistoryDomain\",\"source\":{\"bytes\":3436,\"sha256\":\"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2\",\"git_blob\":\"9a24550d2de2a7721d012966a395d3d244a88d6b\"},\"object\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"}}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"4352d49a986003e9fe1dab52714233109faf099a\",\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\"cec139129bd249c277312632f7dc9a6589dd71ab\",\"0bbb3d636457794a2c78b871bd5b1232e62509af\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d4345497be977509ee01f9f9fad20ac249d169c5.json\"},\"admission_begin\":\"<!-- FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->\",\"admission_end\":\"<!-- /FFBA_ROOT_CAUSAL12_LEDGER_REPAIR01_FIRST_ENTRY_ADMISSIONS_V1 -->\",\"admission\":{\"schema\":\"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1\",\"repository\":\"taco-jpg/p196-algorithm\",\"run_id\":\"53220103949\",\"run_attempt\":1,\"head\":\"cb4451a4a94a03f4e0471892559d4cd751ea2856\",\"manifest\":{\"bytes\":234753,\"sha256\":\"5768c520aa2fbceb1b233fe142edc2f6acb6356d9ca9025cb24797bc4647e3ba\",\"git_blob\":\"7d514e5fed8df6ae8ca1f619c28e2ede4f4a44d4\"},\"zero_entry_adoption\":{\"bytes\":4205,\"sha256\":\"1e1724904b1f3e456f33a463bbf28168c0da20a5f2c70aa27aff2865157e5fd2\",\"git_blob\":\"61ba9a16afd4398b8c81e01d04eb78064acfde63\"},\"entries\":[{\"source_git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d4345497be977509ee01f9f9fad20ac249d169c5.json\",\"content_identity\":{\"bytes\":12280,\"sha256\":\"50849f751d9614192358a5b0f130d422828210c383e4da60ea567bf2935230cb\",\"git_blob\":\"564f6a19ebfa2341c6248cfc10f63dda99654375\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"c70f294a01ccd6b0a75be20d50d107e86c70a3d4\"}},{\"source_git_blob\":\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb.json\",\"content_identity\":{\"bytes\":19482,\"sha256\":\"46c57ffe73ab472ae647de882d0ebf5bf5314a50e14ef6ad2b1b8d4df28da322\",\"git_blob\":\"98911e694fac786f84dfdbb6757de59c10ba0f96\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"e9423acc6366701b36e3a00a01bd4154d341dd06\"}},{\"source_git_blob\":\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/936e2df6389e74e4d020f2faee2bf9aea77d8f0f.json\",\"content_identity\":{\"bytes\":18419,\"sha256\":\"b6c43b5e79206ae9c600685755edbf39c3ca81accffadf3602bca190991aa964\",\"git_blob\":\"477ddcbdb401130e27330ceac56eb96f58a33c6a\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"cf3e26a57d4c08a79688f98c57c873e99133e30b\"}},{\"source_git_blob\":\"9db953ecf6fdbe4ab107beeda095cc908102065d\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/9db953ecf6fdbe4ab107beeda095cc908102065d.json\",\"content_identity\":{\"bytes\":16958,\"sha256\":\"22fbe441fabf2f2520cb4a90fb922139a7f799e40e552c6228fb76e305fa5362\",\"git_blob\":\"ae55b001c2a6e3805184398dd5dfc62c2803e507\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"ae285bbee256336d2124272d0b42b389349b5145\"}}]},\"ordered_audits\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.original_predecessor_mem\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_predecessor_list\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_predecessor_list\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_original_predecessor\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_parent_original_predecessor\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_grandparent_no_valid_parent\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_third_image\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_has_valid_two_step_history\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.actual_has_valid_third_history\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_has_bad_word\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_closed\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.third_image_original_closed\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.canonical_after_eight\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_original_closed\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.history_domain_literal_all_times\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.alias_not_history_domain\",\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion.literal196_alias_ne_all_times\"],\"runtime\":{\"standard_object_count\":1471,\"standard_catalog\":{\"bytes\":260922,\"git_blob\":\"c61513526f4dbc8d56dbc2e006df20a49d046dfc\",\"sha256\":\"1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2\"},\"lean_sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\",\"checker_identity\":{\"bytes\":154840392,\"sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"git_blob\":\"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d\"},\"status\":\"EXACT\"},\"probe_artifact\":18433930800,\"initial_context_artifact\":18432094861,\"terminal_status_vector\":[\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"UNENTERED_BLOCKED\",\"UNENTERED_BLOCKED\"],\"terminal_invocations\":[1,1,0,0],\"original_provider_count\":12,\"accepted_context_after_d434\":13},\"physical\":{\"payload_commit\":\"750b11dd626584b94986b1115ee8f9363e7b3b35\",\"payload_path\":\"research/checkpoints/original196-causal-third-mod11-d434-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenAliasExclusion.olean\",\"carrier_kind\":\"RAW_GIT\",\"transport_run\":53222079680,\"transport_job\":164814897843,\"transport_head\":\"b86925818b17fe09a8c5c2d0f202ac0729c3cae0\"},\"current_scope\":{\"copied_providers\":13,\"appended_provider_count\":1,\"selected_sources\":[\"4bc0ed5e9cd28ce8f1eda68126aa948730d789e1\"],\"selected_edges\":[],\"accepted_provider_compiles\":0,\"accepted_provider_replays\":0,\"no_original_endpoint_read\":true,\"raw_object_only\":true},\"qualification\":\"The original target receipt, creation custody, eight-field historical cohort admission, terminal summary, Root adoption, transport and physical materialization are separately pinned. Historical source_invocations=0 is the pre-Popen entry record; actual terminal invocations=1 is preserved. No downstream held source is selected or re-authorized.\"}")

PART01_COPY_POLICY_PIN = json.loads("{\"bytes\":15628,\"sha256\":\"e941fd6783e3540fce69f7dec0e0ec6fbfde3788c3200c09276d39ed0dff4b49\",\"git_blob\":\"31ef963012c25b18cb2798390b9379bb2eaf2ae3\"}")

PART01_COPY_POLICY = json.loads("{\"schema\":\"B537_H10_PART01_ACTUAL_PASS_RAW_COPY_POLICY_V1\",\"status\":\"ACTUAL_PART01_FULL_PASS_AND_PHYSICAL_RAW_COPY_ONLY\",\"provider\":{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\",\"source\":{\"bytes\":23731,\"sha256\":\"987aff4272e42cea4413dada17a4793b5baa073d42802fe6938ee5d8293ec845\",\"git_blob\":\"039d278a466d6a2187e24bd19e49291d6eb5d022\"},\"object\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"root_adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_run\":\"53251953940\",\"original_job\":164911037124,\"original_head\":\"99a2a54baeb27bbf9f7f30f06142b7ec0b9da615\",\"original_target_index\":1,\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.inverseRows\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre39\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivors8\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre_lengths\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_19\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_20\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_21\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_22\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_23\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_24\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_25\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_26\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_27\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_28\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_29\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_30\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_31\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_32\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_33\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_34\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_35\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_36\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_37\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_38\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_19\"],\"imported_full_type_driver\":{\"bytes\":18230,\"sha256\":\"762e9b7d3155fc21efa11b628bb15bd2aa6a8ff745ab5ad9125060bd2cb90250\",\"git_blob\":\"63168e77aabcd7f8e06496736d3c32b042c404f9\"},\"original_manifest\":{\"bytes\":99346,\"sha256\":\"6fadc917b9e9946b16d3087034f8f6f6f6df03c3e5ff961545c07d87bb712aa8\",\"git_blob\":\"d072f7165a6cdd42d908efbb73d6cd96b8e0718b\"},\"original_source_catalog\":{\"bytes\":277427,\"sha256\":\"3a6ff8e92f5cebc3bcfda85c075a5d825a358fbf4436b9c627eec376f94b59da\",\"git_blob\":\"962c70005d9ef69ac1594f3299343a756b3e1b22\"},\"original_provider_catalog\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"original_creation_custody\":{\"bytes\":91449,\"sha256\":\"181dbf7492ed1efaff5b9e3d7de7fd84a053dabd1d50a494fcd365319202afcc\",\"git_blob\":\"3b0a4a5feb9f3db7a81a050cbc09411c8fc1b115\"},\"original_actual_authority\":{\"bytes\":278523,\"sha256\":\"f374fd39216c9c4a6d7a9514e72e35bfe6e463537734dde5e30f75de067cfe56\",\"git_blob\":\"6403fcd701e4acca6df9dd449acf04c71ee1815d\"},\"original_summary\":{\"bytes\":72162,\"sha256\":\"a32bd12c67b83e3f4955131b47d13349f2ff0fdd5a0d39030f0b5fd0693990a0\",\"git_blob\":\"f097bb839993ddece5c4d97677033351987bf2ff\"},\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4864,\"sha256\":\"a59f73bd2d5c3029d974d73fa424c6e1f07b9c1606ccee5c614a2e49333daf6c\",\"git_blob\":\"ccb0fc9e634cf8f7304c8d6a4dca86b443cec33b\"},\"physical_readback\":{\"bytes\":999484,\"sha256\":\"7b6a8ab4359c11e44c011a90448d078e3089a61367c356e670c6f5206dc62aa4\",\"git_blob\":\"88368b0e444c1af9dc083f353119cc2462ea917d\"},\"materialization\":{\"bytes\":9070,\"sha256\":\"d5185a298188080b74973b5d336d87c1043a7e44d8b58e7a02a64f6641e77d4b\",\"git_blob\":\"34d39642a0e51b191e54ac31257c482e992a81c7\"},\"physical_path\":\"research/checkpoints/original196-h10-part01-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart01.olean\",\"physical_commit\":\"80abb7663798448a371d9873016163e4f93377f9\",\"original_transport_manifest\":{\"bytes\":2936,\"sha256\":\"e3582f060e37aa5ccad9de3e7aab80107e15cc550dd83fcc9dc0c0c5a9d71ea9\",\"git_blob\":\"2da9eaed4ab9295161e3df09f5be00e206f37152\"}},\"original_zero_evidence_policy\":{\"bytes\":21284,\"sha256\":\"37e3d059a398a9863066980bca2896f93d94f042ca402cd23b0db31e9c924c71\",\"git_blob\":\"c376a6d92b3916540e599564180624226651c839\"},\"pins\":{\"original_controller\":{\"bytes\":400100,\"sha256\":\"661c8486347a3b3b09aa64f2641fe806069c6d562819f350ec2e35d51a2feea9\",\"git_blob\":\"4a201d84803b778b311fe0df7c98177d94a53395\"},\"original_manifest\":{\"bytes\":99346,\"sha256\":\"6fadc917b9e9946b16d3087034f8f6f6f6df03c3e5ff961545c07d87bb712aa8\",\"git_blob\":\"d072f7165a6cdd42d908efbb73d6cd96b8e0718b\"},\"original_source_catalog\":{\"bytes\":277427,\"sha256\":\"3a6ff8e92f5cebc3bcfda85c075a5d825a358fbf4436b9c627eec376f94b59da\",\"git_blob\":\"962c70005d9ef69ac1594f3299343a756b3e1b22\"},\"original_provider_catalog\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"terminal_summary\":{\"bytes\":72162,\"sha256\":\"a32bd12c67b83e3f4955131b47d13349f2ff0fdd5a0d39030f0b5fd0693990a0\",\"git_blob\":\"f097bb839993ddece5c4d97677033351987bf2ff\"},\"adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_actual_authority\":{\"bytes\":278523,\"sha256\":\"f374fd39216c9c4a6d7a9514e72e35bfe6e463537734dde5e30f75de067cfe56\",\"git_blob\":\"6403fcd701e4acca6df9dd449acf04c71ee1815d\"},\"original_creation_custody_1\":{\"bytes\":91449,\"sha256\":\"181dbf7492ed1efaff5b9e3d7de7fd84a053dabd1d50a494fcd365319202afcc\",\"git_blob\":\"3b0a4a5feb9f3db7a81a050cbc09411c8fc1b115\"},\"original_creation_custody_2\":{\"bytes\":91911,\"sha256\":\"8c59dfe9a4b11e1e64b18f1974913a94d558b7976bd1576d4b38e8fe0924a94e\",\"git_blob\":\"c782231077a1fe401a315238f94e4c278b68be37\"},\"original_creation_custody_3\":{\"bytes\":91911,\"sha256\":\"5d83f9c8eaad145723d9f92a1653e94da85d8eba9b40908e1fb8392eca74437c\",\"git_blob\":\"774690082c5b40d4693d09bbd4a745ba003d473c\"},\"original_binding_3\":{\"bytes\":11205,\"sha256\":\"ae48b1d6a555dfadf9d8e406104a2e62db59504a106d0618a989620fe88037d6\",\"git_blob\":\"b9949cfa1bec192bdc562b115ad0258e419ae7a5\"},\"original_raw_admission\":{\"bytes\":2955,\"sha256\":\"12f923056f11d3a113053816f2829a5d35a6bc05d1bc37a53df03ab174904d77\",\"git_blob\":\"dbc5650d27a8717a374072dcf60f32f988498b9f\"},\"original_admission_parsed\":{\"bytes\":2827,\"sha256\":\"1d5cb29b5e03dc3ce1cd07025baaca3a6f2689b6b61c64b5dc8c056a133a0a57\",\"git_blob\":\"538a1ded7fdc52c1ef020c89b9078ce8f22dbea5\"},\"original_parent_receipt\":{\"bytes\":75907,\"sha256\":\"780be755aa10bcd9a3e83bdfbfd46c5a093fe464bf3f3bf969f6f47416ad6f4a\",\"git_blob\":\"519bc70c6cfec919c8cf120973266e265c84f238\"},\"accepted_part01_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"parent_repair_delta\":{\"bytes\":1656,\"sha256\":\"e8b02192904574a15087a4c9c4e3e7aad11608395b2137305d018bd5118f2d82\",\"git_blob\":\"d4831e0d1787e315b5bbe38bee279a7c98c942a6\"},\"transport_receipt\":{\"bytes\":4864,\"sha256\":\"a59f73bd2d5c3029d974d73fa424c6e1f07b9c1606ccee5c614a2e49333daf6c\",\"git_blob\":\"ccb0fc9e634cf8f7304c8d6a4dca86b443cec33b\"},\"reconstruction\":{\"bytes\":9070,\"sha256\":\"d5185a298188080b74973b5d336d87c1043a7e44d8b58e7a02a64f6641e77d4b\",\"git_blob\":\"34d39642a0e51b191e54ac31257c482e992a81c7\"},\"physical_readback\":{\"bytes\":999484,\"sha256\":\"7b6a8ab4359c11e44c011a90448d078e3089a61367c356e670c6f5206dc62aa4\",\"git_blob\":\"88368b0e444c1af9dc083f353119cc2462ea917d\"},\"transport_manifest\":{\"bytes\":2936,\"sha256\":\"e3582f060e37aa5ccad9de3e7aab80107e15cc550dd83fcc9dc0c0c5a9d71ea9\",\"git_blob\":\"2da9eaed4ab9295161e3df09f5be00e206f37152\"}},\"native_runtime\":{\"standard_object_count\":1471,\"standard_catalog\":{\"bytes\":260922,\"git_blob\":\"c61513526f4dbc8d56dbc2e006df20a49d046dfc\",\"sha256\":\"1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2\"},\"lean_sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\",\"checker_identity\":{\"bytes\":154840392,\"sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"git_blob\":\"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d\"},\"status\":\"EXACT\"},\"transport_run\":{\"receipt\":\"ccb0fc9e634cf8f7304c8d6a4dca86b443cec33b\",\"reconstruction\":\"34d39642a0e51b191e54ac31257c482e992a81c7\",\"physical\":\"88368b0e444c1af9dc083f353119cc2462ea917d\",\"run\":\"53256679654\",\"job\":164926072705,\"head\":\"40ee83190f8adbf83d3807c032983d5a6f27c1e1\",\"payload_main\":\"80abb7663798448a371d9873016163e4f93377f9\",\"physical_main\":\"ff0eb4ff4d7881ddeb9965537f3efd5a4b2917de\",\"path\":\"research/checkpoints/original196-h10-part01-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart01.olean\"},\"original_qualified_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"Root_adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"strict_empty_axiom_report_count\":0,\"imported_complete_type_assertions\":63,\"proof_credit\":\"Original per-module PASS only; no accepted-source rebuild, official replay, imported audit or original endpoint read is authorized.\"}")

PART01_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\",\"source\":{\"bytes\":23731,\"sha256\":\"987aff4272e42cea4413dada17a4793b5baa073d42802fe6938ee5d8293ec845\",\"git_blob\":\"039d278a466d6a2187e24bd19e49291d6eb5d022\"},\"object\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"root_adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_run\":\"53251953940\",\"original_job\":164911037124,\"original_head\":\"99a2a54baeb27bbf9f7f30f06142b7ec0b9da615\",\"original_target_index\":1,\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.inverseRows\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre39\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivors8\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre_lengths\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_19\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_20\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_21\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_22\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_23\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_24\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_25\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_26\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_27\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_28\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_29\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_30\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_31\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_32\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_33\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_34\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_35\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_36\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_37\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_38\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_19\"],\"imported_full_type_driver\":{\"bytes\":18230,\"sha256\":\"762e9b7d3155fc21efa11b628bb15bd2aa6a8ff745ab5ad9125060bd2cb90250\",\"git_blob\":\"63168e77aabcd7f8e06496736d3c32b042c404f9\"},\"original_manifest\":{\"bytes\":99346,\"sha256\":\"6fadc917b9e9946b16d3087034f8f6f6f6df03c3e5ff961545c07d87bb712aa8\",\"git_blob\":\"d072f7165a6cdd42d908efbb73d6cd96b8e0718b\"},\"original_source_catalog\":{\"bytes\":277427,\"sha256\":\"3a6ff8e92f5cebc3bcfda85c075a5d825a358fbf4436b9c627eec376f94b59da\",\"git_blob\":\"962c70005d9ef69ac1594f3299343a756b3e1b22\"},\"original_provider_catalog\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"original_creation_custody\":{\"bytes\":91449,\"sha256\":\"181dbf7492ed1efaff5b9e3d7de7fd84a053dabd1d50a494fcd365319202afcc\",\"git_blob\":\"3b0a4a5feb9f3db7a81a050cbc09411c8fc1b115\"},\"original_actual_authority\":{\"bytes\":278523,\"sha256\":\"f374fd39216c9c4a6d7a9514e72e35bfe6e463537734dde5e30f75de067cfe56\",\"git_blob\":\"6403fcd701e4acca6df9dd449acf04c71ee1815d\"},\"original_summary\":{\"bytes\":72162,\"sha256\":\"a32bd12c67b83e3f4955131b47d13349f2ff0fdd5a0d39030f0b5fd0693990a0\",\"git_blob\":\"f097bb839993ddece5c4d97677033351987bf2ff\"},\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4864,\"sha256\":\"a59f73bd2d5c3029d974d73fa424c6e1f07b9c1606ccee5c614a2e49333daf6c\",\"git_blob\":\"ccb0fc9e634cf8f7304c8d6a4dca86b443cec33b\"},\"physical_readback\":{\"bytes\":999484,\"sha256\":\"7b6a8ab4359c11e44c011a90448d078e3089a61367c356e670c6f5206dc62aa4\",\"git_blob\":\"88368b0e444c1af9dc083f353119cc2462ea917d\"},\"materialization\":{\"bytes\":9070,\"sha256\":\"d5185a298188080b74973b5d336d87c1043a7e44d8b58e7a02a64f6641e77d4b\",\"git_blob\":\"34d39642a0e51b191e54ac31257c482e992a81c7\"},\"physical_path\":\"research/checkpoints/original196-h10-part01-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart01.olean\",\"physical_commit\":\"80abb7663798448a371d9873016163e4f93377f9\",\"original_transport_manifest\":{\"bytes\":2936,\"sha256\":\"e3582f060e37aa5ccad9de3e7aab80107e15cc550dd83fcc9dc0c0c5a9d71ea9\",\"git_blob\":\"2da9eaed4ab9295161e3df09f5be00e206f37152\"}}")

H10_ACCEPTED_ORIGINAL_POLICY_PIN = json.loads("{\"bytes\":21284,\"sha256\":\"37e3d059a398a9863066980bca2896f93d94f042ca402cd23b0db31e9c924c71\",\"git_blob\":\"c376a6d92b3916540e599564180624226651c839\"}")

H10_ACCEPTED_ORIGINAL_POLICY = json.loads("{\"schema\":\"B537_H10_PART03_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION_POLICY_V1\",\"status\":\"AUTHOR_PREPARED_ONE_CONTINUATION_NATIVE_PENDING\",\"original_run_id\":\"53251953940\",\"original_job_id\":164911037124,\"original_head\":\"99a2a54baeb27bbf9f7f30f06142b7ec0b9da615\",\"original_workflow_id\":477459875,\"original_workflow_path\":\".github/workflows/original196-h10-prefix-three-current13-owner-repair01-artifact-only.yml\",\"original_job_name\":\"Original196 H10 first three prefixes current13 owner repair01 artifact-only\",\"original_owner_anchor\":8297535583,\"original_claim_marker\":\"ORIGINAL196_H10_PREFIX_THREE_CURRENT13_OWNER_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED\",\"original_binding_schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"current_binding_schema\":\"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1\",\"current_admission_schema\":\"FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1\",\"continuation_entry_schema\":\"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1\",\"continuation_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"maximum_continuation_claims_per_source\":1,\"maximum_total_compiler_entries_per_source\":1,\"recursive_continuation\":false,\"old_run_retry\":false,\"old_global_file_overwrites\":false,\"global_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries\",\"continuation_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations\",\"per_native_guard_metadata_seconds\":60,\"original_probe_artifact\":18446638089,\"original_context_artifact\":18447052090,\"original_admission_accepted\":true,\"original_admission_failure\":null,\"original_admission_schema\":\"FFBA_ROOT_H10_PREFIX_THREE13_FIRST_ENTRY_ADMISSIONS_V1\",\"original_admission_begin\":\"<!-- FFBA_ROOT_H10_PREFIX_THREE13_FIRST_ENTRY_ADMISSIONS_V1 -->\",\"original_admission_end\":\"<!-- /FFBA_ROOT_H10_PREFIX_THREE13_FIRST_ENTRY_ADMISSIONS_V1 -->\",\"pins\":{\"original_controller\":{\"bytes\":400100,\"sha256\":\"661c8486347a3b3b09aa64f2641fe806069c6d562819f350ec2e35d51a2feea9\",\"git_blob\":\"4a201d84803b778b311fe0df7c98177d94a53395\"},\"original_manifest\":{\"bytes\":99346,\"sha256\":\"6fadc917b9e9946b16d3087034f8f6f6f6df03c3e5ff961545c07d87bb712aa8\",\"git_blob\":\"d072f7165a6cdd42d908efbb73d6cd96b8e0718b\"},\"original_source_catalog\":{\"bytes\":277427,\"sha256\":\"3a6ff8e92f5cebc3bcfda85c075a5d825a358fbf4436b9c627eec376f94b59da\",\"git_blob\":\"962c70005d9ef69ac1594f3299343a756b3e1b22\"},\"original_provider_catalog\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"terminal_summary\":{\"bytes\":72162,\"sha256\":\"a32bd12c67b83e3f4955131b47d13349f2ff0fdd5a0d39030f0b5fd0693990a0\",\"git_blob\":\"f097bb839993ddece5c4d97677033351987bf2ff\"},\"adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_actual_authority\":{\"bytes\":278523,\"sha256\":\"f374fd39216c9c4a6d7a9514e72e35bfe6e463537734dde5e30f75de067cfe56\",\"git_blob\":\"6403fcd701e4acca6df9dd449acf04c71ee1815d\"},\"original_creation_custody_1\":{\"bytes\":91449,\"sha256\":\"181dbf7492ed1efaff5b9e3d7de7fd84a053dabd1d50a494fcd365319202afcc\",\"git_blob\":\"3b0a4a5feb9f3db7a81a050cbc09411c8fc1b115\"},\"original_creation_custody_2\":{\"bytes\":91911,\"sha256\":\"8c59dfe9a4b11e1e64b18f1974913a94d558b7976bd1576d4b38e8fe0924a94e\",\"git_blob\":\"c782231077a1fe401a315238f94e4c278b68be37\"},\"original_creation_custody_3\":{\"bytes\":91911,\"sha256\":\"5d83f9c8eaad145723d9f92a1653e94da85d8eba9b40908e1fb8392eca74437c\",\"git_blob\":\"774690082c5b40d4693d09bbd4a745ba003d473c\"},\"original_binding_3\":{\"bytes\":11205,\"sha256\":\"ae48b1d6a555dfadf9d8e406104a2e62db59504a106d0618a989620fe88037d6\",\"git_blob\":\"b9949cfa1bec192bdc562b115ad0258e419ae7a5\"},\"original_raw_admission\":{\"bytes\":2955,\"sha256\":\"12f923056f11d3a113053816f2829a5d35a6bc05d1bc37a53df03ab174904d77\",\"git_blob\":\"dbc5650d27a8717a374072dcf60f32f988498b9f\"},\"original_admission_parsed\":{\"bytes\":2827,\"sha256\":\"1d5cb29b5e03dc3ce1cd07025baaca3a6f2689b6b61c64b5dc8c056a133a0a57\",\"git_blob\":\"538a1ded7fdc52c1ef020c89b9078ce8f22dbea5\"},\"original_parent_receipt\":{\"bytes\":75907,\"sha256\":\"780be755aa10bcd9a3e83bdfbfd46c5a093fe464bf3f3bf969f6f47416ad6f4a\",\"git_blob\":\"519bc70c6cfec919c8cf120973266e265c84f238\"},\"accepted_part01_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"parent_repair_delta\":{\"bytes\":1656,\"sha256\":\"e8b02192904574a15087a4c9c4e3e7aad11608395b2137305d018bd5118f2d82\",\"git_blob\":\"d4831e0d1787e315b5bbe38bee279a7c98c942a6\"}},\"original_entry_invariant_functions\":{\"main\":{\"start_utf8\":396388,\"end_utf8\":400052,\"identity\":{\"bytes\":3664,\"sha256\":\"50be4dcbebaa6a786ba2cb1dea7fc7ee5b3e3808b5188c49e67c8203a42f5d04\",\"git_blob\":\"d45466e0fdf32bcd3d81bcb9f0a2db9af588fd6d\"}},\"run_cohort\":{\"start_utf8\":368389,\"end_utf8\":369186,\"identity\":{\"bytes\":797,\"sha256\":\"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866\",\"git_blob\":\"2015e9d3f24a379edb6ccc87081b0f9ec7931538\"}},\"check_target\":{\"start_utf8\":359042,\"end_utf8\":366632,\"identity\":{\"bytes\":7590,\"sha256\":\"0272870c6d13d6861b98308b2c867f58a75f46823375537cb8813c8506d1a688\",\"git_blob\":\"1b1706b86ed35193f9310e093225a66cacfb5a2b\"}},\"reserve_original\":{\"start_utf8\":395410,\"end_utf8\":396388,\"identity\":{\"bytes\":978,\"sha256\":\"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480\",\"git_blob\":\"02138a52d3b0fe3939e14974d9f50235f305dc5d\"}},\"record_unentered\":{\"start_utf8\":366632,\"end_utf8\":367955,\"identity\":{\"bytes\":1323,\"sha256\":\"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948\",\"git_blob\":\"dbcba05f4ca36efc9955988a46ad30e3947e9929\"}},\"finish_unentered\":{\"start_utf8\":367955,\"end_utf8\":368389,\"identity\":{\"bytes\":434,\"sha256\":\"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b\",\"git_blob\":\"38b5e14681b1760926633283d3ded66beb532ca1\"}},\"await_root_bindings\":{\"start_utf8\":393552,\"end_utf8\":395410,\"identity\":{\"bytes\":1858,\"sha256\":\"afcee188b19215f876e942d6083a84d176ee12fbc7819fa6f2defc82fd4b77d6\",\"git_blob\":\"775ad8e8306c31d23a66060f3958860f59b6aa2d\"}}},\"source_contracts\":[{\"source\":{\"bytes\":16592,\"sha256\":\"6869a2243122031f22704b33202f6476d33f68a76055ff4b726e6f51bbcd9bb7\",\"git_blob\":\"3273045eba04b7ea1e7e235ce3a6557a102c3d0b\"},\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart03\",\"ordered_audits\":[],\"imported_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_023\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_024\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_025\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_026\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_027\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_028\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_029\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_030\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_031\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_032\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_033\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_034\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_035\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_036\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_037\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_038\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_039\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_040\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_041\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_042\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_043\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_044\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_045\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_046\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_047\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_048\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_049\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_050\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_051\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_052\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_053\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_054\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_055\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_056\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_057\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_058\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_059\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_060\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_061\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_062\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_063\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_064\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_065\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_066\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_067\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_068\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_069\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_070\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_071\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_072\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_073\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_074\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_075\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_076\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_077\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_078\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_079\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_080\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_081\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_082\"],\"imported_type_driver\":{\"bytes\":16770,\"sha256\":\"6a0c85a9173db9249b0859db47831ba5c53d03cfc00d1876fbe18801bfbba26c\",\"git_blob\":\"cf99444ad55920666ed859629d445064be18abdc\"},\"original_target_index\":3,\"current_target_index\":2,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/3273045eba04b7ea1e7e235ce3a6557a102c3d0b.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/3273045eba04b7ea1e7e235ce3a6557a102c3d0b.json\",\"original_binding_identity\":{\"bytes\":11205,\"sha256\":\"ae48b1d6a555dfadf9d8e406104a2e62db59504a106d0618a989620fe88037d6\",\"git_blob\":\"b9949cfa1bec192bdc562b115ad0258e419ae7a5\"},\"original_binding_commit\":\"4dae42f492c887505f1d77e05b760648f4645180\",\"original_summary_record\":\"targets/target003.json\",\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":25935,\"sha256\":\"848422435cb99bc077cab18553ceb3216840e9d61f330fb6df277383877a4417\",\"git_blob\":\"e146b9fe70396d1fa025f2bd88cabdded71c3ed6\"},\"target_index\":2,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"target_index\":1,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"parent_repair\":{\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"old_rejected_source\":{\"bytes\":25935,\"sha256\":\"848422435cb99bc077cab18553ceb3216840e9d61f330fb6df277383877a4417\",\"git_blob\":\"e146b9fe70396d1fa025f2bd88cabdded71c3ed6\"},\"original_failed_receipt\":{\"bytes\":75907,\"sha256\":\"780be755aa10bcd9a3e83bdfbfd46c5a093fe464bf3f3bf969f6f47416ad6f4a\",\"git_blob\":\"519bc70c6cfec919c8cf120973266e265c84f238\"},\"delta\":{\"bytes\":1656,\"sha256\":\"e8b02192904574a15087a4c9c4e3e7aad11608395b2137305d018bd5118f2d82\",\"git_blob\":\"d4831e0d1787e315b5bbe38bee279a7c98c942a6\"},\"AUTHOR\":{\"bytes\":5301,\"sha256\":\"be3135590d37bc7c7cb21cb20c73df795ac0f049d2f606dd0eeb1a1fddecdd6a\",\"git_blob\":\"142b938c15dad2d7fa3a2859f4ee1b52eb37584e\"},\"complete_API\":{\"bytes\":872034,\"sha256\":\"9bd6c127d62093cfab5f90fb3e5f51de7800a5bc3b9013f2bd15468b55b888a7\",\"git_blob\":\"728dba5f48a17fcae9962e1a652a2f4c5f2a6280\"},\"INDEX\":{\"bytes\":16068,\"sha256\":\"71a1963a351bd0d4fabed25124721b2b6a78e27b8965471eecfef5a014a36a26\",\"git_blob\":\"f0ae45085d1162a3397dad732f46fc4d1f7e3dcb\"},\"same_public_headers_imports_audits\":true,\"unchanged_imported_type_driver\":{\"bytes\":9849,\"sha256\":\"88bebab9486488212b62d7fbd5adce69c48fe91b57408803b2c15f4d5d973e6c\",\"git_blob\":\"6feac4081b56b35cf1516c34982faca00735d12f\"},\"distinct_Root_review_required_in_current_frozen_manifest\":true}}],\"current_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"current_copy_base\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"current_accepted_extension\":{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\",\"source\":{\"bytes\":23731,\"sha256\":\"987aff4272e42cea4413dada17a4793b5baa073d42802fe6938ee5d8293ec845\",\"git_blob\":\"039d278a466d6a2187e24bd19e49291d6eb5d022\"},\"object\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\"],\"qualified_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"root_adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_status\":\"ORIGINAL_FULL_PASS\",\"physical_validation_required\":true},\"current_context_count\":14,\"current_required_count\":14,\"current_unused_count\":0,\"current_donor_count\":0,\"current_same_run_edges\":[{\"consumer_index\":2,\"provider_index\":1,\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"required_status\":\"REQUIRE_FULL_PASS\"}],\"continued_target_indices\":[2],\"fresh_target_indices\":[1],\"current_paths_absence\":\"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION\",\"no_new_native_authority\":\"Preparation alone creates no source binding, continuation claim or native authority.\",\"original_terminal_statuses\":[\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"UNENTERED_BLOCKED\"],\"original_original_source_outcomes\":[{\"source\":{\"bytes\":23731,\"sha256\":\"987aff4272e42cea4413dada17a4793b5baa073d42802fe6938ee5d8293ec845\",\"git_blob\":\"039d278a466d6a2187e24bd19e49291d6eb5d022\"},\"invocations\":1,\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\"},{\"source\":{\"bytes\":25935,\"sha256\":\"848422435cb99bc077cab18553ceb3216840e9d61f330fb6df277383877a4417\",\"git_blob\":\"e146b9fe70396d1fa025f2bd88cabdded71c3ed6\"},\"invocations\":1,\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\"},{\"source\":{\"bytes\":16592,\"sha256\":\"6869a2243122031f22704b33202f6476d33f68a76055ff4b726e6f51bbcd9bb7\",\"git_blob\":\"3273045eba04b7ea1e7e235ce3a6557a102c3d0b\"},\"invocations\":0,\"status\":\"UNENTERED_BLOCKED\",\"original_entry\":null}],\"qualification\":\"Only original Part03 target3/current2 is continued, once. Original three create successes and the accepted seven-field admission remain complete. The consumed original Part02 stays excluded. Current fresh repaired Part02 must obtain same-run full compile/checker/imported-type PASS before Part03 local intent and each native stage. Original Part01 is accepted copy-only; actual physical materialization is a separate mandatory gate.\"}")

PART02_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":92756,\"sha256\":\"2d4bb35ce55f2302368bd7eb25c1faead0f480e370173e419c63d33711fbabb6\",\"git_blob\":\"e8304087bb89b31b21d83895c612c779cf2c1020\"},\"root_adoption\":{\"bytes\":16775,\"sha256\":\"4393e5395016d950e4b05c47b9faccb19a7e5401694fb65676ff4277c6dc0690\",\"git_blob\":\"c9471d4215302b48b17027130192760c2092e1f8\"},\"original_run\":\"53261967487\",\"original_job\":164942825737,\"original_head\":\"e96851ddb4226b8eac6f911dfb5a90324e5f6d70\",\"original_target_index\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_mem\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivor_has_third_history\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_domain_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.literal196_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.canonical_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.mod_eleven_ready_step\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.validPredecessors\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.valid_predecessors_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenHistory\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.historyCheck\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_check_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_ready\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_original_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_supplies_third\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_false_from_parent_cover\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_true_from_parent\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_000\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_001\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_002\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_003\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_004\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_005\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_006\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_007\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_008\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_009\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_010\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_011\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_012\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_013\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_014\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_015\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_016\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_017\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_018\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_019\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_020\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_021\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_022\"],\"imported_full_type_driver\":{\"bytes\":9849,\"sha256\":\"88bebab9486488212b62d7fbd5adce69c48fe91b57408803b2c15f4d5d973e6c\",\"git_blob\":\"6feac4081b56b35cf1516c34982faca00735d12f\"},\"original_manifest\":{\"bytes\":109233,\"sha256\":\"c9f22f7dd4016e581cf8b25f86e160848f7284cfd2686ea5929e08ce674ffb5a\",\"git_blob\":\"317da2d8fce9dae1532618722de7e8a65e080021\"},\"original_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"original_provider_catalog\":{\"bytes\":301209,\"sha256\":\"085b26072787c4cb109c848de94a108339cf9af265ce2ee26ca6341099886c57\",\"git_blob\":\"7aa498c7a137951ce42c31d7767a410d869227d6\"},\"original_actual_authority\":{\"bytes\":1547575,\"sha256\":\"52fb61e32b1997d0b03509cdbb15adebdaec78a1f1595c5ef8fb63bc93c91bac\",\"git_blob\":\"53dcac1b0b298a96fe8bc8774b7c949c26916075\"},\"original_summary\":{\"bytes\":117474,\"sha256\":\"4f5f83abf6d28de2e5a6095cbbc4fe7b47ffc395cd0073aa8837202966570762\",\"git_blob\":\"1981fd8f99eeb817c337c8d61faf3d7aa7f6d8e7\"},\"original_binding\":{\"bytes\":11232,\"sha256\":\"fa69dcca922990f633c12e1f7efd829ee9ea235101952996f8d65e292904b06a\",\"git_blob\":\"2db7133c1ac338b10f9df5358169fe4719d06edc\"},\"original_binding_commit\":\"4bd78f5bd22cb3e182b5cd11d241adfc625b566c\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4875,\"sha256\":\"7a2001a0cd78ad669d189f3a4fb483106061cb94a1a115b3dc9135e628ecad43\",\"git_blob\":\"d405c624e3f96e3752354b365926aea38df816e1\"},\"physical_readback\":{\"bytes\":760577,\"sha256\":\"5655b769f41890b4da3f9db5c0c78e51130e7bab149752ffadd9c1352a765ea5\",\"git_blob\":\"3e9f08cb856f04ffd6683c213331af2697ec3a9e\"},\"materialization\":{\"bytes\":6697,\"sha256\":\"d3913d84db5bcfea5ea43e219d1cadb92a401afaa3668e20772eb0182be617f1\",\"git_blob\":\"46f66f07d8d4e330e0ca7da6c622b0ef6779f7f5\"},\"physical_path\":\"research/checkpoints/original196-h10-part02-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart02.olean\",\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"original_transport_manifest\":{\"bytes\":2941,\"sha256\":\"208374292616a0701a16c87bb6056b6673adb90f95a6bde9c52f3db2b54d4e45\",\"git_blob\":\"1ec0bcf4428d40730bafa92efa98691f892d243d\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}")

H10_CURRENT14_COPY_POLICY_PIN = json.loads("{\"bytes\":22988,\"sha256\":\"748eb922a2d6acd54754503a6a22e937988de0267209743d27cdffc31cf4ffa5\",\"git_blob\":\"1d2bec0d44994637715a0cb245c7e2a805f2fc0b\"}")

H10_CURRENT14_COPY_POLICY = json.loads("{\"schema\":\"P196_H10_PART02_PART03_ORIGINAL_PASS_AND_RAW_COPY_POLICY_V1\",\"status\":\"BOTH_ACTUAL_FULL_PASS_AND_PHYSICAL_RAW_COPY\",\"repository\":\"taco-jpg/p196-algorithm\",\"run_id\":\"53261967487\",\"job_id\":164942825737,\"head\":\"e96851ddb4226b8eac6f911dfb5a90324e5f6d70\",\"workflow_id\":477522409,\"workflow_path\":\".github/workflows/original196-h10-part02-repair-part03-continuation-current14-artifact-only.yml\",\"job_name\":\"Original196 H10 repaired Part02 and held Part03 current14 artifact-only\",\"owner_anchor\":8297535583,\"claim_marker\":\"ORIGINAL196_H10_PART02_REPAIR_PART03_CONTINUATION_CURRENT14_HOSTED_RESERVED\",\"pins\":{\"original_controller\":{\"bytes\":452140,\"sha256\":\"58b0aa9d46621d5baadc98aecf49e67d5e336a7feff1ead40987b8de140b2ac6\",\"git_blob\":\"fdb5b092d6a106cef24d6a5c1977fb5a77812413\"},\"original_manifest\":{\"bytes\":109233,\"sha256\":\"c9f22f7dd4016e581cf8b25f86e160848f7284cfd2686ea5929e08ce674ffb5a\",\"git_blob\":\"317da2d8fce9dae1532618722de7e8a65e080021\"},\"original_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"original_provider_catalog\":{\"bytes\":301209,\"sha256\":\"085b26072787c4cb109c848de94a108339cf9af265ce2ee26ca6341099886c57\",\"git_blob\":\"7aa498c7a137951ce42c31d7767a410d869227d6\"},\"original_actual_authority\":{\"bytes\":1547575,\"sha256\":\"52fb61e32b1997d0b03509cdbb15adebdaec78a1f1595c5ef8fb63bc93c91bac\",\"git_blob\":\"53dcac1b0b298a96fe8bc8774b7c949c26916075\"},\"terminal_summary\":{\"bytes\":117474,\"sha256\":\"4f5f83abf6d28de2e5a6095cbbc4fe7b47ffc395cd0073aa8837202966570762\",\"git_blob\":\"1981fd8f99eeb817c337c8d61faf3d7aa7f6d8e7\"},\"Root_adoption\":{\"bytes\":16775,\"sha256\":\"4393e5395016d950e4b05c47b9faccb19a7e5401694fb65676ff4277c6dc0690\",\"git_blob\":\"c9471d4215302b48b17027130192760c2092e1f8\"},\"part02_receipt\":{\"bytes\":92756,\"sha256\":\"2d4bb35ce55f2302368bd7eb25c1faead0f480e370173e419c63d33711fbabb6\",\"git_blob\":\"e8304087bb89b31b21d83895c612c779cf2c1020\"},\"part03_receipt\":{\"bytes\":151415,\"sha256\":\"8ff1bef601e2b2f1eae32e10e6cf57a66decf6db749ad535081263c339dfb2c4\",\"git_blob\":\"00f4c809631fd3dad4af6bd85d2c0a7122968ca4\"}},\"providers\":[{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":92756,\"sha256\":\"2d4bb35ce55f2302368bd7eb25c1faead0f480e370173e419c63d33711fbabb6\",\"git_blob\":\"e8304087bb89b31b21d83895c612c779cf2c1020\"},\"root_adoption\":{\"bytes\":16775,\"sha256\":\"4393e5395016d950e4b05c47b9faccb19a7e5401694fb65676ff4277c6dc0690\",\"git_blob\":\"c9471d4215302b48b17027130192760c2092e1f8\"},\"original_run\":\"53261967487\",\"original_job\":164942825737,\"original_head\":\"e96851ddb4226b8eac6f911dfb5a90324e5f6d70\",\"original_target_index\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_mem\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivor_has_third_history\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_domain_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.literal196_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.canonical_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.mod_eleven_ready_step\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.validPredecessors\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.valid_predecessors_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenHistory\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.historyCheck\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_check_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_ready\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_original_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_supplies_third\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_false_from_parent_cover\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_true_from_parent\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_000\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_001\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_002\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_003\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_004\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_005\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_006\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_007\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_008\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_009\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_010\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_011\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_012\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_013\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_014\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_015\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_016\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_017\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_018\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_019\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_020\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_021\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_022\"],\"imported_full_type_driver\":{\"bytes\":9849,\"sha256\":\"88bebab9486488212b62d7fbd5adce69c48fe91b57408803b2c15f4d5d973e6c\",\"git_blob\":\"6feac4081b56b35cf1516c34982faca00735d12f\"},\"original_manifest\":{\"bytes\":109233,\"sha256\":\"c9f22f7dd4016e581cf8b25f86e160848f7284cfd2686ea5929e08ce674ffb5a\",\"git_blob\":\"317da2d8fce9dae1532618722de7e8a65e080021\"},\"original_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"original_provider_catalog\":{\"bytes\":301209,\"sha256\":\"085b26072787c4cb109c848de94a108339cf9af265ce2ee26ca6341099886c57\",\"git_blob\":\"7aa498c7a137951ce42c31d7767a410d869227d6\"},\"original_actual_authority\":{\"bytes\":1547575,\"sha256\":\"52fb61e32b1997d0b03509cdbb15adebdaec78a1f1595c5ef8fb63bc93c91bac\",\"git_blob\":\"53dcac1b0b298a96fe8bc8774b7c949c26916075\"},\"original_summary\":{\"bytes\":117474,\"sha256\":\"4f5f83abf6d28de2e5a6095cbbc4fe7b47ffc395cd0073aa8837202966570762\",\"git_blob\":\"1981fd8f99eeb817c337c8d61faf3d7aa7f6d8e7\"},\"original_binding\":{\"bytes\":11232,\"sha256\":\"fa69dcca922990f633c12e1f7efd829ee9ea235101952996f8d65e292904b06a\",\"git_blob\":\"2db7133c1ac338b10f9df5358169fe4719d06edc\"},\"original_binding_commit\":\"4bd78f5bd22cb3e182b5cd11d241adfc625b566c\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4875,\"sha256\":\"7a2001a0cd78ad669d189f3a4fb483106061cb94a1a115b3dc9135e628ecad43\",\"git_blob\":\"d405c624e3f96e3752354b365926aea38df816e1\"},\"physical_readback\":{\"bytes\":760577,\"sha256\":\"5655b769f41890b4da3f9db5c0c78e51130e7bab149752ffadd9c1352a765ea5\",\"git_blob\":\"3e9f08cb856f04ffd6683c213331af2697ec3a9e\"},\"materialization\":{\"bytes\":6697,\"sha256\":\"d3913d84db5bcfea5ea43e219d1cadb92a401afaa3668e20772eb0182be617f1\",\"git_blob\":\"46f66f07d8d4e330e0ca7da6c622b0ef6779f7f5\"},\"physical_path\":\"research/checkpoints/original196-h10-part02-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart02.olean\",\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"original_transport_manifest\":{\"bytes\":2941,\"sha256\":\"208374292616a0701a16c87bb6056b6673adb90f95a6bde9c52f3db2b54d4e45\",\"git_blob\":\"1ec0bcf4428d40730bafa92efa98691f892d243d\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart03\",\"source\":{\"bytes\":16592,\"sha256\":\"6869a2243122031f22704b33202f6476d33f68a76055ff4b726e6f51bbcd9bb7\",\"git_blob\":\"3273045eba04b7ea1e7e235ce3a6557a102c3d0b\"},\"object\":{\"bytes\":143240,\"sha256\":\"14f816bda1333e37de203ee2dd789044bccd6c36b754d4c2ebefcf7b2b330716\",\"git_blob\":\"c0d75e56e3eb1b61e01f404f77cae5a48df7a5f1\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":143240,\"sha256\":\"14f816bda1333e37de203ee2dd789044bccd6c36b754d4c2ebefcf7b2b330716\",\"git_blob\":\"c0d75e56e3eb1b61e01f404f77cae5a48df7a5f1\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":151415,\"sha256\":\"8ff1bef601e2b2f1eae32e10e6cf57a66decf6db749ad535081263c339dfb2c4\",\"git_blob\":\"00f4c809631fd3dad4af6bd85d2c0a7122968ca4\"},\"root_adoption\":{\"bytes\":16775,\"sha256\":\"4393e5395016d950e4b05c47b9faccb19a7e5401694fb65676ff4277c6dc0690\",\"git_blob\":\"c9471d4215302b48b17027130192760c2092e1f8\"},\"original_run\":\"53261967487\",\"original_job\":164942825737,\"original_head\":\"e96851ddb4226b8eac6f911dfb5a90324e5f6d70\",\"original_target_index\":2,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_023\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_024\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_025\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_026\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_027\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_028\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_029\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_030\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_031\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_032\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_033\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_034\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_035\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_036\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_037\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_038\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_039\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_040\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_041\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_042\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_043\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_044\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_045\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_046\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_047\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_048\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_049\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_050\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_051\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_052\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_053\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_054\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_055\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_056\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_057\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_058\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_059\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_060\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_061\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_062\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_063\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_064\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_065\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_066\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_067\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_068\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_069\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_070\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_071\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_072\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_073\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_074\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_075\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_076\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_077\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_078\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_079\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_080\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_081\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_082\"],\"imported_full_type_driver\":{\"bytes\":16770,\"sha256\":\"6a0c85a9173db9249b0859db47831ba5c53d03cfc00d1876fbe18801bfbba26c\",\"git_blob\":\"cf99444ad55920666ed859629d445064be18abdc\"},\"original_manifest\":{\"bytes\":109233,\"sha256\":\"c9f22f7dd4016e581cf8b25f86e160848f7284cfd2686ea5929e08ce674ffb5a\",\"git_blob\":\"317da2d8fce9dae1532618722de7e8a65e080021\"},\"original_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"original_provider_catalog\":{\"bytes\":301209,\"sha256\":\"085b26072787c4cb109c848de94a108339cf9af265ce2ee26ca6341099886c57\",\"git_blob\":\"7aa498c7a137951ce42c31d7767a410d869227d6\"},\"original_actual_authority\":{\"bytes\":1547575,\"sha256\":\"52fb61e32b1997d0b03509cdbb15adebdaec78a1f1595c5ef8fb63bc93c91bac\",\"git_blob\":\"53dcac1b0b298a96fe8bc8774b7c949c26916075\"},\"original_summary\":{\"bytes\":117474,\"sha256\":\"4f5f83abf6d28de2e5a6095cbbc4fe7b47ffc395cd0073aa8837202966570762\",\"git_blob\":\"1981fd8f99eeb817c337c8d61faf3d7aa7f6d8e7\"},\"original_binding\":{\"bytes\":15985,\"sha256\":\"9acac7c32ca73dac5d26d88d7ca79182d0f97a354cecccf39c6e63393db62d16\",\"git_blob\":\"88b81cbebbc15369239d03386d8993c93ef47ed8\"},\"original_binding_commit\":\"3ec7413b69cb1441f0830033275ab19e415864dd\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4872,\"sha256\":\"f98a4e082fb6243a3d7e053b6e8cd56e7c1c7ca6aedd7323756c06c388c6cf25\",\"git_blob\":\"6920f62c869ce416594d0f5d472331a187617c39\"},\"physical_readback\":{\"bytes\":199780,\"sha256\":\"6f3a1770294dac2492cd7b2db4d91197ef9f8a27274800d4d0c3e55485508203\",\"git_blob\":\"df3f6fbfcaa6f19aaaf3c2749d04ddb6b8579964\"},\"materialization\":{\"bytes\":2674,\"sha256\":\"c40d9497500bfc3eb52d3146a341983ef33824cd2651f9fe1f23948873ea9b1d\",\"git_blob\":\"1301472259fce08ce2f3975ec4585d0338334f42\"},\"physical_path\":\"research/checkpoints/original196-h10-part03-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart03.olean\",\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"original_transport_manifest\":{\"bytes\":2940,\"sha256\":\"6540366822f79f3806136e6274c0e4eec86f1cde61d13e6b77aa7f2ad4030304\",\"git_blob\":\"d21ab024e2b0944a843280967a5acd1f9844c078\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}],\"native_runtime\":{\"standard_object_count\":1471,\"standard_catalog\":{\"bytes\":260922,\"git_blob\":\"c61513526f4dbc8d56dbc2e006df20a49d046dfc\",\"sha256\":\"1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2\"},\"lean_sha256\":\"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023\",\"checker_identity\":{\"bytes\":154840392,\"sha256\":\"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9\",\"git_blob\":\"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d\"},\"status\":\"EXACT\"},\"original_admission_schema\":\"FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1\",\"original_admission_begin\":\"<!-- FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1 -->\",\"original_admission_end\":\"<!-- /FFBA_ROOT_H10_PART02_REPAIR_PART03_CURRENT14_ADMISSIONS_V1 -->\",\"original_binding_field_counts\":[31,36],\"original_entry_kinds\":[\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\"],\"source_entry_counts\":[1,1],\"imported_full_type_vector\":[42,60],\"audit_vector\":[0,0],\"transport_runs\":[{\"part\":2,\"run\":\"53265678140\",\"job\":164954453639,\"head\":\"0c59927e428a9472f395337eaaac9ae23d5327f6\",\"chunk_count\":34,\"chunk_bytes\":16384,\"frame_count\":37,\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"physical_path\":\"research/checkpoints/original196-h10-part02-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart02.olean\"},{\"part\":3,\"run\":\"53265697772\",\"job\":164954515961,\"head\":\"04f3b9d7bf9c22cd04a04927cd2585f6b5fb3a82\",\"chunk_count\":9,\"chunk_bytes\":16384,\"frame_count\":12,\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"physical_path\":\"research/checkpoints/original196-h10-part03-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart03.olean\"}],\"historical_Part03_zero_policy\":{\"bytes\":21284,\"sha256\":\"37e3d059a398a9863066980bca2896f93d94f042ca402cd23b0db31e9c924c71\",\"git_blob\":\"c376a6d92b3916540e599564180624226651c839\"},\"no_current_continuation\":true,\"new_source_entries\":0,\"proof_replays\":0}")

MOD11_COPY_VALIDATED = False

HISTORY_COPY_VALIDATED = False

D434_COPY_VALIDATED = False

PART01_COPY_VALIDATED = False

PART02_COPY_VALIDATED = False

PART03_COPY_VALIDATED = False

SAFE_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"object\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_run\":\"53272308018\",\"original_job\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_target_index\":3,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_names\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_driver\":{\"bytes\":1910,\"sha256\":\"569c3a8775050daaef551a80aaa02ed86327445643dc61a44471ffc0345bb335\",\"git_blob\":\"7d7874b8316e0837673e6b764a835dd6f57dbb30\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"original_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"original_binding\":{\"bytes\":10423,\"sha256\":\"62488eb2ed77fa27f479341065b909131c29bbc0978606ede728755d995f6d66\",\"git_blob\":\"ef24614320f104e52445576f1821a153a50849a0\"},\"original_binding_commit\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4837,\"sha256\":\"4902a90235a7135c21facbe7dac5e6facbb0386e13680b8976ba8b8f16a7bd32\",\"git_blob\":\"442a9e15d77f5a55c328acbdf5b488f4917fe529\"},\"physical_readback\":{\"bytes\":1099261,\"sha256\":\"9ba7b4217df98b05ce65a569ed931ca5d2e052af5cc68a51460a9d0a8fe37e53\",\"git_blob\":\"488f728554720f5afba657f8f2971dd8752d2ca8\"},\"materialization\":{\"bytes\":9113,\"sha256\":\"f417dd2c78fb5eada4cda508b7bf04d7450246f8ee5fbdfedae4c27d49eef42e\",\"git_blob\":\"c399f96cb8007aee9752285bcbd0697fcc5655d0\"},\"physical_path\":\"research/checkpoints/original196-safe-ancestry-object-once-transport01/object/P196/OriginalCountObserver/HistoryTenBadSafeAncestry.olean\",\"physical_commit\":\"7ccffe993210b95114e8db7dbed0472a6383fc24\",\"original_transport_manifest\":{\"bytes\":2913,\"sha256\":\"d4e5e045c0a75e724a9825df5371f1143a33fe78fbb21da23b433c0077bc6262\",\"git_blob\":\"ad2431171f0d2227edb2e7fedc9b794b58acb53f\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}")

SAFE_EVIDENCE_PINS = json.loads("{\"original_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"terminal_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"terminal_metadata\":{\"bytes\":50500,\"sha256\":\"2ebab78bcb0881d879d2a5d83da1fd9cc822c4ab5b947b142fa2472724d6065c\",\"git_blob\":\"37042ffbcd81bfb0fd2db6b41a7c1fcb20fce9d6\"},\"transport\":{\"bytes\":4837,\"sha256\":\"4902a90235a7135c21facbe7dac5e6facbb0386e13680b8976ba8b8f16a7bd32\",\"git_blob\":\"442a9e15d77f5a55c328acbdf5b488f4917fe529\"},\"transport_manifest\":{\"bytes\":2913,\"sha256\":\"d4e5e045c0a75e724a9825df5371f1143a33fe78fbb21da23b433c0077bc6262\",\"git_blob\":\"ad2431171f0d2227edb2e7fedc9b794b58acb53f\"},\"reconstruction\":{\"bytes\":9113,\"sha256\":\"f417dd2c78fb5eada4cda508b7bf04d7450246f8ee5fbdfedae4c27d49eef42e\",\"git_blob\":\"c399f96cb8007aee9752285bcbd0697fcc5655d0\"},\"physical\":{\"bytes\":1099261,\"sha256\":\"9ba7b4217df98b05ce65a569ed931ca5d2e052af5cc68a51460a9d0a8fe37e53\",\"git_blob\":\"488f728554720f5afba657f8f2971dd8752d2ca8\"}}")

SAFE_COPY_VALIDATED = False

H10_UTF8_CACHE = {}

TARGET_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.FirstHit89\",\"source\":{\"bytes\":12230,\"sha256\":\"c1b7ce979aebd405a3e94cc9abb94f1e69c49f6e41cd221dc53af584480a07bc\",\"git_blob\":\"b8793e9fed75c86dab6dc105d5de0cca80a4bb6e\"},\"imports\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\"],\"audits\":[\"P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"P196.OriginalCountObserver.FirstHit89.canonical_hit_target\"],\"imported_audits\":[\"P196.OriginalCountObserver.FirstHit89Audit.numeric_clocks\",\"P196.OriginalCountObserver.FirstHit89Audit.first_palindrome_at_24\",\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_ready\",\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_shape\",\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_bad\",\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_H10\",\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_safe5\",\"P196.OriginalCountObserver.FirstHit89Audit.canonical_hit_target\"],\"verification_scope\":\"FRESH_REVIEWED_LITERAL89_MATHEMATICS\",\"proof_claim\":\"Exact reviewed literal89 finite first-hit, prefix family, inverse-cover data or certificate, and same-word full-fibre separation result with all original hypotheses. No literal196 or uniform all-time safety conclusion.\",\"predecessor\":null,\"type_checks\":[\"P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"P196.OriginalCountObserver.FirstHit89.canonical_hit_target\"],\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"header\":\"theorem numeric_clocks :\\n    Lychrel196.orbit 89 13 = 159487405 ∧\\n    Lychrel196.orbit 89 23 = 1801200002107 ∧\\n    Lychrel196.orbit 89 24 = 8813200023188\",\"command\":\"theorem numeric_clocks :\\n    Lychrel196.orbit 89 13 = 159487405 ∧\\n    Lychrel196.orbit 89 23 = 1801200002107 ∧\\n    Lychrel196.orbit 89 24 = 8813200023188 := by\\n  exact P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":157,\"sha256\":\"4dab768263726b5a022ef2f2244374e31598f0589aa7dd2c9fa32382e88b8519\",\"git_blob\":\"bf59fd4a070e50f7bdb30d6aa515f65f4321bf99\"},\"command_identity\":{\"bytes\":224,\"sha256\":\"b5e29fbcd1634edfb5305f1259a4d0c9af9c0053ade6ae380a6fa087d893116a\",\"git_blob\":\"f8f0749ba27fe92c6358521d2c605d7d4c46154e\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"header\":\"theorem first_palindrome_at_24 :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)\",\"command\":\"theorem first_palindrome_at_24 :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k) := by\\n  exact P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":164,\"sha256\":\"5229724905d1b08903f1f21507290c01a29c0370fbc4e010325f520a43f7ee88\",\"git_blob\":\"50be9c097a001f65c991b149261f90ce81b4b5e3\"},\"command_identity\":{\"bytes\":239,\"sha256\":\"c32970ceae24c202cd2520d416b176fddd47cd8347dbcc20c56b64fe04949d7e\",\"git_blob\":\"a8cc95ccb301a1dcec324471d13d8191e67c5a1d\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"header\":\"theorem hit_target_ready : ModElevenReady hitTarget\",\"command\":\"theorem hit_target_ready : ModElevenReady hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":51,\"sha256\":\"e4dcc0a893f43040f837a0f65793336f3b043054a1ba6eb6abb5ea41ea812433\",\"git_blob\":\"679228be1db7d9ff7bf987f7410084a234bb4bb3\"},\"command_identity\":{\"bytes\":120,\"sha256\":\"fd203a5398c5c424896b214d4c6d0b736827c06573e4b081b895fde4d92fdec3\",\"git_blob\":\"28944df9e057d7300fccd56e2f21cd3ef462c17d\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"header\":\"theorem hit_target_shape :\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    width hitTarget = 13 ∧ V hitTarget = 8813200023188\",\"command\":\"theorem hit_target_shape :\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    width hitTarget = 13 ∧ V hitTarget = 8813200023188 := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":148,\"sha256\":\"1534a0fe54132708d32723c0a25f95f8f9543380cce3f0b4f0e4410b31ce5f16\",\"git_blob\":\"ded2d66292d80a102950a58fcb04b26c423178ea\"},\"command_identity\":{\"bytes\":217,\"sha256\":\"b25c0b8179c020a2f99b7facda0adcee81ee9fcd6ba1f5fee3c7fcfde9aef67e\",\"git_blob\":\"ed55e4f3283f97a52c1ba82e1f0098c3ac7e6053\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"header\":\"theorem hit_target_bad :\\n    BadWord (width hitTarget) (columns hitTarget)\",\"command\":\"theorem hit_target_bad :\\n    BadWord (width hitTarget) (columns hitTarget) := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":74,\"sha256\":\"b39fbcd1b87d6ed00a596dfbb727a6bfe225a104f7cdea2c199a28b607bbbc33\",\"git_blob\":\"944237cebbf8efce2fd560b85a412c39331af329\"},\"command_identity\":{\"bytes\":141,\"sha256\":\"f276ec38ed9900b869b78907c08b405643bab62ad3ee40e98e655d9b58832862\",\"git_blob\":\"2106afce7107fe7317073453282ed5ccb45e2a29\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"header\":\"theorem hit_target_H10 : ModElevenHistory 10 hitTarget\",\"command\":\"theorem hit_target_H10 : ModElevenHistory 10 hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":54,\"sha256\":\"35b392e6d5246c91f833978276abde1978736d4140ea6ad302a8feca765efb77\",\"git_blob\":\"0729116b6dfc24858a1e7c9946b3c95c374d7b94\"},\"command_identity\":{\"bytes\":121,\"sha256\":\"01e50c769cc654587bbf915613e1bdcf44bae536bebfb182c87739feaa33a902\",\"git_blob\":\"b80866fa214fed90c7f7bb87a7fa1ab87281fee9\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"header\":\"theorem hit_target_safe5 : SafePredecessors 5 hitTarget\",\"command\":\"theorem hit_target_safe5 : SafePredecessors 5 hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":55,\"sha256\":\"74409693a0bc20b6bdce5af722867d8ea28e4e5577d40e4acec72e723e0326ad\",\"git_blob\":\"73ceb52fec37b15d42d1ef60aaf129456aca24fc\"},\"command_identity\":{\"bytes\":124,\"sha256\":\"9a2008411275a2909c59577015e2be3bc8427eab8629d0e2078ca12b94ee18b9\",\"git_blob\":\"b0b9a2ce4ed8afc05497600456de239d692dbbfd\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.canonical_hit_target\",\"header\":\"theorem canonical_hit_target\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget\",\"command\":\"theorem canonical_hit_target\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.canonical_hit_target d q L hCan hRep\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":215,\"sha256\":\"9d9b226b16253658ad5a8d2d61946bbee09a409c9340fd83948807905ee746cf\",\"git_blob\":\"b6b00e17131c874a04ca9c445a1a4b39e50a1e49\"},\"command_identity\":{\"bytes\":304,\"sha256\":\"7a22870c01a92b67d72b6346cc834c989e4ac540cf01148eb6b95ebc0170f6ce\",\"git_blob\":\"009dfb9e851c85e7e667c6133af987e18be48d9e\"}}],\"imported_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"},\"diagnostic_directives\":[],\"diagnostic_names\":[],\"data_only\":false},{\"module\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily\",\"source\":{\"bytes\":4285,\"sha256\":\"d0faf2bb5c56c7097e109c1d41c225619c9a8fc9de203115863c181ef5f68de0\",\"git_blob\":\"c842eb7d70e36df9323422fc58bc3d663440352f\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\"],\"audits\":[\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\"],\"imported_audits\":[\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\"],\"verification_scope\":\"FRESH_REVIEWED_LITERAL89_MATHEMATICS\",\"proof_claim\":\"Exact reviewed literal89 finite first-hit, prefix family, inverse-cover data or certificate, and same-word full-fibre separation result with all original hypotheses. No literal196 or uniform all-time safety conclusion.\",\"predecessor\":null,\"type_checks\":[\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3\",\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\"],\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3\",\"header\":\"example : Fin 9 → Fin 11 → List (List Nat)\",\"command\":\"example : Fin 9 → Fin 11 → List (List Nat) :=\\n  P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":46,\"sha256\":\"1fececa34af1761a699895c80916caba16114104dc1c69c6a81c1de077f02f40\",\"git_blob\":\"1fe69ad3a1b1fec4246d097dbce9c469023f2219\"},\"command_identity\":{\"bytes\":117,\"sha256\":\"70ed5afb5a777133afe6284f8f31e67e43d5ec39d0d3e74f014fc2aea0bdc52b\",\"git_blob\":\"f6dd67f04505d64026f930b585dd158cef6d8d7e\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"header\":\"example (xs : List Nat) (hx : Eligible 3 xs)\\n    (m : Fin 9) (r : Fin 11)\\n    (hm : massObserver.run massObserver.start xs = m)\\n    (hr : residueObserver.run residueObserver.start xs = r) :\\n    xs ∈ terminalFamily3 m r\",\"command\":\"example (xs : List Nat) (hx : Eligible 3 xs)\\n    (m : Fin 9) (r : Fin 11)\\n    (hm : massObserver.run massObserver.start xs = m)\\n    (hr : residueObserver.run residueObserver.start xs = r) :\\n    xs ∈ terminalFamily3 m r :=\\n  terminal_family_three_complete xs hx m r hm hr\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":220,\"sha256\":\"14030c1fae0fe8e6a87caa1792f746523c351f530ff8e1fb26bbeda669c3babc\",\"git_blob\":\"6dd8c9a485df2c51e2ada57e4d862a967cc09752\"},\"command_identity\":{\"bytes\":272,\"sha256\":\"f574c7c677f17fd687b6eb3e3d9a715ac31f353f2cfd710d7674f6c079984222\",\"git_blob\":\"7de1e656dfd95f86706a9aae518537bb80c46b63\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\",\"header\":\"example (q : Query CompactNode)\\n    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)\\n    (hEcho : ∀ xs, Eligible 3 xs →\\n      test q (run nextFast xs compactInitial) = true →\\n      massObserver.run massObserver.start xs = m ∧\\n      residueObserver.run residueObserver.start xs = r)\\n    (hCheck : (terminalFamily3 m r).all (fun xs =>\\n      decide (test q (run nextFast xs compactInitial) = true →\\n        xs ∈ answers)) = true) :\\n    Complete nextFast compactInitial 3 q answers\",\"command\":\"example (q : Query CompactNode)\\n    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)\\n    (hEcho : ∀ xs, Eligible 3 xs →\\n      test q (run nextFast xs compactInitial) = true →\\n      massObserver.run massObserver.start xs = m ∧\\n      residueObserver.run residueObserver.start xs = r)\\n    (hCheck : (terminalFamily3 m r).all (fun xs =>\\n      decide (test q (run nextFast xs compactInitial) = true →\\n        xs ∈ answers)) = true) :\\n    Complete nextFast compactInitial 3 q answers :=\\n  terminal_family_three_checked q answers m r hEcho hCheck\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":493,\"sha256\":\"59a53dd828bc9711ec1bb18cb9f5795370aacbdef977eb95e5e388bf905df285\",\"git_blob\":\"795d6f6ea922e1152a34fcb8fedd2063878e1d02\"},\"command_identity\":{\"bytes\":555,\"sha256\":\"53f22d67a77ad24525a154708b3d37db0af174de9bf7a91c5a531459b8760cad\",\"git_blob\":\"d0391fa4b655eec5836ca9f0e2f9466e052cb9e4\"}}],\"imported_driver\":{\"bytes\":1594,\"sha256\":\"a7a9e467674eb2ce4e26086c58f90d0c19728bb25c1a3109a9f0b4d3828f14b6\",\"git_blob\":\"cfb0fb4735d6b276a8dd31da01a8a681af8c4a4b\"},\"diagnostic_directives\":[],\"diagnostic_names\":[],\"data_only\":false},{\"module\":\"P196.OriginalCountObserver.FirstHit89ReachData\",\"source\":{\"bytes\":661447,\"sha256\":\"d2563ed46c81e6232a7a7f57e9567bd86f75b7e3792e13c458c768196b78730b\",\"git_blob\":\"b37e9c8f027c62caea1303e2ff60627435e086c9\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\"],\"audits\":[],\"imported_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_LITERAL89_MATHEMATICS\",\"proof_claim\":\"Exact reviewed literal89 finite first-hit, prefix family, inverse-cover data or certificate, and same-word full-fibre separation result with all original hypotheses. No literal196 or uniform all-time safety conclusion.\",\"predecessor\":null,\"type_checks\":[],\"full_imported_type_assertions\":[],\"imported_driver\":{\"bytes\":54,\"sha256\":\"fe75f4a701ea043c4a961cb7848636058dc9e8ba09de9efa9236a95e631b933b\",\"git_blob\":\"1e98cfa6f8e4c166a43970ba89d4c5be9a53a49a\"},\"diagnostic_directives\":[],\"diagnostic_names\":[],\"data_only\":true},{\"module\":\"P196.OriginalCountObserver.FirstHit89QueryData\",\"source\":{\"bytes\":223508,\"sha256\":\"22bd2aa8487af1d1d9a00375b35d8caf8d738d2830ac19ebad0988bbb88f0a41\",\"git_blob\":\"317723ae45bcec0ee9ad1ebca71a80f36ed19e46\"},\"imports\":[\"P196.OriginalCountObserver.FirstHit89ReachData\",\"P196.OriginalCountObserver.FirstHit89\"],\"audits\":[],\"imported_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_LITERAL89_MATHEMATICS\",\"proof_claim\":\"Exact reviewed literal89 finite first-hit, prefix family, inverse-cover data or certificate, and same-word full-fibre separation result with all original hypotheses. No literal196 or uniform all-time safety conclusion.\",\"predecessor\":null,\"type_checks\":[],\"full_imported_type_assertions\":[],\"imported_driver\":{\"bytes\":54,\"sha256\":\"962b8f04f95f2f887d536add19e587263f120e58dff1a34b5db7752b79df3d96\",\"git_blob\":\"f4b81f74320d67233b6d53f944e09b1779ec7e31\"},\"diagnostic_directives\":[],\"diagnostic_names\":[],\"data_only\":true},{\"module\":\"P196.OriginalCountObserver.FirstHit89InverseCertificate\",\"source\":{\"bytes\":78253,\"sha256\":\"b35930954a5e4558af5b01aa9d235a7e04ce8c6e719fae39f9a45975030ea922\",\"git_blob\":\"8509c9be71558534f3da646b2010ff8261c9d106\"},\"imports\":[\"P196.OriginalCountObserver.FirstHit89QueryData\",\"P196.OriginalCountObserver.FirstHit89PrefixFamily\"],\"audits\":[\"P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\"],\"imported_audits\":[\"P196.OriginalCountObserver.FirstHit89InverseAudit.target_query_checked\",\"P196.OriginalCountObserver.FirstHit89InverseAudit.query_of_full_signature\",\"P196.OriginalCountObserver.FirstHit89InverseAudit.full_signature_implies_four\"],\"verification_scope\":\"FRESH_REVIEWED_LITERAL89_MATHEMATICS\",\"proof_claim\":\"Exact reviewed literal89 finite first-hit, prefix family, inverse-cover data or certificate, and same-word full-fibre separation result with all original hypotheses. No literal196 or uniform all-time safety conclusion.\",\"predecessor\":null,\"type_checks\":[\"P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\"],\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"header\":\"theorem target_query_checked :\\n    test query0 (run nextFast hitTarget.pairs compactInitial) = true\",\"command\":\"theorem target_query_checked :\\n    test query0 (run nextFast hitTarget.pairs compactInitial) = true := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":99,\"sha256\":\"d2e635c791fc06de0e1886ff65ba27122bfa4e560305b9ea6132fa798c009591\",\"git_blob\":\"46cd4c80cb3242cd04fdc5c3c2abb81507cf4e04\"},\"command_identity\":{\"bytes\":188,\"sha256\":\"350994fdd8fc33f783fedeb845240fd442b9689168b3fa9356632062ac5bb1d2\",\"git_blob\":\"85b632595f5b93d9d838fc871211c50415cb354f\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"header\":\"theorem query_of_full_signature (w : Word)\\n    (hw : ∀ a, a ∈ w.pairs → a < 19)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    test query0 (run nextFast w.pairs compactInitial) = true\",\"command\":\"theorem query_of_full_signature (w : Word)\\n    (hw : ∀ a, a ∈ w.pairs → a < 19)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    test query0 (run nextFast w.pairs compactInitial) = true := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":207,\"sha256\":\"59ca983202d497325dca5f720edde70bb487370570e837e3f4acc90e228f2eea\",\"git_blob\":\"d0dbf72f96b5b4ee6e1ba32f2b2a6c649cc9bb40\"},\"command_identity\":{\"bytes\":307,\"sha256\":\"196f460138c911ed4308c902b17ba3b3afc42dfe17e700c6d7a958fdd179f3e4\",\"git_blob\":\"5a89b28c2670751fc6b672cf587068ca02d99b10\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\",\"header\":\"theorem full_signature_implies_four (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    w ∈ weakWords\",\"command\":\"theorem full_signature_implies_four (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    w ∈ weakWords := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":142,\"sha256\":\"e10c0c4aea5d3e0b346baf664862cce5667c17a62cb95ffbe93f833d01b71a65\",\"git_blob\":\"87399e6980157a2b2d2f8e6d0e9a3ac30329c632\"},\"command_identity\":{\"bytes\":246,\"sha256\":\"ad52f14926a88644e0937e149537b0bcac8df7fc9698672c150ba805519b3e3a\",\"git_blob\":\"d4c90d75534af0c7ef7b120dedc972465ba91cc9\"}}],\"imported_driver\":{\"bytes\":1619,\"sha256\":\"33b78b75887592c1ad60bbb4aef39f5fe5a1c0e552c2bc9241771b7e947028c0\",\"git_blob\":\"308d38544d6ecceb47b213e63a3c219112adf7ab\"},\"diagnostic_directives\":[],\"diagnostic_names\":[],\"data_only\":false},{\"module\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation\",\"source\":{\"bytes\":45170,\"sha256\":\"dc65a7cb978ad8be98d40e23bf7b69fcad0db577f3ebd7e6776d5676abfb0a54\",\"git_blob\":\"0e83e3138abd098a9586d01fefed7f1e11720399\"},\"imports\":[\"P196.OriginalCountObserver.FirstHit89InverseCertificate\",\"P196.OriginalCountObserver.WeightedPrefixComputation\"],\"audits\":[\"P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\"],\"imported_audits\":[\"P196.OriginalCountObserver.FirstHit89FibreSeparationAudit.four_word_filter\",\"P196.OriginalCountObserver.FirstHit89FibreSeparationAudit.hit_target_full_fibre_singleton\",\"P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit.first_hit_counterexample\",\"P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit.canonical_first_hit_counterexample\",\"P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit.not_safe_history_singleton_safety\"],\"verification_scope\":\"FRESH_REVIEWED_LITERAL89_MATHEMATICS\",\"proof_claim\":\"Exact reviewed literal89 finite first-hit, prefix family, inverse-cover data or certificate, and same-word full-fibre separation result with all original hypotheses. No literal196 or uniform all-time safety conclusion.\",\"predecessor\":null,\"type_checks\":[\"P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\"],\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"header\":\"theorem four_word_filter (w : Word) (hw : w ∈ weakWords)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget\",\"command\":\"theorem four_word_filter (w : Word) (hw : w ∈ weakWords)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":133,\"sha256\":\"4de3d430ed7d00142f164f5a3175458e9c92d2d84dbe3e5311f2724546d6c8f1\",\"git_blob\":\"6ca9a02de84bef52f3494e2b79dfe4332185590a\"},\"command_identity\":{\"bytes\":225,\"sha256\":\"7980b5a8c35b4f5bc15eeae9e8dd446ec5f4530e41504614e5f81ef68b0c399b\",\"git_blob\":\"efdfd089486cf64cf19a735aa2fc295ad6354eba\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"header\":\"theorem hit_target_full_fibre_singleton (w : Word)\\n    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget\",\"command\":\"theorem hit_target_full_fibre_singleton (w : Word)\\n    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":187,\"sha256\":\"efaa48cc2f87b85f2c332562c99cc6deb063e64630e41da469d03337b2046d77\",\"git_blob\":\"f6ea05e20add151efa51a9d0a5c40a85cc731a7c\"},\"command_identity\":{\"bytes\":294,\"sha256\":\"4d43cba4d89fca0c386d131d69824384490374dbec4160187054af3af2c73330\",\"git_blob\":\"fc217b8bf3bb823e093fec79c94e8b7448e5453f\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"header\":\"theorem first_hit_counterexample :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧\\n    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧\\n    BadWord (width hitTarget) (columns hitTarget) ∧\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    ∀ v : Word, Ready v →\\n      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget\",\"command\":\"theorem first_hit_counterexample :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧\\n    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧\\n    BadWord (width hitTarget) (columns hitTarget) ∧\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    ∀ v : Word, Ready v →\\n      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":464,\"sha256\":\"176fcb77d2452a8b7decb36516d605f8f8d2d72f84b15b10629facf03f9e613b\",\"git_blob\":\"5eedd145f5eb53d5f8b7037e3b4c41f26a62e155\"},\"command_identity\":{\"bytes\":561,\"sha256\":\"d704bfadde241517242ce6c6dbadc53ce1c61ff74129047a47530465564850bf\",\"git_blob\":\"75573fe98b99fbc725dfb6629fda18ec17017a5d\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"header\":\"theorem canonical_first_hit_counterexample\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2\\n    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧\\n      BadWord (width w) (columns w) ∧\\n      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w\",\"command\":\"theorem canonical_first_hit_counterexample\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2\\n    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧\\n      BadWord (width w) (columns w) ∧\\n      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample d q L hCan hRep\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":403,\"sha256\":\"de4be85073587cf93d1ec024c68a776a9a3c7d4787b147de5131a0b6d9ae8e38\",\"git_blob\":\"eff120318b71bc8ba8aa19f3398184d1dc07362a\"},\"command_identity\":{\"bytes\":526,\"sha256\":\"fefa86b609c28500384fb6cd7122a6e33eb0ca0749268ec7ba4a655f986ed3fd\",\"git_blob\":\"10d573687df3a87a8cf89aba7a666860c61253df\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"header\":\"theorem not_safe_history_singleton_safety :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w))\",\"command\":\"theorem not_safe_history_singleton_safety :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w)) := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":266,\"sha256\":\"c3a0899669fa113a9ce0ccae808c4100140fcfd3a21a8a6b4a80e3eb663e8421\",\"git_blob\":\"35e50eb05270e39c7644bd7d875566cfb2d30b1a\"},\"command_identity\":{\"bytes\":372,\"sha256\":\"85e5497fa6b5e1e34e8c5d7d0587895f93417a594a2a2f1e57c383c411a70361\",\"git_blob\":\"43144e0929f05ade1079a0208d2bc3d73ccc1cdd\"}}],\"imported_driver\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"},\"diagnostic_directives\":[],\"diagnostic_names\":[],\"data_only\":false}]")

TYPED_DRIVER_SPECS = json.loads("{\"P196.OriginalCountObserver.FirstHit89\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"source_directive\":\"#print axioms numeric_clocks\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.numeric_clocks\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"source_directive\":\"#print axioms first_palindrome_at_24\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.first_palindrome_at_24\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"source_directive\":\"#print axioms hit_target_ready\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_ready\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"source_directive\":\"#print axioms hit_target_shape\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_shape\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"source_directive\":\"#print axioms hit_target_bad\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_bad\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"source_directive\":\"#print axioms hit_target_H10\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_H10\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"source_directive\":\"#print axioms hit_target_safe5\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.hit_target_safe5\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89.canonical_hit_target\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89.canonical_hit_target\",\"source_directive\":\"#print axioms canonical_hit_target\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89.canonical_hit_target\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89Audit.canonical_hit_target\",\"literal_typed_driver\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"}}],\"text\":\"import P196.OriginalCountObserver.FirstHit89\\n\\nnamespace P196.OriginalCountObserver.FirstHit89Audit\\n\\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\\nopen Agent107.FoldedTransducer\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalArithmeticGuard (V)\\nopen P196.OriginalCountObserver.ThirdModElevenAliasExclusion\\nopen P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine\\nopen P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)\\n\\nopen P196.OriginalCountObserver.FirstHit89\\n\\ntheorem numeric_clocks :\\n    Lychrel196.orbit 89 13 = 159487405 ∧\\n    Lychrel196.orbit 89 23 = 1801200002107 ∧\\n    Lychrel196.orbit 89 24 = 8813200023188 := by\\n  exact P196.OriginalCountObserver.FirstHit89.numeric_clocks\\n\\ntheorem first_palindrome_at_24 :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k) := by\\n  exact P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\\n\\ntheorem hit_target_ready : ModElevenReady hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_ready\\n\\ntheorem hit_target_shape :\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    width hitTarget = 13 ∧ V hitTarget = 8813200023188 := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_shape\\n\\ntheorem hit_target_bad :\\n    BadWord (width hitTarget) (columns hitTarget) := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_bad\\n\\ntheorem hit_target_H10 : ModElevenHistory 10 hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_H10\\n\\ntheorem hit_target_safe5 : SafePredecessors 5 hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_safe5\\n\\ntheorem canonical_hit_target\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.canonical_hit_target d q L hCan hRep\\n\\n#print axioms numeric_clocks\\n#print axioms first_palindrome_at_24\\n#print axioms hit_target_ready\\n#print axioms hit_target_shape\\n#print axioms hit_target_bad\\n#print axioms hit_target_H10\\n#print axioms hit_target_safe5\\n#print axioms canonical_hit_target\\n\\nend P196.OriginalCountObserver.FirstHit89Audit\\n\",\"identity\":{\"bytes\":2328,\"sha256\":\"01f302abd7139fec52bea3926c6ea95eba7bdf3df8e9190219f753eef2bad9c0\",\"git_blob\":\"fd934fe1eb1f6f677c79582df234e302465ec21d\"},\"full_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"header\":\"theorem numeric_clocks :\\n    Lychrel196.orbit 89 13 = 159487405 ∧\\n    Lychrel196.orbit 89 23 = 1801200002107 ∧\\n    Lychrel196.orbit 89 24 = 8813200023188\",\"command\":\"theorem numeric_clocks :\\n    Lychrel196.orbit 89 13 = 159487405 ∧\\n    Lychrel196.orbit 89 23 = 1801200002107 ∧\\n    Lychrel196.orbit 89 24 = 8813200023188 := by\\n  exact P196.OriginalCountObserver.FirstHit89.numeric_clocks\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":157,\"sha256\":\"4dab768263726b5a022ef2f2244374e31598f0589aa7dd2c9fa32382e88b8519\",\"git_blob\":\"bf59fd4a070e50f7bdb30d6aa515f65f4321bf99\"},\"command_identity\":{\"bytes\":224,\"sha256\":\"b5e29fbcd1634edfb5305f1259a4d0c9af9c0053ade6ae380a6fa087d893116a\",\"git_blob\":\"f8f0749ba27fe92c6358521d2c605d7d4c46154e\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"header\":\"theorem first_palindrome_at_24 :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)\",\"command\":\"theorem first_palindrome_at_24 :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    ∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k) := by\\n  exact P196.OriginalCountObserver.FirstHit89.first_palindrome_at_24\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":164,\"sha256\":\"5229724905d1b08903f1f21507290c01a29c0370fbc4e010325f520a43f7ee88\",\"git_blob\":\"50be9c097a001f65c991b149261f90ce81b4b5e3\"},\"command_identity\":{\"bytes\":239,\"sha256\":\"c32970ceae24c202cd2520d416b176fddd47cd8347dbcc20c56b64fe04949d7e\",\"git_blob\":\"a8cc95ccb301a1dcec324471d13d8191e67c5a1d\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"header\":\"theorem hit_target_ready : ModElevenReady hitTarget\",\"command\":\"theorem hit_target_ready : ModElevenReady hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_ready\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":51,\"sha256\":\"e4dcc0a893f43040f837a0f65793336f3b043054a1ba6eb6abb5ea41ea812433\",\"git_blob\":\"679228be1db7d9ff7bf987f7410084a234bb4bb3\"},\"command_identity\":{\"bytes\":120,\"sha256\":\"fd203a5398c5c424896b214d4c6d0b736827c06573e4b081b895fde4d92fdec3\",\"git_blob\":\"28944df9e057d7300fccd56e2f21cd3ef462c17d\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"header\":\"theorem hit_target_shape :\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    width hitTarget = 13 ∧ V hitTarget = 8813200023188\",\"command\":\"theorem hit_target_shape :\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    width hitTarget = 13 ∧ V hitTarget = 8813200023188 := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_shape\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":148,\"sha256\":\"1534a0fe54132708d32723c0a25f95f8f9543380cce3f0b4f0e4410b31ce5f16\",\"git_blob\":\"ded2d66292d80a102950a58fcb04b26c423178ea\"},\"command_identity\":{\"bytes\":217,\"sha256\":\"b25c0b8179c020a2f99b7facda0adcee81ee9fcd6ba1f5fee3c7fcfde9aef67e\",\"git_blob\":\"ed55e4f3283f97a52c1ba82e1f0098c3ac7e6053\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"header\":\"theorem hit_target_bad :\\n    BadWord (width hitTarget) (columns hitTarget)\",\"command\":\"theorem hit_target_bad :\\n    BadWord (width hitTarget) (columns hitTarget) := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_bad\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":74,\"sha256\":\"b39fbcd1b87d6ed00a596dfbb727a6bfe225a104f7cdea2c199a28b607bbbc33\",\"git_blob\":\"944237cebbf8efce2fd560b85a412c39331af329\"},\"command_identity\":{\"bytes\":141,\"sha256\":\"f276ec38ed9900b869b78907c08b405643bab62ad3ee40e98e655d9b58832862\",\"git_blob\":\"2106afce7107fe7317073453282ed5ccb45e2a29\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"header\":\"theorem hit_target_H10 : ModElevenHistory 10 hitTarget\",\"command\":\"theorem hit_target_H10 : ModElevenHistory 10 hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_H10\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":54,\"sha256\":\"35b392e6d5246c91f833978276abde1978736d4140ea6ad302a8feca765efb77\",\"git_blob\":\"0729116b6dfc24858a1e7c9946b3c95c374d7b94\"},\"command_identity\":{\"bytes\":121,\"sha256\":\"01e50c769cc654587bbf915613e1bdcf44bae536bebfb182c87739feaa33a902\",\"git_blob\":\"b80866fa214fed90c7f7bb87a7fa1ab87281fee9\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"header\":\"theorem hit_target_safe5 : SafePredecessors 5 hitTarget\",\"command\":\"theorem hit_target_safe5 : SafePredecessors 5 hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.hit_target_safe5\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":55,\"sha256\":\"74409693a0bc20b6bdce5af722867d8ea28e4e5577d40e4acec72e723e0326ad\",\"git_blob\":\"73ceb52fec37b15d42d1ef60aaf129456aca24fc\"},\"command_identity\":{\"bytes\":124,\"sha256\":\"9a2008411275a2909c59577015e2be3bc8427eab8629d0e2078ca12b94ee18b9\",\"git_blob\":\"b0b9a2ce4ed8afc05497600456de239d692dbbfd\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89.canonical_hit_target\",\"header\":\"theorem canonical_hit_target\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget\",\"command\":\"theorem canonical_hit_target\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2 = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89.canonical_hit_target d q L hCan hRep\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":215,\"sha256\":\"9d9b226b16253658ad5a8d2d61946bbee09a409c9340fd83948807905ee746cf\",\"git_blob\":\"b6b00e17131c874a04ca9c445a1a4b39e50a1e49\"},\"command_identity\":{\"bytes\":304,\"sha256\":\"7a22870c01a92b67d72b6346cc834c989e4ac540cf01148eb6b95ebc0170f6ce\",\"git_blob\":\"009dfb9e851c85e7e667c6133af987e18be48d9e\"}}]},\"P196.OriginalCountObserver.FirstHit89PrefixFamily\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"source_directive\":\"#print axioms terminal_family_three_complete\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"literal_typed_driver\":{\"bytes\":1594,\"sha256\":\"a7a9e467674eb2ce4e26086c58f90d0c19728bb25c1a3109a9f0b4d3828f14b6\",\"git_blob\":\"cfb0fb4735d6b276a8dd31da01a8a681af8c4a4b\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\",\"source_directive\":\"#print axioms terminal_family_three_checked\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\",\"literal_typed_driver\":{\"bytes\":1594,\"sha256\":\"a7a9e467674eb2ce4e26086c58f90d0c19728bb25c1a3109a9f0b4d3828f14b6\",\"git_blob\":\"cfb0fb4735d6b276a8dd31da01a8a681af8c4a4b\"}}],\"text\":\"import P196.OriginalCountObserver.FirstHit89PrefixFamily\\n\\nnamespace P196.OriginalCountObserver.FirstHit89PrefixFamilyAudit\\n\\nopen Agent107.FoldedDFA\\nopen P196.OriginalCountObserver.StageThirtyThreeCompactMachine\\nopen P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\nopen P196.OriginalCountObserver.FiniteFibreDecisionCertificate\\nopen P196.OriginalCountObserver.FirstHit89PrefixFamily\\n\\nexample : Fin 9 → Fin 11 → List (List Nat) :=\\n  P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3\\n\\nexample (xs : List Nat) (hx : Eligible 3 xs)\\n    (m : Fin 9) (r : Fin 11)\\n    (hm : massObserver.run massObserver.start xs = m)\\n    (hr : residueObserver.run residueObserver.start xs = r) :\\n    xs ∈ terminalFamily3 m r :=\\n  terminal_family_three_complete xs hx m r hm hr\\n\\nexample (q : Query CompactNode)\\n    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)\\n    (hEcho : ∀ xs, Eligible 3 xs →\\n      test q (run nextFast xs compactInitial) = true →\\n      massObserver.run massObserver.start xs = m ∧\\n      residueObserver.run residueObserver.start xs = r)\\n    (hCheck : (terminalFamily3 m r).all (fun xs =>\\n      decide (test q (run nextFast xs compactInitial) = true →\\n        xs ∈ answers)) = true) :\\n    Complete nextFast compactInitial 3 q answers :=\\n  terminal_family_three_checked q answers m r hEcho hCheck\\n\\n#print axioms P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\\n#print axioms P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\\n\\nend P196.OriginalCountObserver.FirstHit89PrefixFamilyAudit\\n\",\"identity\":{\"bytes\":1594,\"sha256\":\"a7a9e467674eb2ce4e26086c58f90d0c19728bb25c1a3109a9f0b4d3828f14b6\",\"git_blob\":\"cfb0fb4735d6b276a8dd31da01a8a681af8c4a4b\"},\"full_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3\",\"header\":\"example : Fin 9 → Fin 11 → List (List Nat)\",\"command\":\"example : Fin 9 → Fin 11 → List (List Nat) :=\\n  P196.OriginalCountObserver.FirstHit89PrefixFamily.terminalFamily3\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":46,\"sha256\":\"1fececa34af1761a699895c80916caba16114104dc1c69c6a81c1de077f02f40\",\"git_blob\":\"1fe69ad3a1b1fec4246d097dbce9c469023f2219\"},\"command_identity\":{\"bytes\":117,\"sha256\":\"70ed5afb5a777133afe6284f8f31e67e43d5ec39d0d3e74f014fc2aea0bdc52b\",\"git_blob\":\"f6dd67f04505d64026f930b585dd158cef6d8d7e\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_complete\",\"header\":\"example (xs : List Nat) (hx : Eligible 3 xs)\\n    (m : Fin 9) (r : Fin 11)\\n    (hm : massObserver.run massObserver.start xs = m)\\n    (hr : residueObserver.run residueObserver.start xs = r) :\\n    xs ∈ terminalFamily3 m r\",\"command\":\"example (xs : List Nat) (hx : Eligible 3 xs)\\n    (m : Fin 9) (r : Fin 11)\\n    (hm : massObserver.run massObserver.start xs = m)\\n    (hr : residueObserver.run residueObserver.start xs = r) :\\n    xs ∈ terminalFamily3 m r :=\\n  terminal_family_three_complete xs hx m r hm hr\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":220,\"sha256\":\"14030c1fae0fe8e6a87caa1792f746523c351f530ff8e1fb26bbeda669c3babc\",\"git_blob\":\"6dd8c9a485df2c51e2ada57e4d862a967cc09752\"},\"command_identity\":{\"bytes\":272,\"sha256\":\"f574c7c677f17fd687b6eb3e3d9a715ac31f353f2cfd710d7674f6c079984222\",\"git_blob\":\"7de1e656dfd95f86706a9aae518537bb80c46b63\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89PrefixFamily.terminal_family_three_checked\",\"header\":\"example (q : Query CompactNode)\\n    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)\\n    (hEcho : ∀ xs, Eligible 3 xs →\\n      test q (run nextFast xs compactInitial) = true →\\n      massObserver.run massObserver.start xs = m ∧\\n      residueObserver.run residueObserver.start xs = r)\\n    (hCheck : (terminalFamily3 m r).all (fun xs =>\\n      decide (test q (run nextFast xs compactInitial) = true →\\n        xs ∈ answers)) = true) :\\n    Complete nextFast compactInitial 3 q answers\",\"command\":\"example (q : Query CompactNode)\\n    (answers : List (List Nat)) (m : Fin 9) (r : Fin 11)\\n    (hEcho : ∀ xs, Eligible 3 xs →\\n      test q (run nextFast xs compactInitial) = true →\\n      massObserver.run massObserver.start xs = m ∧\\n      residueObserver.run residueObserver.start xs = r)\\n    (hCheck : (terminalFamily3 m r).all (fun xs =>\\n      decide (test q (run nextFast xs compactInitial) = true →\\n        xs ∈ answers)) = true) :\\n    Complete nextFast compactInitial 3 q answers :=\\n  terminal_family_three_checked q answers m r hEcho hCheck\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":493,\"sha256\":\"59a53dd828bc9711ec1bb18cb9f5795370aacbdef977eb95e5e388bf905df285\",\"git_blob\":\"795d6f6ea922e1152a34fcb8fedd2063878e1d02\"},\"command_identity\":{\"bytes\":555,\"sha256\":\"53f22d67a77ad24525a154708b3d37db0af174de9bf7a91c5a531459b8760cad\",\"git_blob\":\"d0391fa4b655eec5836ca9f0e2f9466e052cb9e4\"}}]},\"P196.OriginalCountObserver.FirstHit89ReachData\":{\"bindings\":[],\"text\":\"import P196.OriginalCountObserver.FirstHit89ReachData\\n\",\"identity\":{\"bytes\":54,\"sha256\":\"fe75f4a701ea043c4a961cb7848636058dc9e8ba09de9efa9236a95e631b933b\",\"git_blob\":\"1e98cfa6f8e4c166a43970ba89d4c5be9a53a49a\"},\"full_type_assertions\":[]},\"P196.OriginalCountObserver.FirstHit89QueryData\":{\"bindings\":[],\"text\":\"import P196.OriginalCountObserver.FirstHit89QueryData\\n\",\"identity\":{\"bytes\":54,\"sha256\":\"962b8f04f95f2f887d536add19e587263f120e58dff1a34b5db7752b79df3d96\",\"git_blob\":\"f4b81f74320d67233b6d53f944e09b1779ec7e31\"},\"full_type_assertions\":[]},\"P196.OriginalCountObserver.FirstHit89InverseCertificate\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"source_directive\":\"#print axioms target_query_checked\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89InverseAudit.target_query_checked\",\"literal_typed_driver\":{\"bytes\":1619,\"sha256\":\"33b78b75887592c1ad60bbb4aef39f5fe5a1c0e552c2bc9241771b7e947028c0\",\"git_blob\":\"308d38544d6ecceb47b213e63a3c219112adf7ab\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"source_directive\":\"#print axioms query_of_full_signature\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89InverseAudit.query_of_full_signature\",\"literal_typed_driver\":{\"bytes\":1619,\"sha256\":\"33b78b75887592c1ad60bbb4aef39f5fe5a1c0e552c2bc9241771b7e947028c0\",\"git_blob\":\"308d38544d6ecceb47b213e63a3c219112adf7ab\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\",\"source_directive\":\"#print axioms full_signature_implies_four\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89InverseAudit.full_signature_implies_four\",\"literal_typed_driver\":{\"bytes\":1619,\"sha256\":\"33b78b75887592c1ad60bbb4aef39f5fe5a1c0e552c2bc9241771b7e947028c0\",\"git_blob\":\"308d38544d6ecceb47b213e63a3c219112adf7ab\"}}],\"text\":\"import P196.OriginalCountObserver.FirstHit89InverseCertificate\\n\\nnamespace P196.OriginalCountObserver.FirstHit89InverseAudit\\n\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalCountObserver.StageThirtyThreeCompactMachine\\nopen P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\nopen P196.OriginalCountObserver.StageThirtyThreeInverseCertificate\\nopen P196.OriginalCountObserver.FixedDepthTwoImageProjection\\nopen P196.OriginalCountObserver.FiniteFibreDecisionCertificate\\nopen P196.OriginalCountObserver.FirstHit89\\nopen P196.OriginalCountObserver.FirstHit89PrefixFamily\\n\\n\\nopen P196.OriginalCountObserver.FirstHit89FibreCertificate\\n\\ntheorem target_query_checked :\\n    test query0 (run nextFast hitTarget.pairs compactInitial) = true := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\\n\\ntheorem query_of_full_signature (w : Word)\\n    (hw : ∀ a, a ∈ w.pairs → a < 19)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    test query0 (run nextFast w.pairs compactInitial) = true := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature w hw he\\n\\ntheorem full_signature_implies_four (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    w ∈ weakWords := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four w hw he\\n\\n#print axioms target_query_checked\\n#print axioms query_of_full_signature\\n#print axioms full_signature_implies_four\\n\\nend P196.OriginalCountObserver.FirstHit89InverseAudit\\n\",\"identity\":{\"bytes\":1619,\"sha256\":\"33b78b75887592c1ad60bbb4aef39f5fe5a1c0e552c2bc9241771b7e947028c0\",\"git_blob\":\"308d38544d6ecceb47b213e63a3c219112adf7ab\"},\"full_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"header\":\"theorem target_query_checked :\\n    test query0 (run nextFast hitTarget.pairs compactInitial) = true\",\"command\":\"theorem target_query_checked :\\n    test query0 (run nextFast hitTarget.pairs compactInitial) = true := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.target_query_checked\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":99,\"sha256\":\"d2e635c791fc06de0e1886ff65ba27122bfa4e560305b9ea6132fa798c009591\",\"git_blob\":\"46cd4c80cb3242cd04fdc5c3c2abb81507cf4e04\"},\"command_identity\":{\"bytes\":188,\"sha256\":\"350994fdd8fc33f783fedeb845240fd442b9689168b3fa9356632062ac5bb1d2\",\"git_blob\":\"85b632595f5b93d9d838fc871211c50415cb354f\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature\",\"header\":\"theorem query_of_full_signature (w : Word)\\n    (hw : ∀ a, a ∈ w.pairs → a < 19)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    test query0 (run nextFast w.pairs compactInitial) = true\",\"command\":\"theorem query_of_full_signature (w : Word)\\n    (hw : ∀ a, a ∈ w.pairs → a < 19)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    test query0 (run nextFast w.pairs compactInitial) = true := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.query_of_full_signature w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":207,\"sha256\":\"59ca983202d497325dca5f720edde70bb487370570e837e3f4acc90e228f2eea\",\"git_blob\":\"d0dbf72f96b5b4ee6e1ba32f2b2a6c649cc9bb40\"},\"command_identity\":{\"bytes\":307,\"sha256\":\"196f460138c911ed4308c902b17ba3b3afc42dfe17e700c6d7a958fdd179f3e4\",\"git_blob\":\"5a89b28c2670751fc6b672cf587068ca02d99b10\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four\",\"header\":\"theorem full_signature_implies_four (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    w ∈ weakWords\",\"command\":\"theorem full_signature_implies_four (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) :\\n    w ∈ weakWords := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreCertificate.full_signature_implies_four w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":142,\"sha256\":\"e10c0c4aea5d3e0b346baf664862cce5667c17a62cb95ffbe93f833d01b71a65\",\"git_blob\":\"87399e6980157a2b2d2f8e6d0e9a3ac30329c632\"},\"command_identity\":{\"bytes\":246,\"sha256\":\"ad52f14926a88644e0937e149537b0bcac8df7fc9698672c150ba805519b3e3a\",\"git_blob\":\"d4c90d75534af0c7ef7b120dedc972465ba91cc9\"}}]},\"P196.OriginalCountObserver.FirstHit89FibreSeparation\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"source_directive\":\"#print axioms four_word_filter\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparationAudit.four_word_filter\",\"literal_typed_driver\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"source_directive\":\"#print axioms hit_target_full_fibre_singleton\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparationAudit.hit_target_full_fibre_singleton\",\"literal_typed_driver\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"source_directive\":\"#print axioms first_hit_counterexample\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit.first_hit_counterexample\",\"literal_typed_driver\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"source_directive\":\"#print axioms canonical_first_hit_counterexample\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit.canonical_first_hit_counterexample\",\"literal_typed_driver\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"source_directive\":\"#print axioms not_safe_history_singleton_safety\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"imported_wrapper_qualified_name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit.not_safe_history_singleton_safety\",\"literal_typed_driver\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"}}],\"text\":\"import P196.OriginalCountObserver.FirstHit89FibreSeparation\\n\\nnamespace P196.OriginalCountObserver.FirstHit89FibreSeparationAudit\\n\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\nopen P196.OriginalForwardImage\\nopen P196.OriginalCountObserver.CorrelatedPredecessors\\nopen P196.OriginalCountObserver.CorrelatedPredecessorEquality\\nopen P196.OriginalCountObserver.WeightedPrefixComputation\\nopen P196.OriginalCountObserver.RawPrefixProjection\\nopen P196.OriginalCountObserver.FixedDepthTwoImageProjection\\nopen P196.OriginalCountObserver.FirstHit89\\nopen P196.OriginalCountObserver.FirstHit89FibreCertificate (weakWords full_signature_implies_four)\\n\\n\\ntheorem four_word_filter (w : Word) (hw : w ∈ weakWords)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter w hw he\\n\\ntheorem hit_target_full_fibre_singleton (w : Word)\\n    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton w hw he\\n\\n#print axioms four_word_filter\\n#print axioms hit_target_full_fibre_singleton\\n\\nend P196.OriginalCountObserver.FirstHit89FibreSeparationAudit\\n\\nnamespace P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit\\n\\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\\nopen Agent107.FoldedTransducer\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine\\nopen P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)\\nopen P196.OriginalCountObserver.FixedDepthTwoImageProjection\\nopen P196.OriginalCountObserver.FirstHit89\\nopen P196.OriginalCountObserver.FirstHit89FibreSeparation\\n\\n\\ntheorem first_hit_counterexample :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧\\n    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧\\n    BadWord (width hitTarget) (columns hitTarget) ∧\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    ∀ v : Word, Ready v →\\n      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\\n\\ntheorem canonical_first_hit_counterexample\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2\\n    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧\\n      BadWord (width w) (columns w) ∧\\n      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample d q L hCan hRep\\n\\ntheorem not_safe_history_singleton_safety :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w)) := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\\n\\n#print axioms first_hit_counterexample\\n#print axioms canonical_first_hit_counterexample\\n#print axioms not_safe_history_singleton_safety\\n\\nend P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit\\n\",\"identity\":{\"bytes\":3492,\"sha256\":\"fcc63a561ce5ea47cb17b9f7b1f12763eff3d312d9e5b768ec9f286a1bf24023\",\"git_blob\":\"d44eb3a9db0acb8e5e2ecc848c5f65832cb19f6f\"},\"full_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter\",\"header\":\"theorem four_word_filter (w : Word) (hw : w ∈ weakWords)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget\",\"command\":\"theorem four_word_filter (w : Word) (hw : w ∈ weakWords)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":133,\"sha256\":\"4de3d430ed7d00142f164f5a3175458e9c92d2d84dbe3e5311f2724546d6c8f1\",\"git_blob\":\"6ca9a02de84bef52f3494e2b79dfe4332185590a\"},\"command_identity\":{\"bytes\":225,\"sha256\":\"7980b5a8c35b4f5bc15eeae9e8dd446ec5f4530e41504614e5f81ef68b0c399b\",\"git_blob\":\"efdfd089486cf64cf19a735aa2fc295ad6354eba\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton\",\"header\":\"theorem hit_target_full_fibre_singleton (w : Word)\\n    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget\",\"command\":\"theorem hit_target_full_fibre_singleton (w : Word)\\n    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)\\n    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton w hw he\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":187,\"sha256\":\"efaa48cc2f87b85f2c332562c99cc6deb063e64630e41da469d03337b2046d77\",\"git_blob\":\"f6ea05e20add151efa51a9d0a5c40a85cc731a7c\"},\"command_identity\":{\"bytes\":294,\"sha256\":\"4d43cba4d89fca0c386d131d69824384490374dbec4160187054af3af2c73330\",\"git_blob\":\"fc217b8bf3bb823e093fec79c94e8b7448e5453f\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"header\":\"theorem first_hit_counterexample :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧\\n    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧\\n    BadWord (width hitTarget) (columns hitTarget) ∧\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    ∀ v : Word, Ready v →\\n      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget\",\"command\":\"theorem first_hit_counterexample :\\n    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧\\n    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧\\n    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧\\n    BadWord (width hitTarget) (columns hitTarget) ∧\\n    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧\\n    ∀ v : Word, Ready v →\\n      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":464,\"sha256\":\"176fcb77d2452a8b7decb36516d605f8f8d2d72f84b15b10629facf03f9e613b\",\"git_blob\":\"5eedd145f5eb53d5f8b7037e3b4c41f26a62e155\"},\"command_identity\":{\"bytes\":561,\"sha256\":\"d704bfadde241517242ce6c6dbadc53ce1c61ff74129047a47530465564850bf\",\"git_blob\":\"75573fe98b99fbc725dfb6629fda18ec17017a5d\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample\",\"header\":\"theorem canonical_first_hit_counterexample\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2\\n    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧\\n      BadWord (width w) (columns w) ∧\\n      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w\",\"command\":\"theorem canonical_first_hit_counterexample\\n    (d q : Nat → Nat) (L : Nat)\\n    (hCan : Canonical 89 d L)\\n    (hRep : ∀ i, i < L → columnSum d L i = q i) :\\n    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2\\n    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧\\n      BadWord (width w) (columns w) ∧\\n      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample d q L hCan hRep\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":403,\"sha256\":\"de4be85073587cf93d1ec024c68a776a9a3c7d4787b147de5131a0b6d9ae8e38\",\"git_blob\":\"eff120318b71bc8ba8aa19f3398184d1dc07362a\"},\"command_identity\":{\"bytes\":526,\"sha256\":\"fefa86b609c28500384fb6cd7122a6e33eb0ca0749268ec7ba4a655f986ed3fd\",\"git_blob\":\"10d573687df3a87a8cf89aba7a666860c61253df\"}},{\"name\":\"P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"header\":\"theorem not_safe_history_singleton_safety :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w))\",\"command\":\"theorem not_safe_history_singleton_safety :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w)) := by\\n  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\",\"header_identity\":{\"bytes\":266,\"sha256\":\"c3a0899669fa113a9ce0ccae808c4100140fcfd3a21a8a6b4a80e3eb663e8421\",\"git_blob\":\"35e50eb05270e39c7644bd7d875566cfb2d30b1a\"},\"command_identity\":{\"bytes\":372,\"sha256\":\"85e5497fa6b5e1e34e8c5d7d0587895f93417a594a2a2f1e57c383c411a70361\",\"git_blob\":\"43144e0929f05ade1079a0208d2bc3d73ccc1cdd\"}}]}}")

SOURCE_REVIEW_SPEC = json.loads("{\"status\":\"SIX_EXACT_SOURCES_DISTINCT_COMPLETE_REVIEWS_CLOSED_NATIVE_PENDING\",\"selected_source_ids\":[\"b8793e9fed75c86dab6dc105d5de0cca80a4bb6e\",\"c842eb7d70e36df9323422fc58bc3d663440352f\",\"b37e9c8f027c62caea1303e2ff60627435e086c9\",\"317723ae45bcec0ee9ad1ebca71a80f36ed19e46\",\"8509c9be71558534f3da646b2010ff8261c9d106\",\"0e83e3138abd098a9586d01fefed7f1e11720399\"],\"rows\":[{\"source\":{\"bytes\":12230,\"sha256\":\"c1b7ce979aebd405a3e94cc9abb94f1e69c49f6e41cd221dc53af584480a07bc\",\"git_blob\":\"b8793e9fed75c86dab6dc105d5de0cca80a4bb6e\"},\"peer\":{\"bytes\":4046,\"sha256\":\"0a5cf7f85b18ead5695e25ba144e4963dacb44c6e04120cfa4967bb394f63c24\",\"git_blob\":\"3e98c9d14c78719762bda14218260330d8984fd3\"},\"status\":\"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING\",\"reviewer\":\"B581\",\"author\":\"B537\"},{\"source\":{\"bytes\":4285,\"sha256\":\"d0faf2bb5c56c7097e109c1d41c225619c9a8fc9de203115863c181ef5f68de0\",\"git_blob\":\"c842eb7d70e36df9323422fc58bc3d663440352f\"},\"peer\":{\"bytes\":3433,\"sha256\":\"eec39e484219e18920599eba8fbee84037e8f85f0c77f42da41f95fa0f1d22e3\",\"git_blob\":\"5fafdf34d432e9a15d6b4f08b2bc990c8d9f0d97\"},\"status\":\"SOURCE_REVIEW_CLOSED_NATIVE_PENDING\",\"reviewer\":\"Root\",\"author\":\"B581\"},{\"source\":{\"bytes\":661447,\"sha256\":\"d2563ed46c81e6232a7a7f57e9567bd86f75b7e3792e13c458c768196b78730b\",\"git_blob\":\"b37e9c8f027c62caea1303e2ff60627435e086c9\"},\"peer\":{\"bytes\":21399,\"sha256\":\"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841\",\"git_blob\":\"1b9ff6654980380c5876141d083e6739852d1416\"},\"status\":\"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING\",\"reviewer\":\"B581\",\"author\":\"B537\"},{\"source\":{\"bytes\":223508,\"sha256\":\"22bd2aa8487af1d1d9a00375b35d8caf8d738d2830ac19ebad0988bbb88f0a41\",\"git_blob\":\"317723ae45bcec0ee9ad1ebca71a80f36ed19e46\"},\"peer\":{\"bytes\":21399,\"sha256\":\"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841\",\"git_blob\":\"1b9ff6654980380c5876141d083e6739852d1416\"},\"status\":\"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING\",\"reviewer\":\"B581\",\"author\":\"B537\"},{\"source\":{\"bytes\":78253,\"sha256\":\"b35930954a5e4558af5b01aa9d235a7e04ce8c6e719fae39f9a45975030ea922\",\"git_blob\":\"8509c9be71558534f3da646b2010ff8261c9d106\"},\"peer\":{\"bytes\":21399,\"sha256\":\"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841\",\"git_blob\":\"1b9ff6654980380c5876141d083e6739852d1416\"},\"status\":\"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING\",\"reviewer\":\"B581\",\"author\":\"B537\"},{\"source\":{\"bytes\":45170,\"sha256\":\"dc65a7cb978ad8be98d40e23bf7b69fcad0db577f3ebd7e6776d5676abfb0a54\",\"git_blob\":\"0e83e3138abd098a9586d01fefed7f1e11720399\"},\"peer\":{\"bytes\":21399,\"sha256\":\"c1590369ae12ebc1cda628ca0a5ce6683cdf0de45af30a0d03dce42e731c4841\",\"git_blob\":\"1b9ff6654980380c5876141d083e6739852d1416\"},\"status\":\"CLOSED_DISTINCT_SOURCE_API_REVIEW_NATIVE_PENDING\",\"reviewer\":\"B581\",\"author\":\"B537\"}],\"whole_cover_API\":{\"bytes\":4722833,\"sha256\":\"66c0e9491e8145a2fdb54c1d5e777562457684c72aeadf608ba1053a067bbc5d\",\"git_blob\":\"42067a110faef37cf6e40ec975d1a70093ee0c39\"},\"whole_cover_route\":{\"bytes\":7674,\"sha256\":\"dde350dccdbb8058cbaec1bb2e825d4a97d2c4ab50298ee2433b314034e8d497\",\"git_blob\":\"f9afb0f33492f03e9930d9d7bd420be5466144a9\"},\"whole_cover_peer_API\":{\"bytes\":870914,\"sha256\":\"821f7d069688162dc6a2da029070047b7b94ea3147e4a7f95b5a98863e3e43a1\",\"git_blob\":\"a6db4e8250ae7643d11ba024eb534fc93fd44602\"},\"namespace_audit\":{\"bytes\":11481,\"sha256\":\"a2279bf077af4d601361dd5139624401c7e9e6906407ebd9a98292c7323e1c8d\",\"git_blob\":\"c0329a64cc6ec76aa14a77bf6bc687f65834ff34\"}}")

SUPPORT26_CATALOG_PIN = json.loads("{\"bytes\":98180,\"sha256\":\"2f21b8dba3802bc5188a39f58ad113f528358f2dca9ea1a6bd7117c40d2e1168\",\"git_blob\":\"b80ca55fef08829e27b4a5e3ba2246b51c8c155f\"}")

SUPPORT26_CONTROLLER_PIN = json.loads("{\"bytes\":426227,\"sha256\":\"317ef4f5947c91535355833dbc1f637ac89cd399959295ba9b9187870aad3955\",\"git_blob\":\"7a0ed453dbd053faef1ff4d9d327cff11ac5877d\"}")

HISTORY24_CATALOG_PIN = json.loads("{\"bytes\":1336017,\"sha256\":\"0b343e587e9ecf0d1e01d9e02ebb055eaeaeafbca1c16495f4a76fdbd7287cf9\",\"git_blob\":\"1396745ad15e58cefc98de2f6c03781c8828291d\"}")

HISTORY24_COMPILED_PROVIDER_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.CorrelatedPredecessors\",\"source\":{\"bytes\":26819,\"sha256\":\"f21347feef6db387e813c157d4cfe819e4a726f7eeec7de28337eb44d77a24b0\",\"git_blob\":\"d27f9d79fb4526557efda01c6de45736e71461f2\"},\"object\":{\"bytes\":931088,\"sha256\":\"c59aaed2944132a58a389156927e7d9ae913b85f7dd2ca2c38eb4f9a09b8f30a\",\"git_blob\":\"3b423b99f20914948c500779ee4a817144b742b6\"},\"imports\":[\"P196.OriginalForwardImage.Recognizer\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":931088,\"sha256\":\"c59aaed2944132a58a389156927e7d9ae913b85f7dd2ca2c38eb4f9a09b8f30a\",\"git_blob\":\"3b423b99f20914948c500779ee4a817144b742b6\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":64346,\"sha256\":\"7869c1b4f7107ac7f12f4a4f9a03755e3551446c5b270d1ac510d84c37f5ca66\",\"git_blob\":\"5c42677dbe629f1243390df9a643399abea0a1cd\"},\"root_adoption\":{\"bytes\":17577,\"sha256\":\"64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df\",\"git_blob\":\"d0d8b5dab46ea481adba287b530ef0f0c7099ac5\"},\"ordered_audits\":[\"P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff\",\"P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor\",\"P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor\",\"P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor\",\"P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer\",\"P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.CorrelatedPredecessors\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer\\n\",\"original_run\":53166572244,\"original_head\":\"63fc96f137a9ee4fa837b4d1bc541a48d05b684a\",\"original_job\":164638862245,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_MEASURED_SOURCE_REPAIR_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":10093,\"sha256\":\"e0044672973f091d566bd67f169b647ee0b777f2f313d9f9057104503bfaca55\",\"git_blob\":\"e3cff6b7fd3d05d0bc70f99b157bfa43dc09649d\"},\"original_binding_commit\":\"79ce72ef46e3f1667ae9544f73d2a547236fa991\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d27f9d79fb4526557efda01c6de45736e71461f2.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\",\"source\":{\"bytes\":10648,\"sha256\":\"23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3\",\"git_blob\":\"4574ec3d8d3a86efc5210b19c3714c761f57d780\"},\"object\":{\"bytes\":215656,\"sha256\":\"27f40fc565dffc730b296ad568378b9c5a296b4028aabd62c5b900e195e5e0e1\",\"git_blob\":\"40a98f2de2c4d7cf2ad7f5116a29da50b0eb6428\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessors\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":215656,\"sha256\":\"27f40fc565dffc730b296ad568378b9c5a296b4028aabd62c5b900e195e5e0e1\",\"git_blob\":\"40a98f2de2c4d7cf2ad7f5116a29da50b0eb6428\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":99434,\"sha256\":\"2757e7659dd461de6ac7f99ff3f758e9415a22e1a2436e8c2e5d414454ee78c5\",\"git_blob\":\"1ee619999266305ef55d506df6cbaf518b62f5b5\"},\"root_adoption\":{\"bytes\":17577,\"sha256\":\"64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df\",\"git_blob\":\"d0d8b5dab46ea481adba287b530ef0f0c7099ac5\"},\"ordered_audits\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.CorrelatedPredecessorEquality\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates\\n\",\"original_run\":53166572244,\"original_head\":\"63fc96f137a9ee4fa837b4d1bc541a48d05b684a\",\"original_job\":164638862245,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION\",\"original_binding_identity\":{\"bytes\":15336,\"sha256\":\"50baad13ec79398e4a9c5c59becea9147fd13f6519a497490364f15607bf0e48\",\"git_blob\":\"c19696a8b8d55c42d515bcd056d28b4238ee05ce\"},\"original_binding_commit\":\"4567b10ead04edfa70f62dfee75d85d49f17d89e\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4574ec3d8d3a86efc5210b19c3714c761f57d780.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.CarryParityFactor\",\"source\":{\"bytes\":2632,\"sha256\":\"fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e\",\"git_blob\":\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\"},\"object\":{\"bytes\":138056,\"sha256\":\"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4\",\"git_blob\":\"69282c4052d645096897003ce845112d5831c234\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":138056,\"sha256\":\"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4\",\"git_blob\":\"69282c4052d645096897003ce845112d5831c234\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":30712,\"sha256\":\"1d3c6de3f20c121c279a6383a27411c5209ba833dcb7048a0a77d1a130c73d11\",\"git_blob\":\"78ad3b0fbd2f9df75135c1c31da6701ce7b91073\"},\"root_adoption\":{\"bytes\":5504,\"sha256\":\"dea93594455bbc5a566b0ddb3558ce755df48da58b763fc153034559232135be\",\"git_blob\":\"c3627a0e905a39d44c826a5e6b9c657f623be31b\"},\"ordered_audits\":[\"Agent107.FoldedTransducer.CarryParityFactor.fixed_original_carry_counts\",\"Agent107.FoldedTransducer.CarryParityFactor.fixed_prefix_states\",\"Agent107.FoldedTransducer.CarryParityFactor.fixed_switch_separation\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.CarryParityFactor\\n\\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_original_carry_counts\\n\\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_prefix_states\\n\\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_switch_separation\\n\",\"original_run\":53162851845,\"original_head\":\"ed9444218e44558b3b67f83d81f4a1795b22e2b4\",\"original_attempt\":1,\"original_invocations\":1,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4783,\"sha256\":\"bba3485bbc018666e82eb6e34d0edd5b1477cdb07e2b8a613d8aa6095b91608c\",\"git_blob\":\"a2f579ff85d6df61aaa385354939188c0edc2409\"},\"full_binary_readback\":{\"bytes\":1418,\"sha256\":\"328ea5d0161df203f8517392e3fccdfe394ae5ece81cdc09bc6e5a32d507d5d6\",\"git_blob\":\"0e1d6f9eb3aac1c9a71074ec35f47daf51209e4d\"},\"raw_object_publication\":\"674365b576d4d96377f90caad768185ae1cc5ab7\"},{\"module\":\"P196.OriginalCountObserver.FixedDepthTwoBase\",\"source\":{\"bytes\":80732,\"sha256\":\"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25\",\"git_blob\":\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\"},\"object\":{\"bytes\":10125696,\"sha256\":\"957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73\",\"git_blob\":\"c5631b30a3d4e70335f256831aae951725ce3140\"},\"imports\":[\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1062,\"sha256\":\"073f8b15f929fe27ac1f13e2bc165faa7ccff013dd75c1e5fd8de949a28328d6\",\"git_blob\":\"c6bcd3fb5c3f2265cef0f496a7fe22a25a041703\"},\"payload\":{\"bytes\":2337224,\"git_blob\":\"fe130bd858902d5220a9199959874dad510237e6\",\"sha256\":\"292832590f2093d244d6ab2b8c9e30efc932dc7147c5c65c0eddf269db63cd00\"},\"maximum_decoded_bytes\":10125697},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":108479,\"sha256\":\"66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7\",\"git_blob\":\"85c58868786132c25f2b0c821902bd7820fd2c9b\"},\"original_receipt\":{\"bytes\":108479,\"sha256\":\"66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7\",\"git_blob\":\"85c58868786132c25f2b0c821902bd7820fd2c9b\"},\"root_adoption\":{\"bytes\":21275,\"sha256\":\"d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e\",\"git_blob\":\"cfdf42434a16571024baa7395ce68ef7ea2ff844\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedDepthTwoBase.observer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FixedDepthTwoBase\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoBase.observer\\n\",\"original_run\":\"53192185183\",\"original_head\":\"63bde8be6331babdc23a702813b3567f464e534c\",\"original_job\":\"164719864448\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9367,\"sha256\":\"846d4c08c097c34f4f7b16bef78e9f800a516c118622cc6e4a5f9c8d31b33d7f\",\"git_blob\":\"fbe76938ff7a0d0b1f4d89486eb9da81ff742fcb\"},\"original_binding_commit\":\"d869115f6e264e489775b71a73ed6ea73043b293\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/19bfc1854a431c69ebbdcf9b2ad136c38cacedc4.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":5446,\"sha256\":\"67e9609ef12427ea6e78b7540d97c6216e163ecaacfbe5607253db76c7aef239\",\"git_blob\":\"67b5c794ca91c6cf188d9677b471c9c2ef0c957b\"},\"full_binary_readback\":{\"bytes\":1420,\"sha256\":\"591b49bf145962e72494b10f94d22799ed39e50e89ef1a61fcb620474a01df10\",\"git_blob\":\"0119f92aa7958cc2d9e03bc8bda049e30606ef40\"},\"raw_object_publication\":{\"ref\":\"dc040f517ef9564f4b63f8b52bface369bff57ad\",\"path\":\"research/checkpoints/original196-fixed-depth-two-base-object-once-zlib-transport01/object/c5631b30a3d4e70335f256831aae951725ce3140.olean.zlib\",\"transport_kind\":\"BOUNDED_ZLIB_GIT\",\"raw_Git_available\":false}},{\"module\":\"P196.OriginalCountObserver.RawPrefixProjection\",\"source\":{\"bytes\":15270,\"sha256\":\"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8\",\"git_blob\":\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\"},\"object\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"}},\"status\":\"ORIGINAL_PASS_COPIED_BYTE_EXACT\",\"qualified_receipt\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"original_receipt\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\",\"P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.RawPrefixProjection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\\n\",\"original_run\":\"53201141309\",\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9869,\"sha256\":\"b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678\",\"git_blob\":\"b4deb5a471529211f263bcc0ad2d8468b0cecbf2\"},\"original_binding_commit\":\"ab6ec3595307e98fad1fc2295c7cb64d1c3185ec\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ebc1388c7ac2776911ea7f8224180d89d18bf9fb.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4855,\"sha256\":\"254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d\",\"git_blob\":\"ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b\"},\"full_binary_readback\":{\"bytes\":1802,\"sha256\":\"1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a\",\"git_blob\":\"3adfe438f2f960f3c86f9e96ef0fecee70323688\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/raw_projection/object/3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2.olean\",\"payload\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"}},\"evidence_key\":\"raw_projection\"},{\"module\":\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"source\":{\"bytes\":48078,\"sha256\":\"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\"git_blob\":\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"},\"object\":{\"bytes\":5414912,\"sha256\":\"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\"git_blob\":\"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"},\"imports\":[\"P196.OriginalCountObserver.RawPrefixProjection\",\"P196.OriginalCountObserver.FixedDepthTwoBase\",\"P196.OriginalCountObserver.CarryParityFactor\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1072,\"sha256\":\"6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42\",\"git_blob\":\"0c6dbbabc5538c5f3dc65d7db1341ef82d11686e\"},\"payload\":{\"bytes\":1241827,\"sha256\":\"512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6\",\"git_blob\":\"5853b497609c1f4a5b0a177aaccf84c6ffdc568f\"},\"maximum_decoded_bytes\":5414913},\"status\":\"ORIGINAL_PASS_COPIED_BYTE_EXACT\",\"qualified_receipt\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"original_receipt\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FixedDepthTwoImageProjection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\\n\",\"original_run\":\"53201141309\",\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":18605,\"sha256\":\"b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252\",\"git_blob\":\"0c4100818d42d0c65e29e207373818a7d8a00267\"},\"original_binding_commit\":\"6f173fe1f31ceba760c43f0ef612bcb0a8bc45ed\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":5512,\"sha256\":\"83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d\",\"git_blob\":\"20b3c77f405f71005e059885b7dc43dc1dd3156b\"},\"full_binary_readback\":{\"bytes\":2149,\"sha256\":\"c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7\",\"git_blob\":\"6168115d83c5df27e73c7d776bfbe00493696243\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/image_projection/object/6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb.olean.zlib\",\"payload\":{\"bytes\":1241827,\"sha256\":\"512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6\",\"git_blob\":\"5853b497609c1f4a5b0a177aaccf84c6ffdc568f\"}},\"evidence_key\":\"image_projection\"},{\"module\":\"P196.Original196FirstCountFourModEleven\",\"source\":{\"bytes\":12310,\"sha256\":\"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2\",\"git_blob\":\"1da8e621ef4539a14761c2170cda665835745d38\"},\"object\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"policy\":{\"bytes\":11485,\"sha256\":\"747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b\",\"git_blob\":\"e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34\"},\"original_receipt\":{\"bytes\":44499,\"sha256\":\"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7\",\"git_blob\":\"48ecd45487fb9ac6e7d98e9e64367f704e64fe35\"},\"Root_adoption\":{\"bytes\":26023,\"sha256\":\"40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e\",\"git_blob\":\"851494979059adae0eb3180c4572c0d0113328e4\"},\"physical_readback\":{\"bytes\":1527,\"sha256\":\"52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857\",\"git_blob\":\"2d17ad67101704341a2825fb4587bcf3be7bc5df\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}},{\"module\":\"P196.Original196ModElevenHistoryDomain\",\"source\":{\"bytes\":3436,\"sha256\":\"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2\",\"git_blob\":\"9a24550d2de2a7721d012966a395d3d244a88d6b\"},\"object\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"},\"imports\":[\"P196.Original196FirstCountFourModEleven\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"original_receipt\":{\"bytes\":77150,\"sha256\":\"304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063\",\"git_blob\":\"e54c8bae590c1fc51a758b833af62016b989a28c\"},\"Root_adoption\":{\"bytes\":20553,\"sha256\":\"765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96\",\"git_blob\":\"d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9\"},\"transport_receipt\":{\"bytes\":4784,\"sha256\":\"a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46\",\"git_blob\":\"6ce9cc4122f50634c125345ef5e89ce256dd5979\"},\"transport_reconstruction\":{\"bytes\":2299,\"sha256\":\"ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2\",\"git_blob\":\"381d69ca92a65b09cbc65baf28b03e628b7718c8\"},\"physical_readback\":{\"bytes\":1630,\"sha256\":\"65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d\",\"git_blob\":\"c651ca507d3bbdf3b4f7e298322b3ac22ef7818d\"},\"original_source_invocations\":1,\"raw_object_available\":true,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\",\"source\":{\"bytes\":15368,\"sha256\":\"decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f\",\"git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\"},\"object\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"},\"imports\":[\"P196.OriginalForwardImage.TransducerLists\",\"P196.Original196ModElevenHistoryDomain\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"policy\":{\"bytes\":25731,\"sha256\":\"83067f209d34b4456d2277f99a06cc7e69c009eb2b565cadc9ec225171eeac25\",\"git_blob\":\"a051811d3fda2716ed51a16ae6607a7edb166637\"},\"original_receipt\":{\"bytes\":61581,\"sha256\":\"0d6669a2da496f83c8481369b920e313473d1a74f77af63cda5041663c8cbd94\",\"git_blob\":\"b5ef7e493345401a47a77b774b2dbf7ed9b340d9\"},\"Root_adoption\":{\"bytes\":19510,\"sha256\":\"6bf03ea6aa14606726f8c280feaf9bf73408a9ecf7833cf64aa1f37be402fefe\",\"git_blob\":\"ea1740b1a54e353dfa769c006948e8e2268035ed\"},\"original_creation_custody\":{\"bytes\":98703,\"sha256\":\"83dbd94bdc729c467df62d88d0a56c59cc05a3bcc48bd3d375f091c03221ad0d\",\"git_blob\":\"5898ecd154bfc202433b45cd24bb00e3e78948cb\"},\"original_raw_admission\":{\"bytes\":3989,\"sha256\":\"5174da959f9a2b37f95ad660d1d7a5355a01ad44283dd1e8bf35ef06f0ac7118\",\"git_blob\":\"7e5a9e4a333b7d93431bdca2a4fa450761c41b61\"},\"transport_receipt\":{\"bytes\":4900,\"sha256\":\"f83df6be189305250a8fbb2286f94761d3dd908c437d7b119d15c55a28428670\",\"git_blob\":\"f4058e408499adfbc51d67b99e2421fe25a1a762\"},\"physical_readback\":{\"bytes\":1744,\"sha256\":\"ac5c4a4bde80a09e360cc2763871b84d67bf784b0ed7b984f0a98edc2056319f\",\"git_blob\":\"a5ab246f861886c7b6317d18eea5b180ac1ec78c\"},\"materialization\":{\"bytes\":1803,\"sha256\":\"0d9e588473b5a25d5e6d3624b7b8e0cc1fd468fb3d8f314624e4dad87f4a25b1\",\"git_blob\":\"b4969ae94cc40ede100f1a421c7c4db7a013cb49\"},\"original_source_invocations\":1,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\",\"source\":{\"bytes\":23731,\"sha256\":\"987aff4272e42cea4413dada17a4793b5baa073d42802fe6938ee5d8293ec845\",\"git_blob\":\"039d278a466d6a2187e24bd19e49291d6eb5d022\"},\"object\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"root_adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_run\":\"53251953940\",\"original_job\":164911037124,\"original_head\":\"99a2a54baeb27bbf9f7f30f06142b7ec0b9da615\",\"original_target_index\":1,\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.inverseRows\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre39\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivors8\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre_lengths\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_19\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_20\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_21\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_22\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_23\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_24\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_25\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_26\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_27\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_28\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_29\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_30\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_31\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_32\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_33\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_34\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_35\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_36\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_37\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_38\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_19\"],\"imported_full_type_driver\":{\"bytes\":18230,\"sha256\":\"762e9b7d3155fc21efa11b628bb15bd2aa6a8ff745ab5ad9125060bd2cb90250\",\"git_blob\":\"63168e77aabcd7f8e06496736d3c32b042c404f9\"},\"original_manifest\":{\"bytes\":99346,\"sha256\":\"6fadc917b9e9946b16d3087034f8f6f6f6df03c3e5ff961545c07d87bb712aa8\",\"git_blob\":\"d072f7165a6cdd42d908efbb73d6cd96b8e0718b\"},\"original_source_catalog\":{\"bytes\":277427,\"sha256\":\"3a6ff8e92f5cebc3bcfda85c075a5d825a358fbf4436b9c627eec376f94b59da\",\"git_blob\":\"962c70005d9ef69ac1594f3299343a756b3e1b22\"},\"original_provider_catalog\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"original_creation_custody\":{\"bytes\":91449,\"sha256\":\"181dbf7492ed1efaff5b9e3d7de7fd84a053dabd1d50a494fcd365319202afcc\",\"git_blob\":\"3b0a4a5feb9f3db7a81a050cbc09411c8fc1b115\"},\"original_actual_authority\":{\"bytes\":278523,\"sha256\":\"f374fd39216c9c4a6d7a9514e72e35bfe6e463537734dde5e30f75de067cfe56\",\"git_blob\":\"6403fcd701e4acca6df9dd449acf04c71ee1815d\"},\"original_summary\":{\"bytes\":72162,\"sha256\":\"a32bd12c67b83e3f4955131b47d13349f2ff0fdd5a0d39030f0b5fd0693990a0\",\"git_blob\":\"f097bb839993ddece5c4d97677033351987bf2ff\"},\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4864,\"sha256\":\"a59f73bd2d5c3029d974d73fa424c6e1f07b9c1606ccee5c614a2e49333daf6c\",\"git_blob\":\"ccb0fc9e634cf8f7304c8d6a4dca86b443cec33b\"},\"physical_readback\":{\"bytes\":999484,\"sha256\":\"7b6a8ab4359c11e44c011a90448d078e3089a61367c356e670c6f5206dc62aa4\",\"git_blob\":\"88368b0e444c1af9dc083f353119cc2462ea917d\"},\"materialization\":{\"bytes\":9070,\"sha256\":\"d5185a298188080b74973b5d336d87c1043a7e44d8b58e7a02a64f6641e77d4b\",\"git_blob\":\"34d39642a0e51b191e54ac31257c482e992a81c7\"},\"physical_path\":\"research/checkpoints/original196-h10-part01-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart01.olean\",\"physical_commit\":\"80abb7663798448a371d9873016163e4f93377f9\",\"original_transport_manifest\":{\"bytes\":2936,\"sha256\":\"e3582f060e37aa5ccad9de3e7aab80107e15cc550dd83fcc9dc0c0c5a9d71ea9\",\"git_blob\":\"2da9eaed4ab9295161e3df09f5be00e206f37152\"}},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":92756,\"sha256\":\"2d4bb35ce55f2302368bd7eb25c1faead0f480e370173e419c63d33711fbabb6\",\"git_blob\":\"e8304087bb89b31b21d83895c612c779cf2c1020\"},\"root_adoption\":{\"bytes\":16775,\"sha256\":\"4393e5395016d950e4b05c47b9faccb19a7e5401694fb65676ff4277c6dc0690\",\"git_blob\":\"c9471d4215302b48b17027130192760c2092e1f8\"},\"original_run\":\"53261967487\",\"original_job\":164942825737,\"original_head\":\"e96851ddb4226b8eac6f911dfb5a90324e5f6d70\",\"original_target_index\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_mem\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivor_has_third_history\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_domain_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.literal196_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.canonical_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.mod_eleven_ready_step\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.validPredecessors\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.valid_predecessors_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenHistory\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.historyCheck\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_check_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_ready\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_original_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_supplies_third\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_false_from_parent_cover\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_true_from_parent\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_000\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_001\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_002\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_003\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_004\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_005\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_006\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_007\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_008\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_009\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_010\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_011\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_012\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_013\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_014\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_015\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_016\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_017\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_018\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_019\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_020\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_021\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_022\"],\"imported_full_type_driver\":{\"bytes\":9849,\"sha256\":\"88bebab9486488212b62d7fbd5adce69c48fe91b57408803b2c15f4d5d973e6c\",\"git_blob\":\"6feac4081b56b35cf1516c34982faca00735d12f\"},\"original_manifest\":{\"bytes\":109233,\"sha256\":\"c9f22f7dd4016e581cf8b25f86e160848f7284cfd2686ea5929e08ce674ffb5a\",\"git_blob\":\"317da2d8fce9dae1532618722de7e8a65e080021\"},\"original_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"original_provider_catalog\":{\"bytes\":301209,\"sha256\":\"085b26072787c4cb109c848de94a108339cf9af265ce2ee26ca6341099886c57\",\"git_blob\":\"7aa498c7a137951ce42c31d7767a410d869227d6\"},\"original_actual_authority\":{\"bytes\":1547575,\"sha256\":\"52fb61e32b1997d0b03509cdbb15adebdaec78a1f1595c5ef8fb63bc93c91bac\",\"git_blob\":\"53dcac1b0b298a96fe8bc8774b7c949c26916075\"},\"original_summary\":{\"bytes\":117474,\"sha256\":\"4f5f83abf6d28de2e5a6095cbbc4fe7b47ffc395cd0073aa8837202966570762\",\"git_blob\":\"1981fd8f99eeb817c337c8d61faf3d7aa7f6d8e7\"},\"original_binding\":{\"bytes\":11232,\"sha256\":\"fa69dcca922990f633c12e1f7efd829ee9ea235101952996f8d65e292904b06a\",\"git_blob\":\"2db7133c1ac338b10f9df5358169fe4719d06edc\"},\"original_binding_commit\":\"4bd78f5bd22cb3e182b5cd11d241adfc625b566c\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4875,\"sha256\":\"7a2001a0cd78ad669d189f3a4fb483106061cb94a1a115b3dc9135e628ecad43\",\"git_blob\":\"d405c624e3f96e3752354b365926aea38df816e1\"},\"physical_readback\":{\"bytes\":760577,\"sha256\":\"5655b769f41890b4da3f9db5c0c78e51130e7bab149752ffadd9c1352a765ea5\",\"git_blob\":\"3e9f08cb856f04ffd6683c213331af2697ec3a9e\"},\"materialization\":{\"bytes\":6697,\"sha256\":\"d3913d84db5bcfea5ea43e219d1cadb92a401afaa3668e20772eb0182be617f1\",\"git_blob\":\"46f66f07d8d4e330e0ca7da6c622b0ef6779f7f5\"},\"physical_path\":\"research/checkpoints/original196-h10-part02-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart02.olean\",\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"original_transport_manifest\":{\"bytes\":2941,\"sha256\":\"208374292616a0701a16c87bb6056b6673adb90f95a6bde9c52f3db2b54d4e45\",\"git_blob\":\"1ec0bcf4428d40730bafa92efa98691f892d243d\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"object\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_run\":\"53272308018\",\"original_job\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_target_index\":3,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_names\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_driver\":{\"bytes\":1910,\"sha256\":\"569c3a8775050daaef551a80aaa02ed86327445643dc61a44471ffc0345bb335\",\"git_blob\":\"7d7874b8316e0837673e6b764a835dd6f57dbb30\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"original_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"original_binding\":{\"bytes\":10423,\"sha256\":\"62488eb2ed77fa27f479341065b909131c29bbc0978606ede728755d995f6d66\",\"git_blob\":\"ef24614320f104e52445576f1821a153a50849a0\"},\"original_binding_commit\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4837,\"sha256\":\"4902a90235a7135c21facbe7dac5e6facbb0386e13680b8976ba8b8f16a7bd32\",\"git_blob\":\"442a9e15d77f5a55c328acbdf5b488f4917fe529\"},\"physical_readback\":{\"bytes\":1099261,\"sha256\":\"9ba7b4217df98b05ce65a569ed931ca5d2e052af5cc68a51460a9d0a8fe37e53\",\"git_blob\":\"488f728554720f5afba657f8f2971dd8752d2ca8\"},\"materialization\":{\"bytes\":9113,\"sha256\":\"f417dd2c78fb5eada4cda508b7bf04d7450246f8ee5fbdfedae4c27d49eef42e\",\"git_blob\":\"c399f96cb8007aee9752285bcbd0697fcc5655d0\"},\"physical_path\":\"research/checkpoints/original196-safe-ancestry-object-once-transport01/object/P196/OriginalCountObserver/HistoryTenBadSafeAncestry.olean\",\"physical_commit\":\"7ccffe993210b95114e8db7dbed0472a6383fc24\",\"original_transport_manifest\":{\"bytes\":2913,\"sha256\":\"d4e5e045c0a75e724a9825df5371f1143a33fe78fbb21da23b433c0077bc6262\",\"git_blob\":\"ad2431171f0d2227edb2e7fedc9b794b58acb53f\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}]")

LITERAL89_PROVIDER_SPECS = json.loads("[{\"module\":\"P196.Foundations.LychrelDigitSums\",\"source\":{\"git_blob\":\"8a865176625283648a8a20dd2411ed77670eb0a2\",\"bytes\":218799,\"sha256\":\"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57\"},\"object\":{\"bytes\":13922984,\"git_blob\":\"63f80c5d3211e3835241337b7622593246519fb3\",\"sha256\":\"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4\"},\"imports\":[\"Std\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1191,\"sha256\":\"da4a8eb5eb411e6cdf23a6c96d867c450cfac6d2ad3a6d0948412304ce238eef\",\"git_blob\":\"d5a201c7e0d15f6f522e3f722c53236267468207\"},\"payload\":{\"git_blob\":\"2872ff56eb3ebb460810ea86a150f475adc8d97a\",\"bytes\":4623361,\"sha256\":\"c231dd4b9d490066458d1a632fb34619b6439cbee68ee08dde7e19e5890f3e14\"},\"maximum_decoded_bytes\":13922985},\"canonical_provider_index\":1,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":23502,\"git_blob\":\"70e148b30dbec20262793ff71421e93ea1dc87a8\",\"sha256\":\"f191489d9a0550ce9939bc926e186b2bf9d9236c5f325b3c9f2fdffd203fd67e\"}},{\"module\":\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\",\"source\":{\"git_blob\":\"7742b0b922e0e2de96fa9fba46253f11d211bac2\",\"bytes\":3209,\"sha256\":\"2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014\"},\"object\":{\"bytes\":360240,\"git_blob\":\"9fbc6057e834119daa7e89f4c6dfc5c60e35da1b\",\"sha256\":\"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878\"},\"imports\":[\"P196.Foundations.LychrelDigitSums\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":360240,\"git_blob\":\"9fbc6057e834119daa7e89f4c6dfc5c60e35da1b\",\"sha256\":\"b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878\"}},\"canonical_provider_index\":2,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":2068,\"git_blob\":\"af5874705c1e3bf2c3b6799a0c0ae073a6af76bc\",\"sha256\":\"a1503a5ac36c61321310a2dc76c9ba3264b202feed732b0203064d174e4c16ca\"}},{\"module\":\"P196.Agent107FoldedTransducer.Agent107TransducerPath\",\"source\":{\"git_blob\":\"c7405852744dc641967344df5da46c808046bad2\",\"bytes\":7538,\"sha256\":\"9ac8ba4160445966507951b6f3d2d5b5c4bae6af12d4c87d2f6ecb8ac170614b\"},\"object\":{\"bytes\":505216,\"git_blob\":\"1c7d1356cdfb7b3c223c9b3fbe54497d235596ae\",\"sha256\":\"677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":505216,\"git_blob\":\"1c7d1356cdfb7b3c223c9b3fbe54497d235596ae\",\"sha256\":\"677d5bafd442a9d3bcec311ab38a0bd2431a7e16c6f5054b9377ef28b233560d\"}},\"canonical_provider_index\":3,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":3713,\"git_blob\":\"2c21c534afc58e41b174cb9f6798710b7bce2dee\",\"sha256\":\"5276be9f4354a4e9ae6b77f0fbe8329d4fc6dc376c75230cecd96e685103c2e8\"}},{\"module\":\"P196.Agent107FoldedTransducer.Agent107TransducerInput\",\"source\":{\"git_blob\":\"3d8a1f4a7d7b6c28a82c800b622e1dfec2bbced2\",\"bytes\":6323,\"sha256\":\"2f0b66f70930d2a8550bded0ff38ae0749d03e40d9a296d9ab2cc6d3a581d687\"},\"object\":{\"bytes\":415656,\"git_blob\":\"645a320cfdedfe1fd4b727122841439215fbaa7a\",\"sha256\":\"a58b2b08e7ba48f2c1a5440ec24a32060e177e64ffb94b0eb1fde539166d798b\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerPath\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":415656,\"git_blob\":\"645a320cfdedfe1fd4b727122841439215fbaa7a\",\"sha256\":\"a58b2b08e7ba48f2c1a5440ec24a32060e177e64ffb94b0eb1fde539166d798b\"}},\"canonical_provider_index\":4,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":4197,\"git_blob\":\"ee85de0d406fa602ff9a4ddf805bfa6bf104f936\",\"sha256\":\"d3c6819dcc43a85bae8564e03227e87e51868d3b6b10bda35fafdee3d84dbbc5\"}},{\"module\":\"P196.Agent107FoldedTransducer.Agent107TransducerOutput\",\"source\":{\"git_blob\":\"377db9fe9000bb12d373e543c10f0dbcbd52c2d7\",\"bytes\":7671,\"sha256\":\"8edcf8ae2671d4c65a0835a2b9d3c7050e8e305161e6f755559a2b079ccaeb26\"},\"object\":{\"bytes\":749376,\"git_blob\":\"d0f0c92c2e96705e6774a7e4051640fc63fe3a1b\",\"sha256\":\"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerPath\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":749376,\"git_blob\":\"d0f0c92c2e96705e6774a7e4051640fc63fe3a1b\",\"sha256\":\"e2194636324e16afcb7bf7c64c8381d9a771a2525b0dfdf4a1b387672569997b\"}},\"canonical_provider_index\":5,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":2710,\"git_blob\":\"ea93193a48b70a555312c32f31e4f0e43e56bce5\",\"sha256\":\"a30dfb1f9d302e085b63fa5741155158fdc644eaee3cfd69d24774bb047e0317\"}},{\"module\":\"P196.Agent107FoldedTransducer.Agent107TransducerTablesData\",\"source\":{\"git_blob\":\"a6a89976186fb34f7082d3cf6e5549f718216f6e\",\"bytes\":47385,\"sha256\":\"5b8809a97a6257d4eb692b40dd49927afb7483c1f7fcd87a3fbb2dffe3762b35\"},\"object\":{\"bytes\":2103728,\"git_blob\":\"7b2dc138bda36021346b5bc2236f75ccb672b9f1\",\"sha256\":\"1b75111632baaf905d54461ee4eae86c5a74b07abc4dfdbf373452a258ddd6c8\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":2103728,\"git_blob\":\"7b2dc138bda36021346b5bc2236f75ccb672b9f1\",\"sha256\":\"1b75111632baaf905d54461ee4eae86c5a74b07abc4dfdbf373452a258ddd6c8\"}},\"canonical_provider_index\":6,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":2085,\"git_blob\":\"6e5af862d1f4e56d39df58715c6e177887862902\",\"sha256\":\"0f6a306858ef3cb207b7438ac1ba731eac483fbd1fb6a7952fe2b085e35a73a0\"}},{\"module\":\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA\",\"source\":{\"git_blob\":\"7754304e87fa3d9c6741827abca2c1e10de7c838\",\"bytes\":2794,\"sha256\":\"61e9e59e42027e4557a9a5a2d3fffad05320c30865766cd3fca277c27037260a\"},\"object\":{\"bytes\":107344,\"git_blob\":\"eb5b35027aee50b3e1c285bd969b392d79603970\",\"sha256\":\"f95815059a1c284bdead6685ab108f0c07eb6d55c01aa54fd0db60f021517d08\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerOutput\",\"P196.Agent107FoldedTransducer.Agent107TransducerTablesData\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":107344,\"git_blob\":\"eb5b35027aee50b3e1c285bd969b392d79603970\",\"sha256\":\"f95815059a1c284bdead6685ab108f0c07eb6d55c01aa54fd0db60f021517d08\"}},\"canonical_provider_index\":7,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":2687,\"git_blob\":\"824715dde3e8fea88fd5685a8cb227bafd137e7f\",\"sha256\":\"e581d842ebaec051cc5b698b2f9ca834e7fa05cad48ccc6394e1fd7317e05d1a\"}},{\"module\":\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\",\"source\":{\"git_blob\":\"e2f8778a589af0f6ff302d2490cbb5a00c8d3ade\",\"bytes\":8142,\"sha256\":\"b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150\"},\"object\":{\"bytes\":280296,\"git_blob\":\"991117fb8acf87706cff0ff42e7723cde178c480\",\"sha256\":\"ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63\"},\"imports\":[\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":280296,\"git_blob\":\"991117fb8acf87706cff0ff42e7723cde178c480\",\"sha256\":\"ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63\"}},\"canonical_provider_index\":8,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":6906,\"git_blob\":\"ba10f948cd4b50e44cd1cd006d2781bea64f2013\",\"sha256\":\"6b092bbb5cc85e99836e0071c318d9825f4a782d102a97ffb4962965332edf90\"}},{\"module\":\"P196.OriginalArithmeticGuard.Numeric\",\"source\":{\"git_blob\":\"fc28b55eeba930a908f10acdf017c1641eb97929\",\"bytes\":16068,\"sha256\":\"500bf1455fc15f64879ea199c5313662287d62ac51b4752935843d9cc4e6d69a\"},\"object\":{\"bytes\":1707016,\"git_blob\":\"14a29757ad4c914a4e344d8d19abb9880d16544b\",\"sha256\":\"9c8c23dd6f2f28b261b1c55a5d6490f37f233c1132483700a9f4a766bcb13b12\"},\"imports\":[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1707016,\"git_blob\":\"14a29757ad4c914a4e344d8d19abb9880d16544b\",\"sha256\":\"9c8c23dd6f2f28b261b1c55a5d6490f37f233c1132483700a9f4a766bcb13b12\"}},\"canonical_provider_index\":9,\"canonical_status\":\"EXACT_PRIOR_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":7245,\"git_blob\":\"c326e97a838def2901e1a0dd794b72895e6764b8\",\"sha256\":\"172f99e3cdbc47f70127604b2e979bcf48dea92b6f0134430eecbda77d7eb141\"}},{\"module\":\"P196.OriginalForwardImage.TransducerLists\",\"source\":{\"git_blob\":\"7943a1ed61ec544abbcfd7c6c8d3f7c9934bb51e\",\"bytes\":11120,\"sha256\":\"dec0e3260222c99bc96ca742eee3f62c0c57d7f07e3de283c3a8f982a03adea3\"},\"object\":{\"bytes\":470864,\"git_blob\":\"f764590cf6e6ce840c620a326e0f0ebc9ef6aa7c\",\"sha256\":\"b5952dc7720e29a897ace5fa6ff14ebe9912c938fafed1e9dcf4c4d371459d10\"},\"imports\":[\"P196.OriginalArithmeticGuard.Numeric\",\"P196.Agent107FoldedTransducer.Agent107TransducerInput\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":470864,\"git_blob\":\"f764590cf6e6ce840c620a326e0f0ebc9ef6aa7c\",\"sha256\":\"b5952dc7720e29a897ace5fa6ff14ebe9912c938fafed1e9dcf4c4d371459d10\"}},\"canonical_provider_index\":10,\"canonical_status\":\"EXACT_ORIGINAL_GUARD4_PASS_RESTORED_ORIGINAL_GUARD6\",\"qualified_receipt\":{\"bytes\":6154,\"git_blob\":\"7a63aa07858dfeda69b45fb2d5dfbc7c9e436eff\",\"sha256\":\"be55758166e6bea60c9e6624e2c48a87a87a58b29ab03fc8d8a183152c8a9bac\"}},{\"module\":\"P196.OriginalForwardImage.FiniteNFA\",\"source\":{\"git_blob\":\"17176b4bdfd78391adb319c1f1188b84f23479ec\",\"bytes\":7935,\"sha256\":\"fb56c4cdfcc1922b932a388e40c9599301e81ec0194d6cb42a851ba8e3322f3e\"},\"object\":{\"bytes\":293552,\"git_blob\":\"f61e716a7151fae22bf64666023254f5606672d4\",\"sha256\":\"8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d\"},\"imports\":[\"P196.FoldedDFAMonitor.FinitePrefixCertificate.Core\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":293552,\"git_blob\":\"f61e716a7151fae22bf64666023254f5606672d4\",\"sha256\":\"8aaabdae51473a081f69656a01a738638a6a2925df1572d3d2c9f711f854a17d\"}},\"canonical_provider_index\":11,\"canonical_status\":\"ORIGINAL_GUARD5_SOURCE_PASS_SAME_OBJECT_GUARD6_CORRECTED_IMPORTED_TYPES_PASS\",\"qualified_receipt\":{\"bytes\":8164,\"sha256\":\"c0319841948888a009f1849baaa39adf38b5239de2d66cd671af328241a46ed0\",\"git_blob\":\"3719249ed96bb85169782ec939e2d8b607e8cb1c\"}},{\"module\":\"P196.OriginalForwardImage.Recognizer\",\"source\":{\"bytes\":10559,\"sha256\":\"0ae33208fc15a97436d77adedcc785f73903a7434cba92a0be2d41dbcdc0efcd\",\"git_blob\":\"fc449d9439d46150ef53831c387c9193625c0b7a\"},\"object\":{\"bytes\":444480,\"git_blob\":\"2def6d446b163c7b7e7bd3e2821e42cde89f759f\",\"sha256\":\"44646efd1b8de7604b53fc0333670f63057739d5783a7883488cd17a8d8aa3b5\"},\"imports\":[\"P196.OriginalForwardImage.FiniteNFA\",\"P196.OriginalForwardImage.TransducerLists\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":444480,\"git_blob\":\"2def6d446b163c7b7e7bd3e2821e42cde89f759f\",\"sha256\":\"44646efd1b8de7604b53fc0333670f63057739d5783a7883488cd17a8d8aa3b5\"}},\"canonical_provider_index\":12,\"canonical_status\":\"ORIGINAL_GUARD8_SOURCE_AND_IMPORTED_TYPES_PASS\",\"qualified_receipt\":{\"bytes\":6331,\"sha256\":\"3554dfc57302bdf29bfc051bd661e892917584e7c78aa353cc06c43042e6bc3a\",\"git_blob\":\"c91627b312da1a4e141b2609a3f21abe1775d7ef\"}},{\"module\":\"P196.OriginalCountObserver.CorrelatedPredecessors\",\"source\":{\"bytes\":26819,\"sha256\":\"f21347feef6db387e813c157d4cfe819e4a726f7eeec7de28337eb44d77a24b0\",\"git_blob\":\"d27f9d79fb4526557efda01c6de45736e71461f2\"},\"object\":{\"bytes\":931088,\"sha256\":\"c59aaed2944132a58a389156927e7d9ae913b85f7dd2ca2c38eb4f9a09b8f30a\",\"git_blob\":\"3b423b99f20914948c500779ee4a817144b742b6\"},\"imports\":[\"P196.OriginalForwardImage.Recognizer\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":931088,\"sha256\":\"c59aaed2944132a58a389156927e7d9ae913b85f7dd2ca2c38eb4f9a09b8f30a\",\"git_blob\":\"3b423b99f20914948c500779ee4a817144b742b6\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":64346,\"sha256\":\"7869c1b4f7107ac7f12f4a4f9a03755e3551446c5b270d1ac510d84c37f5ca66\",\"git_blob\":\"5c42677dbe629f1243390df9a643399abea0a1cd\"},\"root_adoption\":{\"bytes\":17577,\"sha256\":\"64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df\",\"git_blob\":\"d0d8b5dab46ea481adba287b530ef0f0c7099ac5\"},\"ordered_audits\":[\"P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff\",\"P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor\",\"P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor\",\"P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff\",\"P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor\",\"P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer\",\"P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.CorrelatedPredecessors\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.readsPredecessor_iff\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.predecessor_delta_zero_or_one\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_preserves_base\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_predecessor\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.original_step_read\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_matches_same_count_predecessor\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.signature_membership_iff\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.observer_refines_successor\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.exists_signature_observer\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessors.exists_depth_two_observer\\n\",\"original_run\":53166572244,\"original_head\":\"63fc96f137a9ee4fa837b4d1bc541a48d05b684a\",\"original_job\":164638862245,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_MEASURED_SOURCE_REPAIR_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":10093,\"sha256\":\"e0044672973f091d566bd67f169b647ee0b777f2f313d9f9057104503bfaca55\",\"git_blob\":\"e3cff6b7fd3d05d0bc70f99b157bfa43dc09649d\"},\"original_binding_commit\":\"79ce72ef46e3f1667ae9544f73d2a547236fa991\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d27f9d79fb4526557efda01c6de45736e71461f2.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\",\"source\":{\"bytes\":10648,\"sha256\":\"23ca2de86cf0166c221cb43b074c5696c97105590d24c4f32296a05420b4fcb3\",\"git_blob\":\"4574ec3d8d3a86efc5210b19c3714c761f57d780\"},\"object\":{\"bytes\":215656,\"sha256\":\"27f40fc565dffc730b296ad568378b9c5a296b4028aabd62c5b900e195e5e0e1\",\"git_blob\":\"40a98f2de2c4d7cf2ad7f5116a29da50b0eb6428\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessors\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":215656,\"sha256\":\"27f40fc565dffc730b296ad568378b9c5a296b4028aabd62c5b900e195e5e0e1\",\"git_blob\":\"40a98f2de2c4d7cf2ad7f5116a29da50b0eb6428\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":99434,\"sha256\":\"2757e7659dd461de6ac7f99ff3f758e9415a22e1a2436e8c2e5d414454ee78c5\",\"git_blob\":\"1ee619999266305ef55d506df6cbaf518b62f5b5\"},\"root_adoption\":{\"bytes\":17577,\"sha256\":\"64ea14c7c1f2e94324d93efe5d0fb9c9b86da2a35cdf26f33350a0575e4442df\",\"git_blob\":\"d0d8b5dab46ea481adba287b530ef0f0c7099ac5\"},\"ordered_audits\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates\",\"P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.CorrelatedPredecessorEquality\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_prefix_eq\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.prefixCertificate_path\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.observation_eq_of_certificates\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.predicate_switch_of_certificates\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.depth_two_signature_eq_of_certificates\\n\\n#print axioms P196.OriginalCountObserver.CorrelatedPredecessorEquality.signature_predicate_switch_of_certificates\\n\",\"original_run\":53166572244,\"original_head\":\"63fc96f137a9ee4fa837b4d1bc541a48d05b684a\",\"original_job\":164638862245,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"UNCHANGED_ORIGINAL_ZERO_ENTRY_FIRST_CONTINUATION\",\"original_binding_identity\":{\"bytes\":15336,\"sha256\":\"50baad13ec79398e4a9c5c59becea9147fd13f6519a497490364f15607bf0e48\",\"git_blob\":\"c19696a8b8d55c42d515bcd056d28b4238ee05ce\"},\"original_binding_commit\":\"4567b10ead04edfa70f62dfee75d85d49f17d89e\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4574ec3d8d3a86efc5210b19c3714c761f57d780.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.CarryParityFactor\",\"source\":{\"bytes\":2632,\"sha256\":\"fdb887ec990124865496468e1c4b6d13b0d259b989a4c51938a692517817f74e\",\"git_blob\":\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\"},\"object\":{\"bytes\":138056,\"sha256\":\"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4\",\"git_blob\":\"69282c4052d645096897003ce845112d5831c234\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":138056,\"sha256\":\"da235f8a84f3cb5628e9a314ab28ba8c51ad481b4b06f1e4e591de50be4a9dc4\",\"git_blob\":\"69282c4052d645096897003ce845112d5831c234\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":30712,\"sha256\":\"1d3c6de3f20c121c279a6383a27411c5209ba833dcb7048a0a77d1a130c73d11\",\"git_blob\":\"78ad3b0fbd2f9df75135c1c31da6701ce7b91073\"},\"root_adoption\":{\"bytes\":5504,\"sha256\":\"dea93594455bbc5a566b0ddb3558ce755df48da58b763fc153034559232135be\",\"git_blob\":\"c3627a0e905a39d44c826a5e6b9c657f623be31b\"},\"ordered_audits\":[\"Agent107.FoldedTransducer.CarryParityFactor.fixed_original_carry_counts\",\"Agent107.FoldedTransducer.CarryParityFactor.fixed_prefix_states\",\"Agent107.FoldedTransducer.CarryParityFactor.fixed_switch_separation\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.CarryParityFactor\\n\\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_original_carry_counts\\n\\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_prefix_states\\n\\n#print axioms Agent107.FoldedTransducer.CarryParityFactor.fixed_switch_separation\\n\",\"original_run\":53162851845,\"original_head\":\"ed9444218e44558b3b67f83d81f4a1795b22e2b4\",\"original_attempt\":1,\"original_invocations\":1,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4783,\"sha256\":\"bba3485bbc018666e82eb6e34d0edd5b1477cdb07e2b8a613d8aa6095b91608c\",\"git_blob\":\"a2f579ff85d6df61aaa385354939188c0edc2409\"},\"full_binary_readback\":{\"bytes\":1418,\"sha256\":\"328ea5d0161df203f8517392e3fccdfe394ae5ece81cdc09bc6e5a32d507d5d6\",\"git_blob\":\"0e1d6f9eb3aac1c9a71074ec35f47daf51209e4d\"},\"raw_object_publication\":\"674365b576d4d96377f90caad768185ae1cc5ab7\"},{\"module\":\"P196.OriginalCountObserver.FixedDepthTwoBase\",\"source\":{\"bytes\":80732,\"sha256\":\"820251f65d8cae47845d42cff424c244ac147a52fda21c7fa92e80f4223cbd25\",\"git_blob\":\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\"},\"object\":{\"bytes\":10125696,\"sha256\":\"957e4490cb8adbe567dbc15836a3fdf9677cc15874ea77d3550f99c1cdb71a73\",\"git_blob\":\"c5631b30a3d4e70335f256831aae951725ce3140\"},\"imports\":[\"P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1062,\"sha256\":\"073f8b15f929fe27ac1f13e2bc165faa7ccff013dd75c1e5fd8de949a28328d6\",\"git_blob\":\"c6bcd3fb5c3f2265cef0f496a7fe22a25a041703\"},\"payload\":{\"bytes\":2337224,\"git_blob\":\"fe130bd858902d5220a9199959874dad510237e6\",\"sha256\":\"292832590f2093d244d6ab2b8c9e30efc932dc7147c5c65c0eddf269db63cd00\"},\"maximum_decoded_bytes\":10125697},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":108479,\"sha256\":\"66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7\",\"git_blob\":\"85c58868786132c25f2b0c821902bd7820fd2c9b\"},\"original_receipt\":{\"bytes\":108479,\"sha256\":\"66a636436c7727343c9fb69dc81efd8255f377775e90ff9cd20e0331e8aceba7\",\"git_blob\":\"85c58868786132c25f2b0c821902bd7820fd2c9b\"},\"root_adoption\":{\"bytes\":21275,\"sha256\":\"d1534ea3e3b1307e7db57ef87b05024c61390b2de0df062a7cda24d706e9b44e\",\"git_blob\":\"cfdf42434a16571024baa7395ce68ef7ea2ff844\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedDepthTwoBase.observer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FixedDepthTwoBase\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoBase.observer\\n\",\"original_run\":\"53192185183\",\"original_head\":\"63bde8be6331babdc23a702813b3567f464e534c\",\"original_job\":\"164719864448\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9367,\"sha256\":\"846d4c08c097c34f4f7b16bef78e9f800a516c118622cc6e4a5f9c8d31b33d7f\",\"git_blob\":\"fbe76938ff7a0d0b1f4d89486eb9da81ff742fcb\"},\"original_binding_commit\":\"d869115f6e264e489775b71a73ed6ea73043b293\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/19bfc1854a431c69ebbdcf9b2ad136c38cacedc4.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":5446,\"sha256\":\"67e9609ef12427ea6e78b7540d97c6216e163ecaacfbe5607253db76c7aef239\",\"git_blob\":\"67b5c794ca91c6cf188d9677b471c9c2ef0c957b\"},\"full_binary_readback\":{\"bytes\":1420,\"sha256\":\"591b49bf145962e72494b10f94d22799ed39e50e89ef1a61fcb620474a01df10\",\"git_blob\":\"0119f92aa7958cc2d9e03bc8bda049e30606ef40\"},\"raw_object_publication\":{\"ref\":\"dc040f517ef9564f4b63f8b52bface369bff57ad\",\"path\":\"research/checkpoints/original196-fixed-depth-two-base-object-once-zlib-transport01/object/c5631b30a3d4e70335f256831aae951725ce3140.olean.zlib\",\"transport_kind\":\"BOUNDED_ZLIB_GIT\",\"raw_Git_available\":false}},{\"module\":\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"source\":{\"bytes\":11044,\"sha256\":\"fb9eb8b4394c9f69650697a597da9ae08c6f6c3d582410a8b8b4a30d4c53cd9c\",\"git_blob\":\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\"},\"object\":{\"bytes\":604192,\"sha256\":\"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\"git_blob\":\"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":604192,\"sha256\":\"8c8cc468c7f089d61a51e6a8c4b9f7c5ca3b8ab5e65fc9238db7142eff55e259\",\"git_blob\":\"edf1bb711d6d28fb99224d5562a08e1cece3c9f8\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":42712,\"sha256\":\"da24339824414bc998dc40ade6ad0c89f9c3b33bf33c22451d18af9184d1a235\",\"git_blob\":\"63d149cd78843efadd2b8181eac667a66970acd3\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\",\"P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\",\"P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\",\"P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\",\"P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.WeightedPrefixComputation\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.mem_stepNode\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.advance_exact\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.initialLayer_exact\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.move_layerMask\\n\\n#print axioms P196.OriginalCountObserver.WeightedPrefixComputation.observer_step_of_layer\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9966,\"sha256\":\"8bf7943b02457c2a18650d3e0ab51d6047bde39c74c936ba9ac5c49398958da9\",\"git_blob\":\"f61b5473d5b93fc60add7d9cbf44f0174b17555c\"},\"original_binding_commit\":\"bfb95cd75a411493b9e0b5ee2e012fd3a5e35fda\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/48e519de0dbdbcdeb43144a855bc56de75e0bb3e.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4872,\"sha256\":\"35177be0d68bae4d0a300b8d46e673cdc9f32e54e94b69bb17dcad0480432fce\",\"git_blob\":\"ae9dd8980c6016d29c4f31698214bd9ab1f360bc\"},\"full_binary_readback\":{\"bytes\":1809,\"sha256\":\"16e2b26d59419cb054c2906e9711db55a936a01701d65ffc9f8c7158157f4b4a\",\"git_blob\":\"3c838e6753da4173017dd616386478b8a9ef0645\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/weighted_prefix/object/edf1bb711d6d28fb99224d5562a08e1cece3c9f8.olean\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.RawPrefixProjection\",\"source\":{\"bytes\":15270,\"sha256\":\"7c86ad806c44bbaa993da6fa9b7bc0e812b1339b3f3d2f786ebb216ef48c89b8\",\"git_blob\":\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\"},\"object\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"},\"imports\":[\"P196.OriginalCountObserver.CorrelatedPredecessorEquality\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723960,\"sha256\":\"c70fa82f42a3eacd8faaaa7fc96d2c0d48cddc6f03b4d912e5765288aaefe361\",\"git_blob\":\"3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":46401,\"sha256\":\"f7f2e6097d56269996c2b2708a19a56543b9db011f83ab549371152b9037cc08\",\"git_blob\":\"0b5c7edd9fb19532cfd13589b4e440b2de9dbee1\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\",\"P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\",\"P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.RawPrefixProjection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.keyed_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.decoded_inner_refines_base\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.canonical_depth_two_prefix_projection\\n\\n#print axioms P196.OriginalCountObserver.RawPrefixProjection.counted_prefix_observation_eq\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":9869,\"sha256\":\"b7cdddedffec92a5f2d1608934d268a53ab89ac9e15e24f0080443cc43dec678\",\"git_blob\":\"b4deb5a471529211f263bcc0ad2d8468b0cecbf2\"},\"original_binding_commit\":\"ab6ec3595307e98fad1fc2295c7cb64d1c3185ec\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ebc1388c7ac2776911ea7f8224180d89d18bf9fb.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":4855,\"sha256\":\"254865fcaedf3a0c5ea21ee9c055c65cb64595c039bd946c833f2201f209405d\",\"git_blob\":\"ca4bf84ad0732f2c0d80889bec381cdcde3b3f1b\"},\"full_binary_readback\":{\"bytes\":1802,\"sha256\":\"1308ebeb246a2a15095f4f338522492a51977ffdc641e6c3e41528234688d29a\",\"git_blob\":\"3adfe438f2f960f3c86f9e96ef0fecee70323688\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/raw_projection/object/3a99ce4980e2b9c4c90b3c970ce86b358f9c3bf2.olean\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"source\":{\"bytes\":48078,\"sha256\":\"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\"git_blob\":\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"},\"object\":{\"bytes\":5414912,\"sha256\":\"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\"git_blob\":\"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"},\"imports\":[\"P196.OriginalCountObserver.RawPrefixProjection\",\"P196.OriginalCountObserver.FixedDepthTwoBase\",\"P196.OriginalCountObserver.CarryParityFactor\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1072,\"sha256\":\"6ebaad143f51ea3938cd4e701ee4e89bbd1f8bcbb2df1f6f08f8f8d644aa5f42\",\"git_blob\":\"0c6dbbabc5538c5f3dc65d7db1341ef82d11686e\"},\"payload\":{\"bytes\":1241827,\"sha256\":\"512fb83a0ee24d3abe54276a3404580661dad372d1939ae975ef1a96cc5555e6\",\"git_blob\":\"5853b497609c1f4a5b0a177aaccf84c6ffdc568f\"},\"maximum_decoded_bytes\":5414913},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":151409,\"sha256\":\"26f593e67a49da0d2dbd8a5d164fa2951cc3dbaa5b0b16f8f09b189c05e99e90\",\"git_blob\":\"a2efa29df139919e0c8c463ce57c071377bda70b\"},\"root_adoption\":{\"bytes\":26258,\"sha256\":\"37268d141b1eadd348de3517a905f00ab71b8869ed464e82d209d76d1f94875f\",\"git_blob\":\"94f6af947e7a7fed298d424a60060d2d989df0ef\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FixedDepthTwoImageProjection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_first\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_base_refines_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_strong_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.full_depth_two_to_first_image\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_fibre_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_strong_observer_projection\\n\\n#print axioms P196.OriginalCountObserver.FixedDepthTwoImageProjection.counted_carry_depth_one_projection\\n\",\"original_run\":53201141309,\"original_head\":\"01e404d03941df37e7bced42de7004e15fc095a2\",\"original_job\":164748337072,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":18605,\"sha256\":\"b7437b5a9b0cb5291420736eb421aefee9419d4ff982780eb05db8bed1974252\",\"git_blob\":\"0c4100818d42d0c65e29e207373818a7d8a00267\"},\"original_binding_commit\":\"6f173fe1f31ceba760c43f0ef612bcb0a8bc45ed\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fffd0ec2ccf4cd7a1f355b3835f894c74507c34c.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"exact_transport_receipt\":{\"bytes\":5512,\"sha256\":\"83494d8a38dbc711e935c909f6314afbe86c4c6d03c1e57120d4bf76b5c37d7d\",\"git_blob\":\"20b3c77f405f71005e059885b7dc43dc1dd3156b\"},\"full_binary_readback\":{\"bytes\":2149,\"sha256\":\"c16908adf691c4eae8a3a9f5c7609e930c0470ef82bbf39c116fa106f7803de7\",\"git_blob\":\"6168115d83c5df27e73c7d776bfbe00493696243\"},\"raw_object_publication\":{\"commit\":\"9467d3918ac88b95debd7e5b9c8a1e8907beea09\",\"path\":\"research/checkpoints/original196-current17-three-object-transports01/recovered/image_projection/object/6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb.olean.zlib\"},\"materialization\":{\"bytes\":5910,\"sha256\":\"23b6dac415a7646d9efb2ae5e1771a104c5d77aa761a262a3d8a3c47d334c1c0\",\"git_blob\":\"42624eae79dbc75234fdf40b324f9bacff27176a\"}},{\"module\":\"P196.OriginalCountObserver.SubsetFibreInverse\",\"source\":{\"bytes\":5981,\"sha256\":\"92864988b9241a74de9bb9bf1c98b0d815609a5293c638d971420cfb4908362e\",\"git_blob\":\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\"},\"object\":{\"bytes\":146928,\"sha256\":\"c4227898ef2179678bdc3f9d02102d099ed44ed0d5f9a1b77430a3f3f987d1da\",\"git_blob\":\"4ee15aaa952223ab1d865d570ebf4eeebc921cb0\"},\"imports\":[\"Std\"],\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":34470,\"sha256\":\"6beb633aa32be62cdcda34cef60d35fc16b8136665165a046342cc832ddbe417\",\"git_blob\":\"dd3dd68bbe1fe189fbc7b91bafb18b3e6b0cd933\"},\"root_adoption\":{\"bytes\":30510,\"sha256\":\"69bdf415e979520a6a0ceb3a2a8219732fc2cc3c645c6781321e5c151829a030\",\"git_blob\":\"6cc0f43bd3d56fef66525cb7f16c685ab02cfb0c\"},\"original_run\":\"53184323837\",\"original_head\":\"534005cb99baf7d837df84f73d9c6eb4458262dd\",\"ordered_audits\":[\"P196.OriginalCountObserver.SubsetFibreInverse.inverse_fibre_exact\",\"P196.OriginalCountObserver.SubsetFibreInverse.inverse_target_exact\",\"P196.OriginalCountObserver.SubsetFibreInverse.inverse_word_target_exact\",\"P196.OriginalCountObserver.SubsetFibreInverse.restrict_fibre_exact\",\"P196.OriginalCountObserver.SubsetFibreInverse.empty_hit_impossible\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.SubsetFibreInverse\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.inverse_fibre_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.inverse_target_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.inverse_word_target_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.restrict_fibre_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibreInverse.empty_hit_impossible\\n\",\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":146928,\"sha256\":\"c4227898ef2179678bdc3f9d02102d099ed44ed0d5f9a1b77430a3f3f987d1da\",\"git_blob\":\"4ee15aaa952223ab1d865d570ebf4eeebc921cb0\"},\"raw_object\":{\"bytes\":146928,\"sha256\":\"c4227898ef2179678bdc3f9d02102d099ed44ed0d5f9a1b77430a3f3f987d1da\",\"git_blob\":\"4ee15aaa952223ab1d865d570ebf4eeebc921cb0\"},\"original_receipt\":{\"bytes\":34470,\"sha256\":\"6beb633aa32be62cdcda34cef60d35fc16b8136665165a046342cc832ddbe417\",\"git_blob\":\"dd3dd68bbe1fe189fbc7b91bafb18b3e6b0cd933\"},\"transport_receipt\":{\"bytes\":4821,\"sha256\":\"9e0022b94d84106c8f5154c47a4a9a1933fa603a74139409df8437a8fb1b25d9\",\"git_blob\":\"031de84469802b112811191d79975a9987bd285e\"},\"physical_readback\":{\"bytes\":1411,\"sha256\":\"5a470151524456a268135ebbf0ef12caffb4b636c4d5483d018b08f040671d5a\",\"git_blob\":\"5115f7fe7cd9b96a763a3461ac4a6918d81c6508\"},\"publication_ref\":\"2590a2939fe5f6cd298ead6ffcf12d03789b5616\",\"repository_path\":\"research/checkpoints/original196-subset-fibre-inverse-object-once-transport01/object/P196/OriginalCountObserver/SubsetFibreInverse.olean\"},\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.SubsetFibrePrefixMatching\",\"source\":{\"bytes\":10980,\"sha256\":\"fdd648e5c1a5679a4e560e9543a37a92397c2b46d893083c75ceeb37ad97d9b0\",\"git_blob\":\"aa53a52fc6d4303d5159678e05e26d092df3f56d\"},\"object\":{\"bytes\":156872,\"sha256\":\"ac161ba2dabd5aaf78e67c8b36df848ac0b661b4b81fa3c715de71f688db7fb1\",\"git_blob\":\"4add811cdddfb92eb44cb4ff66b5db58d9024846\"},\"imports\":[\"P196.OriginalCountObserver.SubsetFibreInverse\"],\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":51337,\"sha256\":\"e25c175a9855fa4e5b24bc62a30b911aec5b55b2f2678ef0bd86ca158c36e911\",\"git_blob\":\"35c8a3f9cd2a68a0944456b8b2e3ad92916af61b\"},\"root_adoption\":{\"bytes\":30510,\"sha256\":\"69bdf415e979520a6a0ceb3a2a8219732fc2cc3c645c6781321e5c151829a030\",\"git_blob\":\"6cc0f43bd3d56fef66525cb7f16c685ab02cfb0c\"},\"original_run\":\"53184323837\",\"original_head\":\"534005cb99baf7d837df84f73d9c6eb4458262dd\",\"ordered_audits\":[\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.matching_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.selected_word_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.one_prefix_solver_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_prefix_solver_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefix_solver_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.empty_matching_prunes\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefilter_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_echo_prefilter_exact\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefiltered_selected_word_exact\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.SubsetFibrePrefixMatching\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.matching_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.selected_word_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.one_prefix_solver_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_prefix_solver_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefix_solver_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.empty_matching_prunes\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefilter_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.two_echo_prefilter_exact\\n\\n#print axioms P196.OriginalCountObserver.SubsetFibrePrefixMatching.prefiltered_selected_word_exact\\n\",\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":156872,\"sha256\":\"ac161ba2dabd5aaf78e67c8b36df848ac0b661b4b81fa3c715de71f688db7fb1\",\"git_blob\":\"4add811cdddfb92eb44cb4ff66b5db58d9024846\"},\"raw_object\":{\"bytes\":156872,\"sha256\":\"ac161ba2dabd5aaf78e67c8b36df848ac0b661b4b81fa3c715de71f688db7fb1\",\"git_blob\":\"4add811cdddfb92eb44cb4ff66b5db58d9024846\"},\"original_receipt\":{\"bytes\":51337,\"sha256\":\"e25c175a9855fa4e5b24bc62a30b911aec5b55b2f2678ef0bd86ca158c36e911\",\"git_blob\":\"35c8a3f9cd2a68a0944456b8b2e3ad92916af61b\"},\"transport_receipt\":{\"bytes\":4845,\"sha256\":\"e91ab64ef48622c1cdf3cf77a653ef282e33cec3b16a530ec363a19662c2b206\",\"git_blob\":\"62e637022056cc3c6cea54ab6c09e476723e2c3d\"},\"physical_readback\":{\"bytes\":1417,\"sha256\":\"5fa94f26c03adff494c03f94fab2d32536f5ad63985703a546d5b435e83c5b20\",\"git_blob\":\"1f45a0c37e23205116c510e83ce966270f10a097\"},\"publication_ref\":\"2590a2939fe5f6cd298ead6ffcf12d03789b5616\",\"repository_path\":\"research/checkpoints/original196-subset-fibre-prefix-object-once-transport01/object/P196/OriginalCountObserver/SubsetFibrePrefixMatching.olean\"},\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\",\"source\":{\"bytes\":14011,\"sha256\":\"947fdec075b9d800a986783c65a318bf4f96892c746f656e4c09a92f2efdccec\",\"git_blob\":\"0da6458bd5f104e230522520da5220d7a671663a\"},\"object\":{\"bytes\":405176,\"sha256\":\"d068142a1c7e2f6f25f0ae2e79a082154d350853aab079bebceb2a9f8356f2d7\",\"git_blob\":\"29bb1df349622f89da507ba69ac6d2dac0af3b56\"},\"imports\":[\"P196.OriginalCountObserver.SubsetFibreInverse\",\"P196.OriginalCountObserver.SubsetFibrePrefixMatching\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":405176,\"sha256\":\"d068142a1c7e2f6f25f0ae2e79a082154d350853aab079bebceb2a9f8356f2d7\",\"git_blob\":\"29bb1df349622f89da507ba69ac6d2dac0af3b56\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":50610,\"sha256\":\"f2f59f30bb173f178fc8a0f911ef2c46987714b836ef6fc755edcbb4a5184f76\",\"git_blob\":\"1ad032d135950aae27f64337d20ec17e7062bacf\"},\"root_adoption\":{\"bytes\":6965,\"sha256\":\"3e8c1c3f354821bf196a28772e23b5ada244dafd6f83cdc60e54813d3dc9248f\",\"git_blob\":\"03c7237d83c0d866248dad50c70a11b2a4c2d55b\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.pullback_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prune_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.supported_succ\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prefix_family_complete\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.leaf_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.filtered_leaf_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.split_checked\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate.same_index_test\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.FiniteFibreDecisionCertificate\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.pullback_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prune_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.supported_succ\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.prefix_family_complete\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.leaf_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.filtered_leaf_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.split_checked\\n\\n#print axioms P196.OriginalCountObserver.FiniteFibreDecisionCertificate.same_index_test\\n\",\"original_run\":53212757553,\"original_head\":\"56fd15aae371d6561cb0601bce566b9b4291980d\",\"original_job\":164785214019,\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ROOT_CREATED_GLOBAL_ORIGINAL\",\"original_binding_identity\":{\"bytes\":11472,\"sha256\":\"5bb1711be8885ed24ec7f1a399c9579adaed438f556d72f09db4008477ae5652\",\"git_blob\":\"d06d5ead367880f6fc033cb9d3e49a985825f038\"},\"original_binding_commit\":\"046233f4e7474e50cd8d589c1ed80517140b2471\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/0da6458bd5f104e230522520da5220d7a671663a.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"physical_copy_available\":true,\"qualification\":\"Exact original compile, official same-object checker, and eight ordered imported audits passed. Separate transport and complete physical Git readback bind the same original object without proof execution.\",\"exact_transport_receipt\":{\"bytes\":4848,\"sha256\":\"fe73dd5a9f2a2cff209f6978649e62f5f67e8b23c4ba73cc4da91b1a4363d7a7\",\"git_blob\":\"9fb12949de62dd070fda0e77a2b22f95c2f1f744\"},\"full_binary_readback\":{\"bytes\":1729,\"sha256\":\"e7207a5f4cbfeb95c756b4da4c5074d661a3c3190bfbcbb5c00a06e51ff290b5\",\"git_blob\":\"bc9af5bcd0dfc99b395250a7a87bba193976b8fe\"},\"raw_object_publication\":{\"commit\":\"03f0cfb7990436bbd3f617d04c184e5c35d2033f\",\"path\":\"research/checkpoints/original196-generic-fibre-repair01-object-once-transport01/object/29bb1df349622f89da507ba69ac6d2dac0af3b56.olean\"},\"materialization\":{\"bytes\":1793,\"sha256\":\"9310a56f30806f6e80e229bec08d6d653813bf243ef7c825b1f192aec38c944a\",\"git_blob\":\"addebc31d3b9c64e88e82ddc55f47128d882b341\"}},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"object\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":44379,\"sha256\":\"5f8f4eb4a30b70d29abe3c4eea488bd866ed5ebc8d7fa14df9abc9c4cf7232ff\",\"git_blob\":\"aaba22171d70c30c38fe87a18c4d219eb398b325\"},\"root_adoption\":{\"bytes\":5388,\"sha256\":\"32c79433512892d677a49fb75ae7c549ca772634f18a04b31a9573acd41bb20c\",\"git_blob\":\"4bd390ed8da35b25703da27100dce0ca24b72f74\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\",\"P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeWords\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\\n\",\"original_run\":53228515945,\"original_job\":164835776800,\"original_head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ROOT_CREATED_GLOBAL_ORIGINAL\",\"original_binding_identity\":{\"bytes\":10501,\"sha256\":\"edf7e3a42168cf876ee2ade57afb75f153b21dd024e66640aead31331ddd7acc\",\"git_blob\":\"8a4fe81414649d63d4f07255555954d8c1784377\"},\"original_binding_commit\":\"f372d2c5d88ca9bc1ca5b003f94755542cd5405a\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/544a3eaefcee1d7be43e7379253c783bea3f09a0.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"physical_copy_available\":true,\"qualification\":\"The original target003 compile, same-object official checker and two ordered imported audits passed. Exact separate once-only artifact transport and full physical Git readback bind that same original object; no accepted source is rebuilt.\",\"exact_transport_receipt\":{\"bytes\":4837,\"sha256\":\"2e3bfc39893dc3a3dcf2c3ee3683511188523b0b2dff9ba4e9fec1046451cf6e\",\"git_blob\":\"ffbb6b1ee484dfbeee445d6b95ec56bcd047f6a7\"},\"full_binary_readback\":{\"bytes\":1725,\"sha256\":\"a1623dbda69efebec4a27a7b23b1111ba6dd5e1c34800af3a2ff0acd869eb310\",\"git_blob\":\"2c790bba1e54c52edd5ac438b73bd12f09d89d82\"},\"raw_object_publication\":{\"commit\":\"7934083926efbd610c3e497ccb89d9640ef342a2\",\"path\":\"research/checkpoints/original196-stage33-words544a-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreeWords.olean\"},\"materialization\":{\"bytes\":2063,\"sha256\":\"73d2f6a1a23053e1fdbda9ac50d8407319bfddad26ee13875e0ebb83ea4a880f\",\"git_blob\":\"f241b9f28ff2eac08f1540496847841c53bd1e87\"}},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"object\":{\"bytes\":8129304,\"sha256\":\"6c26f520de1fa119b51a2e4d7ee69b3fa98a32f4da2698be200c16a7a751ab92\",\"git_blob\":\"538e700aa62086d02cbd3d68e96ed128590be978\"},\"imports\":[\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":122885,\"sha256\":\"1fce2eb082d713508b27acc147a89c75f148a4bda6fd77ebfd288d91b76f4c69\",\"git_blob\":\"e4c1c99e8a14137a116aa8691dfe1f6e4f54add2\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCompactMachine\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"original_binding_identity\":{\"bytes\":12643,\"sha256\":\"5d0b67878ae678e63159d4fc1a6ef0b1aeeb07f2f1b10e0dbaf38bf708e3a9b6\",\"git_blob\":\"1cdafcce8ca6a2dbf3d897c44a88680d660e08c7\"},\"original_binding_commit\":\"177f2bef52d00b8c4d7af73c424e5bd60e761c82\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/994a7e69a80cafe30ba2e1c873d86e76fa3ee70b.json\",\"source_catalog_index\":0,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ROOT361_ORIGINAL_TARGET_V1\",\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"payload\":{\"bytes\":2003226,\"git_blob\":\"f030b5bc543f44e68cff1b82e6eb3b39980d2a7f\",\"sha256\":\"61849a0685af2b644d58199796ee9eacdc6826e3056f64f18d257521ba9936d9\"},\"descriptor\":{\"bytes\":1074,\"git_blob\":\"d29bc3dc131fba8b11d7152481a378d985797ed6\",\"sha256\":\"57330a9d95005a6867f60ead4236fc59acc5cb6c12e38a930da3ba16fe6dd172\"},\"maximum_decoded_bytes\":8129305},\"physical_copy_available\":true,\"exact_transport_receipt\":{\"bytes\":5497,\"sha256\":\"e1f5a89d47ec5f78a85d8cba3283c109c48b67d5c7e7a53b1719601759b2bb63\",\"git_blob\":\"c0956d3069ee6ba6a136624abf154cae4c202010\"},\"full_binary_readback\":{\"bytes\":2762612,\"sha256\":\"f82dc2c0b0d7a51ff162259ed04b9b4f14b1cf1444bbb2df7ff42af2783a8df5\",\"git_blob\":\"59d10110bf36dafd90e9a6d9eefdc7b19a5df835\"},\"root_reconstruction\":{\"bytes\":21694,\"sha256\":\"b549733b9fe2dbfa8954f581c865d1068e3dc04838aeb325034757cac6ac92e8\",\"git_blob\":\"20a70fd4735b02ead7f8d5afa8cdb82bd351acd2\"},\"payload_publication\":{\"commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"path\":\"research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01/object/538e700aa62086d02cbd3d68e96ed128590be978.olean.zlib\"},\"qualification\":\"Original compile, same-object official checker and exact imported audits passed once. The separate original artifact transport and supported physical readback bind this same object. No accepted source is rebuilt or replayed.\"},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"object\":{\"bytes\":10203248,\"sha256\":\"473c0e62f09afae4580f8b72346a36591f021d3bdcd17db7e45f0a416ca003c4\",\"git_blob\":\"90ec0a9ae824ac4625e510634f7fbc6b885a7342\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":191746,\"sha256\":\"b98c23e1fab47fed001aaa1bfbf0976132a17150c2ac171ff22b9c9a3765345e\",\"git_blob\":\"d689ddc3dbde335aef35d5d9c0bd626fa92b8ae5\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":16987,\"sha256\":\"9ae6ab73572acfea6ae1385d449f32139ff3b827d70a5ba18ddab84bac34e108\",\"git_blob\":\"a8f08c2569fb6aa1b0b5b96c35a8e5ca93f625f6\"},\"original_binding_commit\":\"70e19c332c1d64818dfa7d3c6b6ce7eb7e80509c\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/deefa852a33bb36b3453898fae41bbe482581f65.json\",\"source_catalog_index\":1,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"payload\":{\"bytes\":2362077,\"git_blob\":\"7599e94afd646e2d574a69783357200a8840ae06\",\"sha256\":\"6864130546d9337b163b6e924ec5a783e1f5d895f61f1cebc12555aee0ff6509\"},\"descriptor\":{\"bytes\":1077,\"git_blob\":\"8c15a41b862ec16d028b080f1e10e6584b672ee0\",\"sha256\":\"a37fa8d6013a5be7b455a2dd1d94fb0c90f571c400c11cf05879f7d5c8a0012c\"},\"maximum_decoded_bytes\":10203249},\"physical_copy_available\":true,\"exact_transport_receipt\":{\"bytes\":5506,\"sha256\":\"0aa40ac61f885114ae893a812e2fdbcd86bdf7e407a257298b5f7cd762c93a42\",\"git_blob\":\"3c4fb17133bce1a487473960d3340d12da102087\"},\"full_binary_readback\":{\"bytes\":3257033,\"sha256\":\"b2d6025f61f466c9368508499df3f92e22b3d42c081f9a6330832e1d66e0bd42\",\"git_blob\":\"82c85cff72d143f9abf9da4aabffd675881b7ee4\"},\"root_reconstruction\":{\"bytes\":25281,\"sha256\":\"17fb5b4e8e060c4288f1d601ffa2923f71f747fa7819a15b46466af4df93deb1\",\"git_blob\":\"1df777b9ca9dde575e24032408023fe0e1031731\"},\"payload_publication\":{\"commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"path\":\"research/checkpoints/original196-stage33-compact-execution-object-once-zlib-transport01/object/90ec0a9ae824ac4625e510634f7fbc6b885a7342.olean.zlib\"},\"qualification\":\"Original compile, same-object official checker and exact imported audits passed once. The separate original artifact transport and supported physical readback bind this same object. No accepted source is rebuilt or replayed.\"},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"object\":{\"bytes\":887168,\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\",\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":103995,\"sha256\":\"89b5850cb84c0b349a54a356f7ffc6df8a33119a09109a800f78f72170b9689d\",\"git_blob\":\"3861b41ebdf6729cbb19f7edad274cd160672355\"},\"root_adoption\":{\"bytes\":12777,\"sha256\":\"03f5f2e96d92f2abeca453099372139084143ff2cc2dc9efe688d8fd6b49685e\",\"git_blob\":\"7c213cb50367c3db4dc2e0780085d6c35cd05298\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreePrefixFamily\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\\n\",\"original_run\":53239932694,\"original_job\":164872573057,\"original_head\":\"37a1ec4ff444c08d17ef7d57bc133cc1adae4824\",\"original_attempt\":1,\"original_invocations\":1,\"original_entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"original_binding_identity\":{\"bytes\":16388,\"sha256\":\"9940c28ed858b6423fbaebe0a2b9bb7f9338a907718ed7b86dde07b426b13970\",\"git_blob\":\"ef9ae0dc520e807bbfad2210a5cccd0862784c8c\"},\"original_binding_commit\":\"2073d607f01de594ade1019853dcbf4dbdf68cb4\",\"original_binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\",\"source_catalog_index\":2,\"no_compile\":true,\"no_replay\":true,\"original_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":887168,\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\",\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\"}},\"physical_copy_available\":true,\"exact_transport_receipt\":{\"bytes\":4859,\"sha256\":\"d56bf93ad62602fe9a404fb5feb47ca5dd6b1d2414c8455aeb29915b3345d7f9\",\"git_blob\":\"2495dcf9220c24127299cdc01ebfd3aec90d4997\"},\"full_binary_readback\":{\"bytes\":1224748,\"sha256\":\"d165e742ef7e1f5e50a3727d98699a1d8165b4c90ba3d0760c94ff11f24c6fb4\",\"git_blob\":\"a53a3fcb1505909295c61b507a325bc251ba6453\"},\"root_reconstruction\":{\"bytes\":10079,\"sha256\":\"920167e02b9571da76214643dc924bae87134af8f7545dc47fab51a7fdb663fa\",\"git_blob\":\"d2777c1edad8dc663141948676b77a655c5ad716\"},\"payload_publication\":{\"commit\":\"d24d26d5c0e9700cc5b7d1717b4a16244312abfe\",\"path\":\"research/checkpoints/original196-stage33-prefix-family-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreePrefixFamily.olean\"},\"qualification\":\"Original compile, same-object official checker and exact imported audits passed once. The separate original artifact transport and supported physical readback bind this same object. No accepted source is rebuilt or replayed.\"},{\"module\":\"P196.Original196FirstCountFourModEleven\",\"source\":{\"bytes\":12310,\"sha256\":\"8d1a80ebe20a148acebe5c5c23d285f9cb89d1ff3e7a1d0960fe5f3d7d1d59c2\",\"git_blob\":\"1da8e621ef4539a14761c2170cda665835745d38\"},\"object\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":1004760,\"sha256\":\"6af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534\",\"git_blob\":\"9672bd7fb1205247c3f5209e6890eb5907fd76b8\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"policy\":{\"bytes\":11485,\"sha256\":\"747cd128339f29d6c06bc0e28d39de2d88cb2111b422a679194e62d8279cf18b\",\"git_blob\":\"e4d9f36fd49c9af3f67dd02fcf06f72ecc2f9e34\"},\"original_receipt\":{\"bytes\":44499,\"sha256\":\"634176ff703b44eafb91cb7764a26de31fbe7461feb00deec1e84dfddd79a5e7\",\"git_blob\":\"48ecd45487fb9ac6e7d98e9e64367f704e64fe35\"},\"Root_adoption\":{\"bytes\":26023,\"sha256\":\"40652588ea9fae20f653efb22f997a1d368371dfb8de80ba017953d19c1ddb9e\",\"git_blob\":\"851494979059adae0eb3180c4572c0d0113328e4\"},\"physical_readback\":{\"bytes\":1527,\"sha256\":\"52fb05052dca92ab355a4b1448ae7707697f69e86ab1d90df6eac3d627fdf857\",\"git_blob\":\"2d17ad67101704341a2825fb4587bcf3be7bc5df\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}},{\"module\":\"P196.Original196ModElevenHistoryDomain\",\"source\":{\"bytes\":3436,\"sha256\":\"a38bcdd0d3a698514396577f00cfc10c3276a62fe070e681ac1148ca42536af2\",\"git_blob\":\"9a24550d2de2a7721d012966a395d3d244a88d6b\"},\"object\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"},\"imports\":[\"P196.Original196FirstCountFourModEleven\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":121080,\"sha256\":\"67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228\",\"git_blob\":\"45136df57102fed7aa13504d2e114cbf6627c5a8\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"original_receipt\":{\"bytes\":77150,\"sha256\":\"304f7af15b009b3b5c89d555a8d58796f4c4b46c2098c128fa4c29941666b063\",\"git_blob\":\"e54c8bae590c1fc51a758b833af62016b989a28c\"},\"Root_adoption\":{\"bytes\":20553,\"sha256\":\"765fe5dccd9a16ba310b0de232d71005c6f6f67b1d1d2651cee2633c310ccf96\",\"git_blob\":\"d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9\"},\"transport_receipt\":{\"bytes\":4784,\"sha256\":\"a568c55e11e1a6f1a235fa5c0b1e8fb10ff0a0adaddc1563c9d3b12fe7979c46\",\"git_blob\":\"6ce9cc4122f50634c125345ef5e89ce256dd5979\"},\"transport_reconstruction\":{\"bytes\":2299,\"sha256\":\"ccc497cfde4daa809388364b710de7213ee2fb11c51d7c3f5d929b423ccdd2e2\",\"git_blob\":\"381d69ca92a65b09cbc65baf28b03e628b7718c8\"},\"physical_readback\":{\"bytes\":1630,\"sha256\":\"65b675e91c3bd123e2e09252696734a8417ae822a0a1a09094fc3b38354a0c7d\",\"git_blob\":\"c651ca507d3bbdf3b4f7e298322b3ac22ef7818d\"},\"original_source_invocations\":1,\"raw_object_available\":true,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\",\"source\":{\"bytes\":15368,\"sha256\":\"decf14a641e6734e69a0c41b230da8f4e8fff6638899436e1818f0fcda57295f\",\"git_blob\":\"d4345497be977509ee01f9f9fad20ac249d169c5\"},\"object\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"},\"imports\":[\"P196.OriginalForwardImage.TransducerLists\",\"P196.Original196ModElevenHistoryDomain\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":470904,\"sha256\":\"694cd4b6a4758539b87a4e5940a32f0a7cb0b26c275e8dde00baecbaca911bdd\",\"git_blob\":\"e91d511e322813f0e57282bafa825828621f7b0b\"}},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"policy\":{\"bytes\":25731,\"sha256\":\"83067f209d34b4456d2277f99a06cc7e69c009eb2b565cadc9ec225171eeac25\",\"git_blob\":\"a051811d3fda2716ed51a16ae6607a7edb166637\"},\"original_receipt\":{\"bytes\":61581,\"sha256\":\"0d6669a2da496f83c8481369b920e313473d1a74f77af63cda5041663c8cbd94\",\"git_blob\":\"b5ef7e493345401a47a77b774b2dbf7ed9b340d9\"},\"Root_adoption\":{\"bytes\":19510,\"sha256\":\"6bf03ea6aa14606726f8c280feaf9bf73408a9ecf7833cf64aa1f37be402fefe\",\"git_blob\":\"ea1740b1a54e353dfa769c006948e8e2268035ed\"},\"original_creation_custody\":{\"bytes\":98703,\"sha256\":\"83dbd94bdc729c467df62d88d0a56c59cc05a3bcc48bd3d375f091c03221ad0d\",\"git_blob\":\"5898ecd154bfc202433b45cd24bb00e3e78948cb\"},\"original_raw_admission\":{\"bytes\":3989,\"sha256\":\"5174da959f9a2b37f95ad660d1d7a5355a01ad44283dd1e8bf35ef06f0ac7118\",\"git_blob\":\"7e5a9e4a333b7d93431bdca2a4fa450761c41b61\"},\"transport_receipt\":{\"bytes\":4900,\"sha256\":\"f83df6be189305250a8fbb2286f94761d3dd908c437d7b119d15c55a28428670\",\"git_blob\":\"f4058e408499adfbc51d67b99e2421fe25a1a762\"},\"physical_readback\":{\"bytes\":1744,\"sha256\":\"ac5c4a4bde80a09e360cc2763871b84d67bf784b0ed7b984f0a98edc2056319f\",\"git_blob\":\"a5ab246f861886c7b6317d18eea5b180ac1ec78c\"},\"materialization\":{\"bytes\":1803,\"sha256\":\"0d9e588473b5a25d5e6d3624b7b8e0cc1fd468fb3d8f314624e4dad87f4a25b1\",\"git_blob\":\"b4969ae94cc40ede100f1a421c7c4db7a013cb49\"},\"original_source_invocations\":1,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\",\"source\":{\"bytes\":23731,\"sha256\":\"987aff4272e42cea4413dada17a4793b5baa073d42802fe6938ee5d8293ec845\",\"git_blob\":\"039d278a466d6a2187e24bd19e49291d6eb5d022\"},\"object\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenAliasExclusion\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":723672,\"sha256\":\"8e29da05a8c72f991dfbcda18ef7dd52bdd2e260037302de12a8dcd47356b485\",\"git_blob\":\"bfc45383154b951114443cae7078df90f9d42625\"}},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"qualified_receipt\":{\"bytes\":101641,\"sha256\":\"ffc00449c8bac28f638fea08beeafd878bd6fe811e9e6ce7b2f8a20197930578\",\"git_blob\":\"5ef73de80fc4379e3b12987be200b41d774180fe\"},\"root_adoption\":{\"bytes\":11542,\"sha256\":\"222900b7684373c20aadea2d233e74e3304d1ad8035951069225a147cf59de31\",\"git_blob\":\"ce6d9df40a255cd90047d3c579975ce5fd0da3fb\"},\"original_run\":\"53251953940\",\"original_job\":164911037124,\"original_head\":\"99a2a54baeb27bbf9f7f30f06142b7ec0b9da615\",\"original_target_index\":1,\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.inverseRows\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre39\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivors8\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.fibre_lengths\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_19\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_20\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_21\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_22\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_23\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_24\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_25\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_26\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_27\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_28\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_29\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_30\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_31\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_32\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_33\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_34\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_35\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_36\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_37\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_inverse_row_38\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_00\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_01\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_02\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_03\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_04\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_05\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_06\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_07\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_08\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_09\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_10\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_11\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_12\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_13\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_14\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_15\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_16\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_17\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_18\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h3_grandparent_row_19\"],\"imported_full_type_driver\":{\"bytes\":18230,\"sha256\":\"762e9b7d3155fc21efa11b628bb15bd2aa6a8ff745ab5ad9125060bd2cb90250\",\"git_blob\":\"63168e77aabcd7f8e06496736d3c32b042c404f9\"},\"original_manifest\":{\"bytes\":99346,\"sha256\":\"6fadc917b9e9946b16d3087034f8f6f6f6df03c3e5ff961545c07d87bb712aa8\",\"git_blob\":\"d072f7165a6cdd42d908efbb73d6cd96b8e0718b\"},\"original_source_catalog\":{\"bytes\":277427,\"sha256\":\"3a6ff8e92f5cebc3bcfda85c075a5d825a358fbf4436b9c627eec376f94b59da\",\"git_blob\":\"962c70005d9ef69ac1594f3299343a756b3e1b22\"},\"original_provider_catalog\":{\"bytes\":288650,\"sha256\":\"1c01b4cef77ea25de1c93f597e563cf04548a7c20ed712458c3fa43e9b33a8b8\",\"git_blob\":\"a7fe1217459da0ffbf7db68ccd3e3e100e4ecda4\"},\"original_creation_custody\":{\"bytes\":91449,\"sha256\":\"181dbf7492ed1efaff5b9e3d7de7fd84a053dabd1d50a494fcd365319202afcc\",\"git_blob\":\"3b0a4a5feb9f3db7a81a050cbc09411c8fc1b115\"},\"original_actual_authority\":{\"bytes\":278523,\"sha256\":\"f374fd39216c9c4a6d7a9514e72e35bfe6e463537734dde5e30f75de067cfe56\",\"git_blob\":\"6403fcd701e4acca6df9dd449acf04c71ee1815d\"},\"original_summary\":{\"bytes\":72162,\"sha256\":\"a32bd12c67b83e3f4955131b47d13349f2ff0fdd5a0d39030f0b5fd0693990a0\",\"git_blob\":\"f097bb839993ddece5c4d97677033351987bf2ff\"},\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4864,\"sha256\":\"a59f73bd2d5c3029d974d73fa424c6e1f07b9c1606ccee5c614a2e49333daf6c\",\"git_blob\":\"ccb0fc9e634cf8f7304c8d6a4dca86b443cec33b\"},\"physical_readback\":{\"bytes\":999484,\"sha256\":\"7b6a8ab4359c11e44c011a90448d078e3089a61367c356e670c6f5206dc62aa4\",\"git_blob\":\"88368b0e444c1af9dc083f353119cc2462ea917d\"},\"materialization\":{\"bytes\":9070,\"sha256\":\"d5185a298188080b74973b5d336d87c1043a7e44d8b58e7a02a64f6641e77d4b\",\"git_blob\":\"34d39642a0e51b191e54ac31257c482e992a81c7\"},\"physical_path\":\"research/checkpoints/original196-h10-part01-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart01.olean\",\"physical_commit\":\"80abb7663798448a371d9873016163e4f93377f9\",\"original_transport_manifest\":{\"bytes\":2936,\"sha256\":\"e3582f060e37aa5ccad9de3e7aab80107e15cc550dd83fcc9dc0c0c5a9d71ea9\",\"git_blob\":\"2da9eaed4ab9295161e3df09f5be00e206f37152\"}},{\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart01\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":92756,\"sha256\":\"2d4bb35ce55f2302368bd7eb25c1faead0f480e370173e419c63d33711fbabb6\",\"git_blob\":\"e8304087bb89b31b21d83895c612c779cf2c1020\"},\"root_adoption\":{\"bytes\":16775,\"sha256\":\"4393e5395016d950e4b05c47b9faccb19a7e5401694fb65676ff4277c6dc0690\",\"git_blob\":\"c9471d4215302b48b17027130192760c2092e1f8\"},\"original_run\":\"53261967487\",\"original_job\":164942825737,\"original_head\":\"e96851ddb4226b8eac6f911dfb5a90324e5f6d70\",\"original_target_index\":1,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[],\"imported_full_type_names\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_mem\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.survivor_has_third_history\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.third_image_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_domain_fibre_iff\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.literal196_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.canonical_fibre_restriction\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.mod_eleven_ready_step\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.validPredecessors\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.valid_predecessors_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenHistory\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.historyCheck\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_check_exact\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_ready\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_original_forward_closed\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.history_supplies_third\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_false_from_parent_cover\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_true_from_parent\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_000\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_001\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_002\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_003\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_004\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_005\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_006\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_007\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_008\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_009\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_010\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_011\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_012\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_013\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_014\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_015\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_016\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_017\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_018\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_019\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_020\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_021\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.h10_parent_cover_022\"],\"imported_full_type_driver\":{\"bytes\":9849,\"sha256\":\"88bebab9486488212b62d7fbd5adce69c48fe91b57408803b2c15f4d5d973e6c\",\"git_blob\":\"6feac4081b56b35cf1516c34982faca00735d12f\"},\"original_manifest\":{\"bytes\":109233,\"sha256\":\"c9f22f7dd4016e581cf8b25f86e160848f7284cfd2686ea5929e08ce674ffb5a\",\"git_blob\":\"317da2d8fce9dae1532618722de7e8a65e080021\"},\"original_source_catalog\":{\"bytes\":178557,\"sha256\":\"dc5a003349fb38384ab264be5a024271876cfbc9e83b1da81384886fb14e92e9\",\"git_blob\":\"d433ac5f2d722569ddb087241d8615520ab96c43\"},\"original_provider_catalog\":{\"bytes\":301209,\"sha256\":\"085b26072787c4cb109c848de94a108339cf9af265ce2ee26ca6341099886c57\",\"git_blob\":\"7aa498c7a137951ce42c31d7767a410d869227d6\"},\"original_actual_authority\":{\"bytes\":1547575,\"sha256\":\"52fb61e32b1997d0b03509cdbb15adebdaec78a1f1595c5ef8fb63bc93c91bac\",\"git_blob\":\"53dcac1b0b298a96fe8bc8774b7c949c26916075\"},\"original_summary\":{\"bytes\":117474,\"sha256\":\"4f5f83abf6d28de2e5a6095cbbc4fe7b47ffc395cd0073aa8837202966570762\",\"git_blob\":\"1981fd8f99eeb817c337c8d61faf3d7aa7f6d8e7\"},\"original_binding\":{\"bytes\":11232,\"sha256\":\"fa69dcca922990f633c12e1f7efd829ee9ea235101952996f8d65e292904b06a\",\"git_blob\":\"2db7133c1ac338b10f9df5358169fe4719d06edc\"},\"original_binding_commit\":\"4bd78f5bd22cb3e182b5cd11d241adfc625b566c\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4875,\"sha256\":\"7a2001a0cd78ad669d189f3a4fb483106061cb94a1a115b3dc9135e628ecad43\",\"git_blob\":\"d405c624e3f96e3752354b365926aea38df816e1\"},\"physical_readback\":{\"bytes\":760577,\"sha256\":\"5655b769f41890b4da3f9db5c0c78e51130e7bab149752ffadd9c1352a765ea5\",\"git_blob\":\"3e9f08cb856f04ffd6683c213331af2697ec3a9e\"},\"materialization\":{\"bytes\":6697,\"sha256\":\"d3913d84db5bcfea5ea43e219d1cadb92a401afaa3668e20772eb0182be617f1\",\"git_blob\":\"46f66f07d8d4e330e0ca7da6c622b0ef6779f7f5\"},\"physical_path\":\"research/checkpoints/original196-h10-part02-object-once-transport01/object/P196/OriginalCountObserver/ThirdModElevenFibreThirtyNinePart02.olean\",\"physical_commit\":\"7fa382cd34090ea4313d517bc3008276e1b89d52\",\"original_transport_manifest\":{\"bytes\":2941,\"sha256\":\"208374292616a0701a16c87bb6056b6673adb90f95a6bde9c52f3db2b54d4e45\",\"git_blob\":\"1ec0bcf4428d40730bafa92efa98691f892d243d\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7027,\"sha256\":\"8f585851208fed495c497038e0a1e242ca6b18271b1e13899783380e91dc4ec9\",\"git_blob\":\"67ca3fa2530fac439e961c9697d3ed2e6b6cf417\"},\"object\":{\"bytes\":359984,\"sha256\":\"5ff85b06f680a4bcbcd4a22b5c35b1d585f90d407d90e31f5cdc94af34622b98\",\"git_blob\":\"a220b5195bc4363fed4432d7d70b1441dbb88a8d\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"P196.OriginalCountObserver.StageThirtyThreeWords\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":359984,\"sha256\":\"5ff85b06f680a4bcbcd4a22b5c35b1d585f90d407d90e31f5cdc94af34622b98\",\"git_blob\":\"a220b5195bc4363fed4432d7d70b1441dbb88a8d\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":41713,\"sha256\":\"29f8647fc283643ea411921e065d67c26f3d53b5300e58a61dce016c71475ab0\",\"git_blob\":\"deb57fd09e1c32c7e977f77f5b63613a97676a13\"},\"root_adoption\":{\"bytes\":9503,\"sha256\":\"3bf4c10f0f06ac7443a8115f298b9eee86a9e4c390a18c66205aeb9fc4b80143\",\"git_blob\":\"c203d48db1e3c783781d5fcc8b2310637a5d4a7a\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\\n\",\"original_run\":53248270119,\"original_head\":\"ef3724ec6ca7fcb7879a0c95c0345170fda77a4b\",\"original_job\":164899345240,\"original_attempt\":1,\"original_invocations\":1,\"exact_transport_receipt\":{\"bytes\":4875,\"sha256\":\"0bd519e7e7614304a8c0eff817b4708d8c5fa37a1d5b7c0b6a85f8009f8e2387\",\"git_blob\":\"82fa2e737a036f73aaa622a40d024215b96781ce\"},\"full_binary_readback\":{\"bytes\":498433,\"sha256\":\"8bea920c176e8b183c180e8c65465db35833324cd4fbe8067c0732aff9b5cea1\",\"git_blob\":\"1621a593b942292d03998edfd06524f61c60b2a3\"},\"root_reconstruction\":{\"bytes\":4765,\"sha256\":\"f3f5a7a5d449a5db09272cad8eec08f459985505d59a061228d4251f5646aebd\",\"git_blob\":\"26c26d56383bb7565b6341463d244fbdee8090e5\"},\"physical_commit\":\"11637decffb4efaa32ede1ab8bd07401d6318deb\",\"physical_path\":\"research/checkpoints/original196-stage33-certificate-support-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreeCertificateSupport.olean\",\"physical_copy_available\":true,\"no_compile\":true,\"no_replay\":true},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"object\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_run\":\"53272308018\",\"original_job\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_target_index\":3,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_names\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_driver\":{\"bytes\":1910,\"sha256\":\"569c3a8775050daaef551a80aaa02ed86327445643dc61a44471ffc0345bb335\",\"git_blob\":\"7d7874b8316e0837673e6b764a835dd6f57dbb30\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"original_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"original_binding\":{\"bytes\":10423,\"sha256\":\"62488eb2ed77fa27f479341065b909131c29bbc0978606ede728755d995f6d66\",\"git_blob\":\"ef24614320f104e52445576f1821a153a50849a0\"},\"original_binding_commit\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4837,\"sha256\":\"4902a90235a7135c21facbe7dac5e6facbb0386e13680b8976ba8b8f16a7bd32\",\"git_blob\":\"442a9e15d77f5a55c328acbdf5b488f4917fe529\"},\"physical_readback\":{\"bytes\":1099261,\"sha256\":\"9ba7b4217df98b05ce65a569ed931ca5d2e052af5cc68a51460a9d0a8fe37e53\",\"git_blob\":\"488f728554720f5afba657f8f2971dd8752d2ca8\"},\"materialization\":{\"bytes\":9113,\"sha256\":\"f417dd2c78fb5eada4cda508b7bf04d7450246f8ee5fbdfedae4c27d49eef42e\",\"git_blob\":\"c399f96cb8007aee9752285bcbd0697fcc5655d0\"},\"physical_path\":\"research/checkpoints/original196-safe-ancestry-object-once-transport01/object/P196/OriginalCountObserver/HistoryTenBadSafeAncestry.olean\",\"physical_commit\":\"7ccffe993210b95114e8db7dbed0472a6383fc24\",\"original_transport_manifest\":{\"bytes\":2913,\"sha256\":\"d4e5e045c0a75e724a9825df5371f1143a33fe78fbb21da23b433c0077bc6262\",\"git_blob\":\"ad2431171f0d2227edb2e7fedc9b794b58acb53f\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}]")

LITERAL89_COPY_AUTHORITY_PINS = json.loads("{\"support26\":{\"bytes\":98180,\"sha256\":\"2f21b8dba3802bc5188a39f58ad113f528358f2dca9ea1a6bd7117c40d2e1168\",\"git_blob\":\"b80ca55fef08829e27b4a5e3ba2246b51c8c155f\"},\"history24\":{\"bytes\":1336017,\"sha256\":\"0b343e587e9ecf0d1e01d9e02ebb055eaeaeafbca1c16495f4a76fdbd7287cf9\",\"git_blob\":\"1396745ad15e58cefc98de2f6c03781c8828291d\"},\"source_union\":{\"bytes\":107431,\"sha256\":\"0704785896bb2a4a17eff478acaf114c89292d9b3090ec8555d025cf8492ac5c\",\"git_blob\":\"1675e6d895e28b7efa27e69edf622fbd974115d3\"},\"support_original_evidence\":{\"receipt\":{\"bytes\":41713,\"sha256\":\"29f8647fc283643ea411921e065d67c26f3d53b5300e58a61dce016c71475ab0\",\"git_blob\":\"deb57fd09e1c32c7e977f77f5b63613a97676a13\"},\"adoption\":{\"bytes\":9503,\"sha256\":\"3bf4c10f0f06ac7443a8115f298b9eee86a9e4c390a18c66205aeb9fc4b80143\",\"git_blob\":\"c203d48db1e3c783781d5fcc8b2310637a5d4a7a\"},\"manifest\":{\"bytes\":57652,\"sha256\":\"e390175d6436c7838d9399435a6e8b6924d656d88d7e5dd6c23b3f3a9699cb2d\",\"git_blob\":\"f1982342eedb7d501060bd4b60345934c99a4bdf\"},\"source_catalog\":{\"bytes\":24865,\"sha256\":\"b3a501b805ab583bc0a28e368540d181ebdf8bb5feebb0bd1501f47fd930f21c\",\"git_blob\":\"b75352dd9cb5c6e4b20a5bb72d0e2e545aa9a9fc\"},\"actual_metadata\":{\"bytes\":43946,\"sha256\":\"5c39c5cdb92a6279998b31f59b1a8fdebd90acf322280a5ba9235267554c8ab0\",\"git_blob\":\"973ef1da61b092246d0cf6a795ce6a5b05250aeb\"},\"original_authority\":{\"bytes\":88933,\"sha256\":\"ad4a343fb7d7ead50d35c4bb0dc67dafe9b64b85e1e8d84d566c6292afb002af\",\"git_blob\":\"dc12f4fff83de69eea8cfa651eaeecfb2c48e011\"},\"creation\":{\"bytes\":95141,\"sha256\":\"3233bc74df6f2c26327e2d5fcbf961c4dd3473327f37979f84bcf5f0a61ee18e\",\"git_blob\":\"98904c3bc9ac67bd10425bc1e84d982b219f45e2\"},\"transport\":{\"bytes\":4875,\"sha256\":\"0bd519e7e7614304a8c0eff817b4708d8c5fa37a1d5b7c0b6a85f8009f8e2387\",\"git_blob\":\"82fa2e737a036f73aaa622a40d024215b96781ce\"},\"transport_manifest\":{\"bytes\":2973,\"sha256\":\"dab755dd64ae84aa995589610d725311e35ce3f6db44bad3b8bfd834ce6e23bf\",\"git_blob\":\"10569be3c7e23ebd9c9e2b81733d8289076c7236\"},\"reconstruction\":{\"bytes\":4765,\"sha256\":\"f3f5a7a5d449a5db09272cad8eec08f459985505d59a061228d4251f5646aebd\",\"git_blob\":\"26c26d56383bb7565b6341463d244fbdee8090e5\"},\"physical\":{\"bytes\":498433,\"sha256\":\"8bea920c176e8b183c180e8c65465db35833324cd4fbe8067c0732aff9b5cea1\",\"git_blob\":\"1621a593b942292d03998edfd06524f61c60b2a3\"}}}")

STAGE33_SUPPORT_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7027,\"sha256\":\"8f585851208fed495c497038e0a1e242ca6b18271b1e13899783380e91dc4ec9\",\"git_blob\":\"67ca3fa2530fac439e961c9697d3ed2e6b6cf417\"},\"object\":{\"bytes\":359984,\"sha256\":\"5ff85b06f680a4bcbcd4a22b5c35b1d585f90d407d90e31f5cdc94af34622b98\",\"git_blob\":\"a220b5195bc4363fed4432d7d70b1441dbb88a8d\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"P196.OriginalCountObserver.StageThirtyThreeWords\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":359984,\"sha256\":\"5ff85b06f680a4bcbcd4a22b5c35b1d585f90d407d90e31f5cdc94af34622b98\",\"git_blob\":\"a220b5195bc4363fed4432d7d70b1441dbb88a8d\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":41713,\"sha256\":\"29f8647fc283643ea411921e065d67c26f3d53b5300e58a61dce016c71475ab0\",\"git_blob\":\"deb57fd09e1c32c7e977f77f5b63613a97676a13\"},\"root_adoption\":{\"bytes\":9503,\"sha256\":\"3bf4c10f0f06ac7443a8115f298b9eee86a9e4c390a18c66205aeb9fc4b80143\",\"git_blob\":\"c203d48db1e3c783781d5fcc8b2310637a5d4a7a\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"imported_audit_source_utf8\":\"import P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\\n\\n#print axioms P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\\n\",\"original_run\":53248270119,\"original_head\":\"ef3724ec6ca7fcb7879a0c95c0345170fda77a4b\",\"original_job\":164899345240,\"original_attempt\":1,\"original_invocations\":1,\"exact_transport_receipt\":{\"bytes\":4875,\"sha256\":\"0bd519e7e7614304a8c0eff817b4708d8c5fa37a1d5b7c0b6a85f8009f8e2387\",\"git_blob\":\"82fa2e737a036f73aaa622a40d024215b96781ce\"},\"full_binary_readback\":{\"bytes\":498433,\"sha256\":\"8bea920c176e8b183c180e8c65465db35833324cd4fbe8067c0732aff9b5cea1\",\"git_blob\":\"1621a593b942292d03998edfd06524f61c60b2a3\"},\"root_reconstruction\":{\"bytes\":4765,\"sha256\":\"f3f5a7a5d449a5db09272cad8eec08f459985505d59a061228d4251f5646aebd\",\"git_blob\":\"26c26d56383bb7565b6341463d244fbdee8090e5\"},\"physical_commit\":\"11637decffb4efaa32ede1ab8bd07401d6318deb\",\"physical_path\":\"research/checkpoints/original196-stage33-certificate-support-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreeCertificateSupport.olean\",\"physical_copy_available\":true,\"no_compile\":true,\"no_replay\":true}")

STAGE33_SUPPORT_EVIDENCE_PINS = json.loads("{\"receipt\":{\"bytes\":41713,\"sha256\":\"29f8647fc283643ea411921e065d67c26f3d53b5300e58a61dce016c71475ab0\",\"git_blob\":\"deb57fd09e1c32c7e977f77f5b63613a97676a13\"},\"adoption\":{\"bytes\":9503,\"sha256\":\"3bf4c10f0f06ac7443a8115f298b9eee86a9e4c390a18c66205aeb9fc4b80143\",\"git_blob\":\"c203d48db1e3c783781d5fcc8b2310637a5d4a7a\"},\"manifest\":{\"bytes\":57652,\"sha256\":\"e390175d6436c7838d9399435a6e8b6924d656d88d7e5dd6c23b3f3a9699cb2d\",\"git_blob\":\"f1982342eedb7d501060bd4b60345934c99a4bdf\"},\"source_catalog\":{\"bytes\":24865,\"sha256\":\"b3a501b805ab583bc0a28e368540d181ebdf8bb5feebb0bd1501f47fd930f21c\",\"git_blob\":\"b75352dd9cb5c6e4b20a5bb72d0e2e545aa9a9fc\"},\"actual_metadata\":{\"bytes\":43946,\"sha256\":\"5c39c5cdb92a6279998b31f59b1a8fdebd90acf322280a5ba9235267554c8ab0\",\"git_blob\":\"973ef1da61b092246d0cf6a795ce6a5b05250aeb\"},\"original_authority\":{\"bytes\":88933,\"sha256\":\"ad4a343fb7d7ead50d35c4bb0dc67dafe9b64b85e1e8d84d566c6292afb002af\",\"git_blob\":\"dc12f4fff83de69eea8cfa651eaeecfb2c48e011\"},\"creation\":{\"bytes\":95141,\"sha256\":\"3233bc74df6f2c26327e2d5fcbf961c4dd3473327f37979f84bcf5f0a61ee18e\",\"git_blob\":\"98904c3bc9ac67bd10425bc1e84d982b219f45e2\"},\"transport\":{\"bytes\":4875,\"sha256\":\"0bd519e7e7614304a8c0eff817b4708d8c5fa37a1d5b7c0b6a85f8009f8e2387\",\"git_blob\":\"82fa2e737a036f73aaa622a40d024215b96781ce\"},\"transport_manifest\":{\"bytes\":2973,\"sha256\":\"dab755dd64ae84aa995589610d725311e35ce3f6db44bad3b8bfd834ce6e23bf\",\"git_blob\":\"10569be3c7e23ebd9c9e2b81733d8289076c7236\"},\"reconstruction\":{\"bytes\":4765,\"sha256\":\"f3f5a7a5d449a5db09272cad8eec08f459985505d59a061228d4251f5646aebd\",\"git_blob\":\"26c26d56383bb7565b6341463d244fbdee8090e5\"},\"physical\":{\"bytes\":498433,\"sha256\":\"8bea920c176e8b183c180e8c65465db35833324cd4fbe8067c0732aff9b5cea1\",\"git_blob\":\"1621a593b942292d03998edfd06524f61c60b2a3\"}}")

STAGE33_SUPPORT_UNION_ROW = json.loads("{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7027,\"sha256\":\"8f585851208fed495c497038e0a1e242ca6b18271b1e13899783380e91dc4ec9\",\"git_blob\":\"67ca3fa2530fac439e961c9697d3ed2e6b6cf417\"},\"object\":{\"bytes\":359984,\"sha256\":\"5ff85b06f680a4bcbcd4a22b5c35b1d585f90d407d90e31f5cdc94af34622b98\",\"git_blob\":\"a220b5195bc4363fed4432d7d70b1441dbb88a8d\"},\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"P196.OriginalCountObserver.StageThirtyThreeWords\"],\"status\":\"ORIGINAL_FULL_PASS_COPIED_ONLY\",\"qualified_receipt\":{\"bytes\":41713,\"sha256\":\"29f8647fc283643ea411921e065d67c26f3d53b5300e58a61dce016c71475ab0\",\"git_blob\":\"deb57fd09e1c32c7e977f77f5b63613a97676a13\"},\"root_adoption\":\"c203d48db1e3c783781d5fcc8b2310637a5d4a7a\",\"physical\":\"1621a593b942292d03998edfd06524f61c60b2a3\",\"transport\":\"82fa2e737a036f73aaa622a40d024215b96781ce\",\"reconstruction\":\"26c26d56383bb7565b6341463d244fbdee8090e5\",\"payload_commit\":\"11637decffb4efaa32ede1ab8bd07401d6318deb\",\"qualification_text\":\"Exact accepted Support receipt and its original copied context; no recompile or replay authorized.\"}")

STAGE33_SUPPORT_ORIGINAL_BINDING = json.loads("{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53248270119\",\"run_attempt\":1,\"head\":\"ef3724ec6ca7fcb7879a0c95c0345170fda77a4b\",\"workflow_id\":477435528,\"workflow_path\":\".github/workflows/original196-stage33-support67ca-one-source-current26-artifact-only.yml\",\"job_id\":164899345240,\"job_name\":\"Original196 stage33 Support67ca one source current26 artifact-only\",\"owner_anchor\":8297535583,\"claim_marker\":\"ORIGINAL196_STAGE33_SUPPORT67CA_ONE_SOURCE_CURRENT26_ARTIFACT_ONLY_HOSTED_RESERVED\",\"manifest\":{\"bytes\":57652,\"sha256\":\"e390175d6436c7838d9399435a6e8b6924d656d88d7e5dd6c23b3f3a9699cb2d\",\"git_blob\":\"f1982342eedb7d501060bd4b60345934c99a4bdf\"},\"controller\":{\"bytes\":426227,\"sha256\":\"317ef4f5947c91535355833dbc1f637ac89cd399959295ba9b9187870aad3955\",\"git_blob\":\"7a0ed453dbd053faef1ff4d9d327cff11ac5877d\"},\"source_catalog\":{\"bytes\":24865,\"sha256\":\"b3a501b805ab583bc0a28e368540d181ebdf8bb5feebb0bd1501f47fd930f21c\",\"git_blob\":\"b75352dd9cb5c6e4b20a5bb72d0e2e545aa9a9fc\"},\"provider_catalog\":{\"bytes\":98180,\"sha256\":\"2f21b8dba3802bc5188a39f58ad113f528358f2dca9ea1a6bd7117c40d2e1168\",\"git_blob\":\"b80ca55fef08829e27b4a5e3ba2246b51c8c155f\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7027,\"sha256\":\"8f585851208fed495c497038e0a1e242ca6b18271b1e13899783380e91dc4ec9\",\"git_blob\":\"67ca3fa2530fac439e961c9697d3ed2e6b6cf417\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18444359413,\"initial_context_artifact\":18444174926,\"direct_project_dependency_plan\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"object\":{\"bytes\":887168,\"sha256\":\"2cfb097157babe626a7bb3342baa5d5676a8beb13a3378b79b936cd21084a94e\",\"git_blob\":\"b757542b09cf6aeca249396fb512bad7c1613cf8\"}},{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"object\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"}}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\"4352d49a986003e9fe1dab52714233109faf099a\",\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\"cec139129bd249c277312632f7dc9a6589dd71ab\",\"0bbb3d636457794a2c78b871bd5b1232e62509af\",\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\"9db953ecf6fdbe4ab107beeda095cc908102065d\",\"27a2eeb40209a286211c29655cb4267722821a76\",\"0090cae452815e673d5cae15f407dfadf7060fd1\",\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\",\"deefa852a33bb36b3453898fae41bbe482581f65\",\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\",\"eb6427cbfece9037750ae3695212b676c13b1303\",\"d144cb12e030ff07054a1e98d8aeba520c99434f\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/67ca3fa2530fac439e961c9697d3ed2e6b6cf417.json\"}")

SUPPORT26_AUTHORITY_CATALOG = None
HISTORY24_AUTHORITY_CATALOG = None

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























def build_imported_audit(target):
    matches = [s for s in TARGET_SPECS if s["module"] == target["module"]]
    if len(matches) != 1 or target["module"] not in TYPED_DRIVER_SPECS:
        raise RuntimeError("Unselected literal89 source imported driver")
    specification = matches[0]
    driver = TYPED_DRIVER_SPECS[target["module"]]
    if (target["source_identity"] != specification["source"]
            or target["audit_bindings"] != driver["bindings"]
            or target["expected_audit_count"] != len(specification["audits"])
            or target["expected_imported_audit_count"] != len(specification["imported_audits"])
            or target["exact_ordered_audit_names"] != specification["audits"]
            or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
            or target["imported_api_bindings"] != []
            or target["imported_type_check_names"] != specification["type_checks"]
            or target["full_imported_type_assertions"] != specification["full_imported_type_assertions"]
            or target["full_imported_type_assertions"] != driver["full_type_assertions"]
            or target["imported_audit_source_utf8"] != driver["text"]
            or target["imported_audit_source_identity"] != driver["identity"]
            or target["data_only"] != specification["data_only"]):
        raise RuntimeError("Exact literal89 source-author public-type driver differs")
    checked(driver["text"].encode(), driver["identity"], "Exact literal89 complete types and fully qualified audits")
    return driver["text"]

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
            or M["prior_source_current_disposition"] != "SIX_FRESH_LITERAL89_SOURCES_EXACT_CURRENT33_NO_REPLAY"):
        raise RuntimeError("Excluded prior sources must not be admitted to this cohort")
    source_review = M["review_evidence"]["source_review"]
    if source_review != SOURCE_REVIEW_SPEC:
        raise RuntimeError("Exact six-source distinct review map is still required")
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact six reviewed literal89 source catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact thirty-three already qualified literal89 prerequisite copies")
    if CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 6 or len(TARGET_SPECS) != 6:
        raise RuntimeError("Exactly the six peer-closed literal89 sources are selected")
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
                or target["expected_imported_audit_count"] != len(specification["imported_audits"])
                or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
                or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != specification["type_checks"]
                or len(target["audit_bindings"]) != len(specification["audits"])
                or any(b["declaration_visibility"] != "public" for b in target["audit_bindings"])):
            raise RuntimeError("Literal inline/imported public audit binding differs")
        if source["git_blob"] in protected or any(source["git_blob"] in v or source["sha256"] in v for v in snapshot_values.values()):
            raise RuntimeError("Selected source is consumed, held, accepted or already recorded")
        build_imported_audit(target)
        if re.search(r"\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b", target["full_source_utf8"]):
            raise RuntimeError("Forbidden executable source construct")
        if re.search(r"^\s*#(?:eval|reduce)\b", target["full_source_utf8"], re.M):
            raise RuntimeError("Unplanned evaluation command")
        diagnostic_lines = re.findall(r"^[ \t]*(#check[^\r\n]*)$", target["full_source_utf8"], re.M)
        if (diagnostic_lines != specification["diagnostic_directives"]
                or target["literal_diagnostic_directives"] != specification["diagnostic_directives"]
                or target["ordered_diagnostic_names"] != specification["diagnostic_names"]):
            raise RuntimeError("Literal89 exact diagnostic whitelist differs")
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
            or CATALOG["audit_vector"] != [8, 2, 0, 0, 3, 5]
            or CATALOG["imported_full_type_vector"] != [8, 3, 0, 0, 3, 5]
            or CATALOG["imported_audit_vector"] != [8, 2, 0, 0, 3, 5]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact five-edge literal89 dependency/type/audit vectors differ")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    configure_deadline()
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 6, "inline_audits": 18, "imported_audits": 18,
        "imported_full_type_assertions": 19, "source_diagnostic_lines": 0,
        "accepted": 12, "owned_PASS": 21, "native_inline_only": 0,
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
    name = "original89-first-hit-six-source-current33-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_LITERAL89_THIRTY_THREE_COPY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 12, "original_FULL_PASS_providers": 21,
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
                "command_template": "LITERAL_REVIEWED_FULL_TYPE_ASSERTIONS_AND_EXACT_AXIOM_NAMES",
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
    if (block.get("schema") != "FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1"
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
    if len(INITIAL_PROVIDER_MODULES) != 33:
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
        CONTROL_STAGE = "EXACT_THIRTY_THREE_LITERAL89_ACCEPTED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_SIX_FRESH_LITERAL89_SOURCE_CHECK"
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
    if (len(available) != 22 or p["module"] in available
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

def validate_support26_copy_authority():
    # The historical function name is retained; current selection is exactly twenty-six copies.
    expected = CURRENT_PROVIDER_SPECS
    if (SUPPORT26_AUTHORITY_CATALOG["schema"] != "P196_STAGE33_SUPPORT_EXACT_TWENTY_SIX_COPY_CATALOG_V1"
            or SUPPORT26_AUTHORITY_CATALOG["status"] != "ALL_TWENTY_SIX_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or SUPPORT26_AUTHORITY_CATALOG["count"] != 26 or SUPPORT26_AUTHORITY_CATALOG["accepted_pairs"] != PROVIDER_SPECS
            or SUPPORT26_AUTHORITY_CATALOG["compiled_proof_providers"] != expected[12:]
            or SUPPORT26_AUTHORITY_CATALOG["native_inline_providers"] != [] or SUPPORT26_AUTHORITY_CATALOG["donors"] != []
            or SUPPORT26_AUTHORITY_CATALOG["authorities"] != CURRENT_PROVIDER_AUTHORITY_PINS
            or SUPPORT26_AUTHORITY_CATALOG["runtime"] != COPY_RUNTIME
            or SUPPORT26_AUTHORITY_CATALOG["topological_order"] != [p["module"] for p in expected]
            or SUPPORT26_AUTHORITY_CATALOG["required_union"] != 26 or SUPPORT26_AUTHORITY_CATALOG["unused_providers"] != 0
            or SUPPORT26_AUTHORITY_CATALOG["current17_original_evidence"] != CURRENT17_PROOF_EVIDENCE_PINS
            or SUPPORT26_AUTHORITY_CATALOG["generic_original_checker_evidence"] != STAGE33_GENERIC_EVIDENCE_PINS
            or SUPPORT26_AUTHORITY_CATALOG["words_original_evidence"] != WORDS_EVIDENCE_PINS
            or SUPPORT26_AUTHORITY_CATALOG["stage33_three_original_evidence"] != STAGE33_THREE_ORIGINAL_PINS
            or SUPPORT26_AUTHORITY_CATALOG["stage33_three_raw_admission"] != STAGE33_THREE_RAW_ADMISSION_PIN
            or SUPPORT26_AUTHORITY_CATALOG["stage33_three_transport_evidence"] != STAGE33_THREE_TRANSPORT_PINS
            or SUPPORT26_AUTHORITY_CATALOG["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or SUPPORT26_AUTHORITY_CATALOG["object_bytes"] != sum(p["object"]["bytes"] for p in expected)):
        raise RuntimeError("Only the exact twenty-six qualified and physically available copies are selected")
    if (PINNED_RUNTIME["lean_binary_sha256"] != COPY_RUNTIME["compiler_sha256"]
            or PINNED_CHECKER["commit"] != COPY_RUNTIME["checker_revision"]
            or M["standard_object_catalog"] != COPY_RUNTIME["standard_object_catalog"]):
        raise RuntimeError("The current copied-object runtime compatibility differs")
    original17, _ = pinned_json(CURRENT_PROVIDER_AUTHORITY_PINS["original17_catalog"],
                                "Complete executed original seventeen-provider authority")
    original_generic, _ = pinned_json(CURRENT_PROVIDER_AUTHORITY_PINS["generic_two_catalog"],
                                      "Complete executed original generic pair authority")
    original_available = validate_original17_copy_authority(original17)
    available = {p["module"] for p in expected[:16]}
    excluded = COLLISION_COPIED_PROVIDERS[1]
    if (len(available) != 16 or available != original_available - {excluded["module"]}
            or excluded["source"]["git_blob"] != "8610cc84df29e818dbf7169ff52bf5093696adf1"
            or expected[:16] != original17["accepted_pairs"] + original17["compiled_proof_providers"][:4]):
        raise RuntimeError("The imported sixteen-provider projection differs")
    current_originals = validate_stage33_current17_originals(original17, available)
    validate_stage33_current17_transports(current_originals)
    for provider in CURRENT17_PROOF_COPY_SPECS:
        if provider["module"] in available or any(i.startswith("P196.") and i not in available for i in provider["imports"]):
            raise RuntimeError("Current17 original copies are not topologically closed")
        available.add(provider["module"])
    validate_accepted_generic_originals(original_generic, set())
    for provider in GENERIC_PROVIDER_SPECS:
        if provider["module"] in available or any(i.startswith("P196.") and i not in available for i in provider["imports"]):
            raise RuntimeError("The original generic copied pair is not topologically closed")
        available.add(provider["module"])
    validate_stage33_generic_original(available)
    available.add(STAGE33_GENERIC_COPY_SPEC["module"])
    validate_stage33_words_original(available)
    available.add(WORDS_PROVIDER_SPEC["module"])
    originals = validate_stage33_qualified_three_originals(available)
    validate_stage33_qualified_three_transports(originals)
    edges, topological = [], set()
    for provider in expected:
        module = provider["module"]
        if module in topological:
            raise RuntimeError("Duplicate selected copied module")
        for imported in provider["imports"]:
            if imported.startswith("P196."):
                if imported not in topological:
                    raise RuntimeError("The twenty-six-provider import order is not closed")
                edges.append({"module": module, "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external copied import")
        topological.add(module)
    if (available != topological or len(available) != 26 or len(edges) != 32
            or SUPPORT26_AUTHORITY_CATALOG["project_edges"] != edges or SUPPORT26_AUTHORITY_CATALOG["standard_roots"] != ["Std"]):
        raise RuntimeError("The exact twenty-six-provider project graph differs")
    return available

def validate_mod11_original_pass():
    global MOD11_COPY_VALIDATED
    if (len(MOD11_ORIGINAL_PROVIDER_SPECS) != 2 or len(PROVIDER_SPECS) != 12
            or [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}
                for row in MOD11_ORIGINAL_PROVIDER_SPECS]
               != [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}
                   for row in PROVIDER_SPECS[:2]]):
        raise RuntimeError("Historical mod11 two-provider tuples differ from current canonical first two")
    policy = MOD11_COPY_POLICY
    pins = policy["pins"]
    if (M["original_full_pass_copy_authority"] != MOD11_COPY_POLICY_PIN
            or HISTORY24_AUTHORITY_CATALOG["original_FULL_PASS_authority"] != MOD11_COPY_POLICY_PIN
            or HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"] != HISTORY24_COMPILED_PROVIDER_SPECS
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
            or HISTORY24_AUTHORITY_CATALOG["accepted_history_evidence_pins"] != pins
            or HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"] != HISTORY24_COMPILED_PROVIDER_SPECS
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
    evidence = HISTORY24_AUTHORITY_CATALOG["accepted_history_evidence"]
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
            and HISTORY24_AUTHORITY_CATALOG["accepted_d434_copy_authority"] == D434_COPY_POLICY_PIN,
            "current policy binding differs")
    require(policy["pins"]["original_providers"] == D434_ORIGINAL_PROVIDER_CATALOG_PIN,
            "original canonical12 provider identity differs")
    require(HISTORY24_AUTHORITY_CATALOG["count"] == 24
            and HISTORY24_AUTHORITY_CATALOG["accepted_pairs"] == PROVIDER_SPECS
            and HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"] == HISTORY24_COMPILED_PROVIDER_SPECS,
            "current exact24 provider tuples differ")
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
    require(original_p["count"] == 12 and original_p["accepted_pairs"] == PROVIDER_SPECS[:10]
            and original_p["compiled_proof_providers"] == [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]
            and original_p["topological_order"] == [q["module"] for q in PROVIDER_SPECS[:10] + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]],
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

def validate_h10_original_evidence():
    """Exact original three-target records; cached UTF8/JSON only, no original endpoint."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("H10 original authority: " + label)
    def value(wrapper):
        need(isinstance(wrapper, dict) and wrapper.get("isError") is False
             and isinstance(wrapper.get("structuredContent"), dict), "supported success wrapper")
        result = wrapper["structuredContent"]
        return json.loads(result["content"]) if isinstance(result.get("content"), str) else result
    policy, _ = pinned_json(H10_ACCEPTED_ORIGINAL_POLICY_PIN, "Exact original H10 zero-entry policy")
    need(policy == H10_ACCEPTED_ORIGINAL_POLICY, "literal policy")
    d = {}
    for name, pin in policy["pins"].items():
        if name in ("original_controller", "original_raw_admission"):
            if pin["git_blob"] not in H10_UTF8_CACHE:
                H10_UTF8_CACHE[pin["git_blob"]] = blob(pin["git_blob"])
            raw = H10_UTF8_CACHE[pin["git_blob"]]
            checked(raw, pin, "Original H10 " + name)
            d[name] = raw.decode("utf-8")
        else:
            d[name], _ = pinned_json(pin, "Original H10 " + name)
    old_m, old_c, old_p = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"]
    summary, adopted, authority = d["terminal_summary"], d["adoption"], d["original_actual_authority"]
    pins = policy["pins"]
    need(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and old_m["repository"] == REPO and old_m["branch"] == BRANCH
         and old_m["controller_identity"] == pins["original_controller"]
         and old_m["source_catalog"] == pins["original_source_catalog"]
         and old_m["provider_catalog"] == pins["original_provider_catalog"]
         and old_m["owner_anchor"] == policy["original_owner_anchor"]
         and old_m["workflow_path"] == policy["original_workflow_path"]
         and old_m["workflow_job_name"] == policy["original_job_name"]
         and old_m["claim_marker"] == policy["original_claim_marker"]
         and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
         and old_m["limits"] == PINNED_LIMITS, "original frozen runtime/ownership/catalogs")
    need(old_p["count"] == 13 and len(old_p["accepted_pairs"]) == 10
         and len(old_p["compiled_proof_providers"]) == 3
         and old_p["native_inline_providers"] == [] and old_p["donors"] == [],
         "original thirteen copied providers")
    need(len(old_c["sources"]) == 3 and old_c["audit_vector"] == [0, 0, 0]
         and old_c["imported_full_type_vector"] == [63, 42, 60],
         "original structural scope")
    for name, span in policy["original_entry_invariant_functions"].items():
        raw = d["original_controller"].encode("utf-8")[span["start_utf8"]:span["end_utf8"]]
        checked(raw, span["identity"], "Original H10 complete control-flow function " + name)
        need(raw.decode("utf-8").startswith("def " + name + "("), "original function boundary " + name)
    need(authority["manifest"] == pins["original_manifest"]
         and authority["controller"] == pins["original_controller"], "actual authority pins")
    run = value(authority["run"])
    jobs = value(authority["jobs"])["jobs"]
    matches = [j for j in jobs if j["id"] == policy["original_job_id"]]
    need(type(run["id"]) is int and run["id"] == int(policy["original_run_id"])
         and run["head_sha"] == policy["original_head"] and run["run_attempt"] == 1
         and run["workflow_id"] == policy["original_workflow_id"] and run["event"] == "push"
         and run["path"] == policy["original_workflow_path"] and len(matches) == 1,
         "original captured run/job identity")
    job = matches[0]
    need(job["run_id"] == run["id"] and job["head_sha"] == run["head_sha"]
         and job["name"] == policy["original_job_name"], "original captured job")
    need(summary["run_id"] == policy["original_run_id"] and type(summary["run_id"]) is str
         and summary["head"] == policy["original_head"]
         and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
         and summary["accepted_provider_compiles"] == 0 and summary["accepted_provider_replays"] == 0
         and summary["source_entry_claims_for_blocked_targets"] == 0
         and summary["repository_api_mutations"] == 0 and len(summary["targets"]) == 3,
         "original terminal summary")
    need(adopted["run"] == run["id"] and type(adopted["run"]) is int
         and adopted["job"] == job["id"] and adopted["head"] == policy["original_head"]
         and adopted["frozen_manifest"] == pins["original_manifest"]
         and adopted["actual_authority"] == pins["original_actual_authority"]
         and adopted["summary"] == pins["terminal_summary"]
         and adopted["status"] == "PART01_FULL_PASS_PART02_REJECTED_PART03_UNENTERED"
         and adopted["accepted_provider_replays"] == 0 and adopted["original_log_endpoint_calls"] == 1,
         "complete original Root disposition")
    raw_admission = d["original_raw_admission"]
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    need(raw_admission.count(begin) == 1 and raw_admission.count(end) == 1
         and raw_admission.index(begin) < raw_admission.index(end), "original admission delimiters")
    raw_json = raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()
    admission = json.loads(raw_json)
    need(admission == d["original_admission_parsed"] and admission == authority["admission"]
         and authority["raw_admission"] == raw_admission
         and set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
         and admission["schema"] == policy["original_admission_schema"]
         and admission["repository"] == REPO and type(admission["run_id"]) is str
         and admission["run_id"] == policy["original_run_id"]
         and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
         and admission["head"] == policy["original_head"]
         and admission["manifest"] == pins["original_manifest"] and len(admission["entries"]) == 3,
         "complete original accepted seven-field admission")
    owner = authority["owner_update"]
    owner_response, owner_readback = value(owner["original_response"]), value(owner["readback"])
    need(owner["arguments"]["repo_full_name"] == REPO
         and owner["arguments"]["comment_id"] == policy["original_owner_anchor"]
         and owner_response["id"] == policy["original_owner_anchor"]
         and owner_readback["id"] == policy["original_owner_anchor"]
         and owner["arguments"]["comment"] == owner_readback["body"]
         and raw_admission in owner_readback["body"]
         and owner_readback["body"].count(begin) == 1 and owner_readback["body"].count(end) == 1,
         "original owner update and whole readback")
    artifacts = value(authority["actual_artifacts"])["artifacts"]
    for label, expected_id in (("probe", policy["original_probe_artifact"]),
                               ("context", policy["original_context_artifact"])):
        hits = [a for a in artifacts if a["id"] == expected_id]
        need(len(hits) == 1 and hits[0]["expired"] is False
             and hits[0]["workflow_run"]["id"] == run["id"]
             and hits[0]["workflow_run"]["head_sha"] == run["head_sha"],
             "captured original " + label + " artifact")
    need(summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
         and summary["audit_probe"]["carrier"]["artifact_id"] == policy["original_probe_artifact"]
         and summary["initial_context_carrier"]["artifact_id"] == policy["original_context_artifact"],
         "original emitted context artifacts")
    need(len(authority["rendered_files"]) == 3 and len(authority["original_creations"]) == 3,
         "all original create captures retained")
    commits = {}
    for index, source_row in enumerate(old_c["sources"], 1):
        source = source_row["source_identity"]
        rendered = authority["rendered_files"][index - 1]
        custody = d["original_creation_custody_" + str(index)]
        captured = authority["original_creations"][index - 1]
        b = custody["binding"]
        path = policy["global_entry_prefix"] + "/" + source["git_blob"] + ".json"
        text = rendered["content_utf8"]
        checked(text.encode("utf-8"), rendered["content_identity"], "Original rendered H10 binding")
        need(rendered["target_index"] == index and rendered["path"] == path
             and rendered["binding"] == b and json.loads(text) == b
             and custody["binding_identity"] == rendered["content_identity"],
             "whole rendered/binding equality " + str(index))
        if index == 1:
            parent = old_p["compiled_proof_providers"][-1]
            dependency_plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": parent["module"],
                                "source": parent["source"], "object": parent["object"]}]
        else:
            parent = old_c["sources"][index - 2]
            dependency_plan = [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
                                "source": parent["source_identity"], "target_index": index - 1,
                                "ordered_audits": parent["exact_ordered_audit_names"],
                                "verification_scope": parent["verification_scope"],
                                "required_status": "REQUIRE_FULL_PASS",
                                "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]
        expected = {
            "schema": policy["original_binding_schema"],
            "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": BRANCH, "run_id": policy["original_run_id"], "run_attempt": 1,
            "head": policy["original_head"], "workflow_id": policy["original_workflow_id"],
            "workflow_path": policy["original_workflow_path"], "job_id": policy["original_job_id"],
            "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": source_row["module"],
            "source": source, "ordered_audits": source_row["exact_ordered_audit_names"],
            "verification_scope": source_row["verification_scope"], "proof_claim": source_row["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": policy["original_probe_artifact"],
            "initial_context_artifact": policy["original_context_artifact"],
            "direct_project_dependency_plan": dependency_plan,
            "fresh_dependency_policy": old_m["fresh_dependency_policy"],
            "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path}
        need(b == expected and len(b) == 31 and type(b["run_id"]) is str
             and type(b["run_attempt"]) is int and type(b["job_id"]) is int,
             "all original thirty-one binding fields " + str(index))
        arguments = custody["arguments"]
        response = value(custody["original_response"])
        full_commit = custody["full_creation_commit"]
        commit = response["commit_sha"]
        need(custody["tool"] == "mcp__codex_apps__github_create_file"
             and set(arguments) == {"repository_full_name", "branch", "path", "message", "content"}
             and arguments["repository_full_name"] == REPO and arguments["branch"] == BRANCH
             and arguments["path"] == path and arguments["content"] == text
             and custody["source_git_blob"] == source["git_blob"]
             and set(response) == {"commit_sha"}, "original supported create success " + str(index))
        need(full_commit == value(custody["full_commit_response"])
             and full_commit["sha"] == commit
             and [x["sha"] for x in full_commit["parents"]] == [custody["absence_head"]]
             and len(full_commit["files"]) == 1
             and full_commit["files"][0]["filename"] == path
             and full_commit["files"][0]["status"] == "added"
             and full_commit["files"][0]["sha"] == rendered["content_identity"]["git_blob"],
             "original sole-added commit " + str(index))
        file_wrapper = custody["full_file_readback"]
        need(file_wrapper.get("isError") is False, "original file readback success")
        file_readback = file_wrapper["structuredContent"]
        need(file_readback["encoding"] == "utf-8" and file_readback["content"] == text
             and file_readback["sha"] == rendered["content_identity"]["git_blob"]
             and file_readback["display_url"] == "https://github.com/" + REPO + "/blob/" + commit + "/" + path,
             "complete decoded UTF8 readback " + str(index))
        need(captured["target"] == index
             and captured["custody"] == pins["original_creation_custody_" + str(index)]
             and captured["original"] == {key: custody[key] for key in
                 ("tool", "source_git_blob", "arguments", "original_response", "full_creation_commit")},
             "original authority full create join " + str(index))
        expected_admission = {
            "source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
            "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": rendered["content_identity"], "sha_argument_supplied": False},
            "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "response": {"commit_sha": commit}}
        need(admission["entries"][index - 1] == expected_admission, "whole original admission entry " + str(index))
        commits[source["git_blob"]] = commit
        row = summary["targets"][index - 1]
        outcome = policy["original_original_source_outcomes"][index - 1]
        need(row["module"] == source_row["module"] and row["source"] == source
             and row["status"] == outcome["status"] and type(row["invocations"]) is int
             and row["invocations"] == outcome["invocations"]
             and row["record_path"] == "targets/target" + str(index).zfill(3) + ".json"
             and row["expected_existing_api_type_checks"] == source_row["imported_type_check_names"]
             and row["expected_public_theorem_audits"] == 0 and row["expected_imported_axiom_reports"] == 0,
             "exact terminal target outcome " + str(index))
    need(summary["root_bindings"] == commits, "original root bindings are commit strings")
    part03, held = summary["targets"][2], adopted["Part03"]
    need(part03["original_entry"] is None and part03["blocked_by"] == [old_c["sources"][1]["module"]]
         and held["status"] == part03["status"] and held["module"] == part03["module"]
         and held["source"] == part03["source"] and held["invocations"] == 0
         and held["original_entry"] is None and held["original_file_held"] is True
         and held["original_binding"] == pins["original_binding_3"]
         and held["original_creation_custody"] == pins["original_creation_custody_3"]
         and d["original_binding_3"] == d["original_creation_custody_3"]["binding"],
         "original held Part03 terminal and adoption")
    rejected = d["original_parent_receipt"]
    need(rejected["source"] == old_c["sources"][1]["source_identity"]
         and rejected["module"] == old_c["sources"][1]["module"]
         and rejected["status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
         and rejected["verification_status"] == rejected["status"]
         and rejected["invocations"] == 1 and set(rejected["stages"]) == {"compile"}
         and rejected["stages"]["compile"]["process_created"] is True
         and rejected["stages"]["compile"]["exit_code"] == 1
         and rejected["stages"]["compile"]["wall_timeout"] is False
         and "object" not in rejected
         and rejected["original_entry"]["binding"] == d["original_creation_custody_2"]["binding"]
         and rejected["original_entry"]["commit"] == commits[rejected["source"]["git_blob"]]
         and adopted["Part02"]["receipt"] == pins["original_parent_receipt"]
         and adopted["Part02"]["native_entries"] == 1 and adopted["Part02"]["replay_authorized"] is False,
         "consumed original Part02 failure")
    return d

def validate_part01_original_pass():
    """Copy the actually qualified Part01 object; no proof-stage or archive endpoint calls."""
    global PART01_COPY_VALIDATED
    def need(ok, label):
        if not ok:
            raise RuntimeError("H10 Part01 copied provider: " + label)
    policy, _ = pinned_json(PART01_COPY_POLICY_PIN, "Actual Part01 original PASS and RAW transport")
    need(policy == PART01_COPY_POLICY and policy["provider"] == PART01_PROVIDER_SPEC,
         "literal copy policy and provider")
    d = validate_h10_original_evidence()
    r = d["accepted_part01_receipt"]
    old_row = d["original_source_catalog"]["sources"][0]
    b = d["original_creation_custody_1"]["binding"]
    adoption = d["adoption"]["Part01"]
    source, obj = PART01_PROVIDER_SPEC["source"], PART01_PROVIDER_SPEC["object"]
    need(PART01_PROVIDER_SPEC in HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"]
         and PART01_PROVIDER_SPEC["transport"] == {"kind": "RAW_GIT", "payload": obj}
         and r["module"] == PART01_PROVIDER_SPEC["module"] and r["source"] == source
         and old_row["source_identity"] == source and old_row["module"] == r["module"]
         and r["exact_source_utf8"] == old_row["full_source_utf8"]
         and r["imports"] == PART01_PROVIDER_SPEC["imports"]
         and re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) == r["imports"],
         "complete source/module/import identity")
    checked(r["exact_source_utf8"].encode("utf-8"), source, "Original Part01 source")
    need(r["status"] == PASS and r["verification_status"] == PASS
         and r["invocations"] == 1 and type(r["invocations"]) is int
         and r["accepted_provider_compiles"] == 0 and r["accepted_provider_replays"] == 0
         and r["source_catalog"] == H10_ACCEPTED_ORIGINAL_POLICY["pins"]["original_source_catalog"]
         and r["source_catalog_index"] == 0
         and r["input_manifest"] == H10_ACCEPTED_ORIGINAL_POLICY["pins"]["original_manifest"]
         and r["source_commit"] == H10_ACCEPTED_ORIGINAL_POLICY["original_head"]
         and r["object"] == obj and r["source_after"] == source
         and r["provider_source_objects_unchanged"] is True
         and r["compile_preserved_before_checker"] is True
         and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
         "actual original per-module PASS")
    need(adoption["status"] == "ORIGINAL_FULL_PASS" and adoption["source"] == source
         and adoption["module"] == r["module"] and adoption["object"] == obj
         and adoption["receipt"] == policy["original_qualified_receipt"]
         and adoption["imported_full_type_assertions"] == 63
         and adoption["inline_axiom_audits"] == 0 and adoption["imported_axiom_audits"] == 0,
         "Root per-module adoption despite later rejection")
    need(r["expected_public_theorem_audits"] == 0 and r["expected_imported_axiom_reports"] == 0
         and r["expected_existing_api_type_checks"] == old_row["imported_type_check_names"]
         and len(r["expected_existing_api_type_checks"]) == 63
         and r["inline_axiom_audit"] == {"passed": True, "reports": [], "expected": []}
         and r["imported_axiom_audit"] == {"passed": True, "reports": [], "expected": []},
         "exact zero axiom reports and sixty-three full types")
    types = r["imported_api_type_checks"]
    need(types == {"names": old_row["imported_type_check_names"],
                   "command_template": "LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_ZERO_AXIOM_REPORTS",
                   "passed": True, "source": PART01_PROVIDER_SPEC["imported_full_type_driver"]}
         and types["names"] == PART01_PROVIDER_SPEC["imported_full_type_names"],
         "complete imported type assertion contract")
    checked(r["imported_audit_source_utf8"].encode("utf-8"), types["source"], "Original full Part01 type driver")
    need(r["imported_audit_source_utf8"] == old_row["imported_audit_source_utf8"]
         and types["source"] == old_row["imported_audit_source_identity"]
         and [b["qualified_name"] for b in old_row["imported_type_bindings"]] == types["names"]
         and all(b["command"] in r["imported_audit_source_utf8"] for b in old_row["imported_type_bindings"]),
         "literal imported driver construction")
    need(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
         "three original native gates")
    for stage in ("compile", "official_checker", "imported_axiom_audit"):
        s = r["stages"][stage]
        need(s["process_created"] is True and s["status"] == "COLLECTED"
             and type(s["pid"]) is int and s["pid"] > 0
             and s["exit_code"] == 0 and s["wall_timeout"] is False
             and 0 < s["elapsed_seconds"] <= PINNED_LIMITS["per_process_seconds"]
             and not re.search(r"(^|\n).*error:|sorryAx|INTERNAL PANIC", s["stdout"] + s["stderr"]),
             "actual bounded successful process " + stage)
        checked(s["stdout"].encode("utf-8"), s["stdout_identity"], "Original Part01 stdout " + stage)
        checked(s["stderr"].encode("utf-8"), s["stderr_identity"], "Original Part01 stderr " + stage)
    native_root = "/home/runner/work/_temp/original196-h10-prefix-three-current13-owner-repair01-artifact-only-" + H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"]
    module_path_text = r["module"].replace(".", "/")
    need(r["stages"]["compile"]["argv"] == [
             native_root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
             native_root + "/context/" + module_path_text + ".olean", module_path_text + ".lean"]
         and r["stages"]["official_checker"]["argv"] == [
             native_root + "/lean4checker/.lake/build/bin/lean4checker", "-v", r["module"]]
         and r["stages"]["official_checker"]["stdout"].strip() == "replaying " + r["module"]
         and r["stages"]["imported_axiom_audit"]["argv"] == [
             native_root + "/lean-4.19.0-linux/bin/lean", "-j1", native_root + "/Audit1.lean"]
         and all(s["cwd"] == native_root + "/context" for s in r["stages"].values()),
         "exact original compiler/checker/imported-driver arguments")
    need(r["runtime_integrity_before"] == policy["native_runtime"]
         and r["runtime_integrity_after"] == policy["native_runtime"]
         and policy["native_runtime"]["status"] == "EXACT"
         and policy["native_runtime"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
         and policy["native_runtime"]["standard_object_count"] == 1471
         and policy["native_runtime"]["standard_catalog"] == M["standard_object_catalog"]
         and len(r["object_versions"]) == 1
         and r["object_versions"][0]["stage"] == "compile"
         and r["object_versions"][0]["identity"] == obj, "same object and original runtime")
    e = r["original_entry"]
    creation = d["original_creation_custody_1"]
    commit = creation["original_response"]["structuredContent"]["commit_sha"]
    need(e["binding"] == b and e["binding_identity"] == creation["binding_identity"]
         and e["binding_path"] == b["global_entry_path"] and e["commit"] == commit
         and e["created_by_this_controller"] is False and e["readback_complete"] is True
         and e["source_invocations"] == 0 and e["repository_write_by_runner"] is False
         and e["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
         and e["once_only_claim_remains_held_on_any_failure"] is True
         and r["source_entry_claim_created"] is True and r["root_original_binding_exists"] is True
         and r["source_entry_claim_created_by_runner"] is False
         and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True,
         "original pre-Popen zero and final one-entry custody")
    need(e["creation_authority"] == {
        "original_connector_record": d["original_admission_parsed"]["entries"][0],
        "commit": commit, "single_added_file_commit_verified": True,
        "creation_method_authority": "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
        "HTTP_status_not_exposed_by_connector": True}, "complete original creation authority")
    need(e["resolved_project_providers_before_entry"] == [
        dict(b["direct_project_dependency_plan"][0], resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED")],
        "original accepted d434 dependency resolution")
    for key, artifact_id in (("compile_carrier", 18447531901), ("final_carrier", 18447921583)):
        carrier = r[key]
        need(carrier == adoption[key] and carrier["artifact_id"] == artifact_id
             and carrier["run"] == H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"]
             and carrier["head"] == H10_ACCEPTED_ORIGINAL_POLICY["original_head"]
             and carrier["immutable_overwrite"] is False and carrier["transport"]["exit_code"] == 0
             and carrier["transport"]["wall_timeout"] is False
             and carrier["transport"]["artifact_name"] == carrier["artifact_name"]
             and carrier["transport"]["package"] == carrier["package"], "original immutable carrier " + key)
    physical_inputs = {}
    for name in ("transport_receipt", "reconstruction", "physical_readback", "transport_manifest"):
        physical_inputs[name], _ = pinned_json(policy["pins"][name], "Part01 exact " + name)
    tr, rc, ph, tm = (physical_inputs[n] for n in
                      ("transport_receipt", "reconstruction", "physical_readback", "transport_manifest"))
    carrier, actual = r["compile_carrier"], policy["transport_run"]
    need(tr["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and tr["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
         and tr["repository"] == REPO and tr["source"] == source and tr["object"] == obj
         and type(tr["current_run"]) is str and tr["current_run"] == actual["run"]
         and tr["current_head"] == actual["head"] and tr["current_attempt"] == 1
         and type(tr["original_run"]) is int and tr["original_run"] == int(H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"])
         and tr["original_head"] == H10_ACCEPTED_ORIGINAL_POLICY["original_head"]
         and tr["original_full_PASS_receipt"] == policy["original_qualified_receipt"]
         and tr["Root_adoption"] == policy["Root_adoption"]
         and tr["manifest"] == policy["pins"]["transport_manifest"]
         and tr["artifact_id"] == carrier["artifact_id"] and tr["artifact_name"] == carrier["artifact_name"]
         and tr["outer_archive"] == carrier["outer_archive"] and tr["package"] == carrier["package"]
         and tr["package_member"] == carrier["package_member"]
         and tr["extracted_member"] == "object/" + module_path_text + ".olean",
         "actual transport original source/object/carrier joins")
    need(all(tr[k] == 0 for k in ("archive_extractions_to_filesystem", "checker_invocations",
         "compiler_invocations", "non_object_tar_file_contents_read", "original_job_log_endpoint_reads",
         "provider_rebuilds", "repository_mutations", "request_retries", "source_entries"))
         and tr["signed_redirect_authorization_forwarded"] is False
         and len(tr["requests"]) == 4 and all(q["method"] == "GET" for q in tr["requests"])
         and [q["status"] for q in tr["requests"]] == [200, 200, 302, 200]
         and [q["authorization_attached"] for q in tr["requests"]] == [True, True, True, False]
         and tr["limits"] == tm["limits"]
         and tr["elapsed_seconds"] <= tr["limits"]["wall_seconds"],
         "bounded four-GET copy-only transport")
    metadata = tr["artifact_metadata"]
    need(metadata["id"] == carrier["artifact_id"] and metadata["name"] == carrier["artifact_name"]
         and metadata["expired"] is False and metadata["size_in_bytes"] == carrier["outer_archive"]["bytes"]
         and metadata["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
         and metadata["workflow_run"]["id"] == int(H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"])
         and metadata["workflow_run"]["head_sha"] == H10_ACCEPTED_ORIGINAL_POLICY["original_head"],
         "original artifact metadata")
    need(rc["mode"] == "RAW_GIT" and rc["run"] == int(actual["run"])
         and rc["job"] == actual["job"] and rc["head"] == actual["head"]
         and rc["object"] == obj and rc["receipt"] == policy["pins"]["transport_receipt"]
         and rc["original_receipt"] == policy["original_qualified_receipt"]
         and rc["root_adoption"] == policy["Root_adoption"]
         and rc["frames"] == 48 and len(rc["chunks"]) == 45
         and rc["all_byte_hashes_exact"] is True and rc["original_endpoint_calls"] == 1
         and rc["no_new_mathematical_credit"] is True,
         "original bounded reconstruction")
    need(ph["schema"] == "P196_EXACT_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1"
         and ph["repository"] == REPO and ph["mode"] == "RAW_GIT"
         and ph["commit"] == actual["payload_main"] and ph["path"] == actual["path"]
         and ph["object"] == obj and ph["physical_payload"] == obj and ph["descriptor"] is None
         and ph["transport_receipt"] == policy["pins"]["transport_receipt"]
         and ph["root_reconstruction"] == policy["pins"]["reconstruction"]
         and ph["original_PASS_receipt"] == policy["original_qualified_receipt"]
         and ph["Root_adoption"] == policy["Root_adoption"]
         and ph["all_decoded_bytes_equal"] is True and ph["raw_git_availability_asserted"] is True
         and ph["proof_credit_added"] is False, "physical custody and original proof credit")
    wrapper = ph["supported_full_base64_response"]
    need(wrapper.get("isError") is False, "physical supported readback success")
    file_record = wrapper["structuredContent"]
    need(file_record["encoding"] == "base64" and file_record["sha"] == obj["git_blob"]
         and file_record["display_url"] == "https://github.com/" + REPO + "/blob/" + ph["commit"] + "/" + ph["path"]
         and len(file_record["content"]) <= 4 * ((obj["bytes"] + 2) // 3) + obj["bytes"] // 16 + 1024,
         "bounded full physical response")
    payload = base64.b64decode("".join(file_record["content"].split()), validate=True)
    checked(payload, obj, "All physical Part01 bytes")
    offset = 0
    for index, chunk in enumerate(rc["chunks"], 1):
        need(chunk["index"] == index and chunk["offset"] == offset
             and 0 < chunk["bytes"] <= 16384
             and hashlib.sha256(payload[offset:offset + chunk["bytes"]]).hexdigest() == chunk["sha256"],
             "exact physical chunk " + str(index))
        offset += chunk["bytes"]
    need(offset == obj["bytes"] and tr["chunk_count"] == 45 and tr["chunk_bytes"] == 16384,
         "complete physical chunk coverage")
    PART01_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_H10_PART01_FULL_PASS_COPY_ONLY",
            "qualified_receipt": policy["original_qualified_receipt"], "Root_adoption": policy["Root_adoption"],
            "source": source, "object": obj, "original_run": H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"],
            "original_compile_entries": 1, "imported_full_type_assertions": 63,
            "inline_axiom_audits": 0, "imported_axiom_audits": 0,
            "transport_receipt": policy["pins"]["transport_receipt"],
            "physical_readback": policy["pins"]["physical_readback"],
            "no_compile": True, "no_replay": True}

def validate_h10_current14_original_records():
    """Read the completed original two-result evidence; grants no installed provider."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("H10 current14 original qualification: " + label)
    need(PART01_COPY_VALIDATED is True, "accepted Part01 qualification first")
    p, _ = pinned_json(H10_CURRENT14_COPY_POLICY_PIN, "Exact original Part02/03 qualification")
    need(p == H10_CURRENT14_COPY_POLICY, "literal policy")
    d = {}
    for name, pin in p["pins"].items():
        if name == "original_controller":
            raw = blob(pin["git_blob"])
            checked(raw, pin, "Original current14 controller")
            d[name] = raw.decode("utf-8")
        else:
            d[name], _ = pinned_json(pin, "Original current14 " + name)
    old_m, old_c, old_p = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"]
    a, s, adopted = d["original_actual_authority"], d["terminal_summary"], d["Root_adoption"]
    run, jobs = a["run"], a["jobs"]["jobs"]
    need(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and old_m["repository"] == REPO and old_m["branch"] == BRANCH
         and old_m["controller_identity"] == p["pins"]["original_controller"]
         and old_m["source_catalog"] == p["pins"]["original_source_catalog"]
         and old_m["provider_catalog"] == p["pins"]["original_provider_catalog"]
         and old_m["owner_anchor"] == p["owner_anchor"] and old_m["claim_marker"] == p["claim_marker"]
         and old_m["workflow_path"] == p["workflow_path"] and old_m["workflow_job_name"] == p["job_name"]
         and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
         and old_m["limits"] == PINNED_LIMITS and old_m["allowed_axioms"] == M["allowed_axioms"],
         "original frozen control/runtime")
    need(old_p["count"] == 14 and len(old_p["accepted_pairs"]) == 10
         and len(old_p["compiled_proof_providers"]) == 4
         and old_p["compiled_proof_providers"][-1] == PART01_PROVIDER_SPEC
         and old_p["native_inline_providers"] == [] and old_p["donors"] == []
         and len(old_c["sources"]) == 2 and old_c["audit_vector"] == [0, 0]
         and old_c["imported_full_type_vector"] == [42, 60], "literal original scope and parent")
    need(type(run["id"]) is int and run["id"] == int(p["run_id"])
         and run["run_attempt"] == 1 and run["head_sha"] == p["head"]
         and run["event"] == "push" and run["head_branch"] == BRANCH
         and run["workflow_id"] == p["workflow_id"] and run["path"] == p["workflow_path"]
         and a["jobs"]["total_count"] == 1 and len(jobs) == 1
         and jobs[0]["id"] == p["job_id"] and jobs[0]["run_id"] == run["id"]
         and jobs[0]["head_sha"] == p["head"] and jobs[0]["name"] == p["job_name"],
         "actual original run/job")
    need(a["manifest"] == p["pins"]["original_manifest"]
         and a["controller"] == p["pins"]["original_controller"], "actual authority identities")
    ri = a["render_input"]
    need(ri["manifest"] == old_m and ri["manifest_identity"] == p["pins"]["original_manifest"]
         and ri["catalog"] == old_c and ri["providers"] == old_p, "full original renderer values")
    for key, pin in (("manifest_utf8", p["pins"]["original_manifest"]),
                     ("catalog_utf8", p["pins"]["original_source_catalog"]),
                     ("provider_catalog_utf8", p["pins"]["original_provider_catalog"])):
        checked(ri[key].encode("utf-8"), pin, "Original renderer complete text")
    need(s["run_id"] == p["run_id"] and type(s["run_id"]) is str
         and s["head"] == p["head"] and s["status"] == "PASS" and len(s["targets"]) == 2
         and s["usable_provider_count"] == 16 and s["verified_public_theorem_audits"] == 0
         and s["accepted_provider_compiles"] == 0 and s["accepted_provider_replays"] == 0
         and s["repository_api_mutations"] == 0, "original final summary")
    need(adopted["status"] == "TWO_FULL_NATIVE_PASS_STRUCTURAL_PREFIXES"
         and adopted["repository"] == REPO and adopted["run"] == run["id"]
         and adopted["job"] == p["job_id"] and adopted["head"] == p["head"]
         and adopted["frozen_manifest"] == p["pins"]["original_manifest"]
         and adopted["actual_authority"] == p["pins"]["original_actual_authority"]
         and adopted["original_summary"] == p["pins"]["terminal_summary"]
         and adopted["endpoint_collection_count"] == 1 and len(adopted["targets"]) == 2,
         "complete Root adoption")
    rendered = a["rendered"]
    adm = rendered["admission"]
    need(set(adm) == {"schema", "repository", "run_id", "run_attempt", "head",
                     "manifest", "zero_entry_adoption", "entries"}
         and adm["schema"] == p["original_admission_schema"] and adm["repository"] == REPO
         and adm["run_id"] == p["run_id"] and type(adm["run_id"]) is str
         and adm["run_attempt"] == 1 and type(adm["run_attempt"]) is int
         and adm["head"] == p["head"] and adm["manifest"] == p["pins"]["original_manifest"]
         and adm["zero_entry_adoption"] == H10_ACCEPTED_ORIGINAL_POLICY["pins"]["adoption"]
         and len(adm["entries"]) == 2
         and rendered["repository_mutations_performed"] == 0
         and rendered["native_processes_performed"] == 0,
         "complete original eight-field admission")
    raw_adm = rendered["raw_admission"]
    need(raw_adm.count(p["original_admission_begin"]) == 1
         and raw_adm.count(p["original_admission_end"]) == 1
         and json.loads(raw_adm.split(p["original_admission_begin"])[1].split(
             p["original_admission_end"])[0]) == adm, "literal admission delimiters and values")
    need(len(rendered["files"]) == len(a["original_successes"]) == 2
         and [f["target_index"] for f in rendered["files"]] == [1, 2],
         "two original supported creates")
    historical = validate_h10_original_evidence()
    contract = H10_ACCEPTED_ORIGINAL_POLICY["source_contracts"][0]
    for index, spec in enumerate(p["providers"]):
        label = "Part" + str(index + 2).zfill(2)
        row, f = old_c["sources"][index], rendered["files"][index]
        b, identity = f["binding"], f["content_identity"]
        success, entry = a["original_successes"][index], adm["entries"][index]
        r = d["part0" + str(index + 2) + "_receipt"]
        source, obj = spec["source"], spec["object"]
        need(row["source_identity"] == source and row["module"] == spec["module"]
             and r["source"] == source and r["source_after"] == source
             and r["exact_source_utf8"] == row["full_source_utf8"]
             and r["module"] == spec["module"] and r["object"] == obj
             and r["imports"] == row["imports"] == spec["imports"]
             and re.findall(r"^import\s+(\S+)\s*$", r["exact_source_utf8"], re.M) == spec["imports"],
             label + " complete source/module/imports")
        checked(r["exact_source_utf8"].encode("utf-8"), source, label + " full source")
        need(r["status"] == PASS and r["verification_status"] == PASS
             and r["invocations"] == 1 and type(r["invocations"]) is int
             and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
             and r["source_catalog"] == p["pins"]["original_source_catalog"]
             and r["source_catalog_index"] == index and r["input_manifest"] == p["pins"]["original_manifest"]
             and r["source_commit"] == p["head"] and r["entry_kind"] == p["original_entry_kinds"][index]
             and r["provider_source_objects_unchanged"] is True
             and r["compile_preserved_before_checker"] is True
             and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
             label + " actual three-gate original PASS")
        need(r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 0
             and r["inline_axiom_audit"] == {"passed": True, "reports": [], "expected": []}
             and r["imported_axiom_audit"] == {"passed": True, "reports": [], "expected": []}
             and r["expected_existing_api_type_checks"] == row["imported_type_check_names"]
             and len(row["imported_type_check_names"]) == p["imported_full_type_vector"][index]
             and r["imported_api_type_checks"] == {
                 "names": spec["imported_full_type_names"],
                 "command_template": "LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_ZERO_AXIOM_REPORTS",
                 "passed": True, "source": spec["imported_full_type_driver"]}
             and spec["imported_full_type_names"] == row["imported_type_check_names"]
             and spec["imported_full_type_driver"] == row["imported_audit_source_identity"]
             and r["imported_audit_source_utf8"] == row["imported_audit_source_utf8"],
             label + " complete full-type driver and zero axiom reports")
        checked(r["imported_audit_source_utf8"].encode("utf-8"),
                spec["imported_full_type_driver"], label + " complete imported driver")
        need([x["qualified_name"] for x in row["imported_type_bindings"]] == spec["imported_full_type_names"]
             and all(x["command"] in r["imported_audit_source_utf8"] for x in row["imported_type_bindings"]),
             label + " exact named full type assertions")
        need(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
             label + " three stages")
        for stage_name, stage in r["stages"].items():
            need(stage["process_created"] is True and stage["status"] == "COLLECTED"
                 and type(stage["pid"]) is int and stage["pid"] > 0
                 and stage["exit_code"] == 0 and stage["wall_timeout"] is False
                 and 0 < stage["elapsed_seconds"] <= PINNED_LIMITS["per_process_seconds"]
                 and not re.search(r"(^|\n).*error:|sorryAx|INTERNAL PANIC", stage["stdout"] + stage["stderr"]),
                 label + " successful bounded " + stage_name)
            checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], label + " stdout " + stage_name)
            checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], label + " stderr " + stage_name)
        native_root = "/home/runner/work/_temp/" + old_m["prefix"].split("/")[-1] + "-" + p["run_id"]
        module_path_text = spec["module"].replace(".", "/")
        need(r["stages"]["compile"]["argv"] == [
                 native_root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                 native_root + "/context/" + module_path_text + ".olean", module_path_text + ".lean"]
             and r["stages"]["official_checker"]["argv"] == [
                 native_root + "/lean4checker/.lake/build/bin/lean4checker", "-v", spec["module"]]
             and r["stages"]["official_checker"]["stdout"].strip() == "replaying " + spec["module"]
             and r["stages"]["imported_axiom_audit"]["argv"] == [
                 native_root + "/lean-4.19.0-linux/bin/lean", "-j1",
                 native_root + "/Audit" + str(index + 1) + ".lean"]
             and all(x["cwd"] == native_root + "/context" for x in r["stages"].values()),
             label + " original process arguments")
        need(r["runtime_integrity_before"] == r["runtime_integrity_after"] == p["native_runtime"]
             and p["native_runtime"]["status"] == "EXACT"
             and p["native_runtime"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
             and p["native_runtime"]["standard_object_count"] == 1471
             and p["native_runtime"]["standard_catalog"] == M["standard_object_catalog"]
             and len(r["object_versions"]) == 1 and r["object_versions"][0]["stage"] == "compile"
             and r["object_versions"][0]["identity"] == obj, label + " same object and runtime")
        plan = ([{"kind": "COPIED_EXACT_PROVIDER", "module": PART01_PROVIDER_SPEC["module"],
                  "source": PART01_PROVIDER_SPEC["source"], "object": PART01_PROVIDER_SPEC["object"]}]
                if index == 0 else [{
                    "kind": "PLANNED_EARLIER_FRESH_TARGET", "module": p["providers"][0]["module"],
                    "source": p["providers"][0]["source"], "target_index": 1, "ordered_audits": [],
                    "verification_scope": old_c["sources"][0]["verification_scope"],
                    "required_status": "REQUIRE_FULL_PASS",
                    "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}])
        path = old_m["global_source_entry_prefix"] + "/" + source["git_blob"] + ".json"
        expected = {
            "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
            "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": BRANCH, "run_id": p["run_id"], "run_attempt": 1,
            "head": p["head"], "workflow_id": p["workflow_id"], "workflow_path": p["workflow_path"],
            "job_id": p["job_id"], "job_name": p["job_name"], "owner_anchor": old_m["owner_anchor"],
            "claim_marker": old_m["claim_marker"], "manifest": p["pins"]["original_manifest"],
            "controller": p["pins"]["original_controller"], "source_catalog": p["pins"]["original_source_catalog"],
            "provider_catalog": p["pins"]["original_provider_catalog"], "module": spec["module"],
            "source": source, "ordered_audits": [], "verification_scope": row["verification_scope"],
            "proof_claim": row["proof_claim"], "max_original_compiler_entries": 1,
            "probe_artifact": ri["probe"]["id"], "initial_context_artifact": ri["context"]["id"],
            "direct_project_dependency_plan": plan,
            "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path}
        if index == 1:
            path = old_m["global_continuation_entry_prefix"] + "/" + source["git_blob"] + ".json"
            expected.update({
                "schema": H10_ACCEPTED_ORIGINAL_POLICY["current_binding_schema"],
                "status": "ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
                "global_entry_path": path, "maximum_total_selected_source_native_entries": 1,
                "original_run_authority": {
                    "run_id": H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"], "run_attempt": 1,
                    "head": H10_ACCEPTED_ORIGINAL_POLICY["original_head"], "job_id": H10_ACCEPTED_ORIGINAL_POLICY["original_job_id"],
                    "binding_path": contract["original_global_path"],
                    "binding_identity": contract["original_binding_identity"],
                    "binding_commit": contract["original_binding_commit"],
                    "binding_schema": H10_ACCEPTED_ORIGINAL_POLICY["original_binding_schema"],
                    "summary_record": contract["original_summary_record"], "evidence": H10_ACCEPTED_ORIGINAL_POLICY["pins"],
                    "original_native_entries": 0, "status": contract["original_status"]},
                "recursive_continuation": False, "original_global_entry_path": contract["original_global_path"],
                "continuation_entry_path": path})
        need(b == expected and len(b) == p["original_binding_field_counts"][index]
             and type(b["run_id"]) is str and type(b["run_attempt"]) is int
             and f["path"] == path and json.loads(f["content_utf8"]) == b
             and identity == spec["original_binding"], label + " complete historical binding")
        checked(f["content_utf8"].encode("utf-8"), identity, label + " original binding bytes")
        args, response, commit = success["arguments"], success["original_response"], success["full_creation_commit"]
        need(success["tool"] == "mcp__codex_apps__github_create_file"
             and success["source_git_blob"] == source["git_blob"]
             and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
             and args["repository_full_name"] == REPO and args["branch"] == BRANCH
             and args["path"] == path and args["content"] == f["content_utf8"]
             and response["isError"] is False
             and response["structuredContent"] == {"commit_sha": spec["original_binding_commit"]}
             and commit["sha"] == spec["original_binding_commit"] and len(commit["parents"]) == 1
             and len(commit["files"]) == 1 and commit["files"][0]["filename"] == path
             and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == identity["git_blob"]
             and commit["files"][0]["deletions"] == 0, label + " supported original create and sole added commit")
        need(entry == {"source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
                       "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                                   "content_identity": identity, "sha_argument_supplied": False},
                       "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED",
                       "response": {"commit_sha": spec["original_binding_commit"]}},
             label + " exact admission entry")
        e = r["original_entry"]
        need(e["binding"] == b and e["binding_identity"] == identity and e["binding_path"] == path
             and e["commit"] == spec["original_binding_commit"] and e["created_by_this_controller"] is False
             and e["readback_complete"] is True and e["source_invocations"] == 0
             and e["repository_write_by_runner"] is False
             and e["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
             and e["once_only_claim_remains_held_on_any_failure"] is True
             and r["source_entry_claim_created"] is True and r["root_original_binding_exists"] is True
             and r["source_entry_claim_created_by_runner"] is False
             and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True,
             label + " actual entry custody")
        need(e["creation_authority"] == {
                 "original_connector_record": entry, "commit": spec["original_binding_commit"],
                 "single_added_file_commit_verified": True,
                 "creation_method_authority": "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
                 "HTTP_status_not_exposed_by_connector": True}, label + " complete creation authority")
        if index == 0:
            need(e["resolved_project_providers_before_entry"] == [
                 dict(plan[0], resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED")]
                 and r["source_entry_claim_creation_authority"] ==
                     "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT",
                 "Part02 copied Part01 dependency")
        else:
            parent = d["part02_receipt"]
            resolved = e["resolved_project_providers_before_entry"]
            need(len(resolved) == 1 and resolved[0] == dict(plan[0], object=parent["object"],
                 resolution="SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED",
                 original_binding_commit=parent["original_entry"]["commit"],
                 final_local_receipt=p["pins"]["part02_receipt"],
                 compile_carrier=parent["compile_carrier"], final_carrier=parent["final_carrier"]),
                 "Part03 original same-run accepted parent")
        target_summary, adopted_target = s["targets"][index], adopted["targets"][index]
        need(target_summary["module"] == spec["module"] and target_summary["source"] == source
             and target_summary["status"] == target_summary["verification_status"] == PASS
             and target_summary["invocations"] == 1 and target_summary["original_entry"] == e
             and target_summary["expected_public_theorem_audits"] == 0
             and target_summary["expected_imported_axiom_reports"] == 0
             and target_summary["expected_existing_api_type_checks"] == spec["imported_full_type_names"]
             and s["root_bindings"][source["git_blob"]] == spec["original_binding_commit"]
             and adopted_target["source"] == source and adopted_target["object"] == obj
             and adopted_target["module"] == spec["module"] and adopted_target["receipt"] == spec["qualified_receipt"],
             label + " independent complete receipt/summary/adoption joins")
        for key, suffix in (("compile_carrier", "compile"), ("final_carrier", "result")):
            carrier = r[key]
            name = old_m["prefix"].split("/")[-1] + "-" + p["run_id"] + "-target" + str(index + 1).zfill(3) + "-" + suffix
            need(carrier == adopted_target[key] and carrier["artifact_name"] == name
                 and carrier["run"] == p["run_id"] and carrier["head"] == p["head"]
                 and carrier["immutable_overwrite"] is False
                 and carrier["transport"]["artifact_name"] == name
                 and carrier["transport"]["package"] == carrier["package"]
                 and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False,
                 label + " original immutable " + suffix + " carrier")
    old_custody = historical["original_creation_custody_3"]
    old_commit = old_custody["full_creation_commit"]
    old_binding = historical["original_binding_3"]
    old_summary = historical["terminal_summary"]
    preserved = {
        "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
        "source": contract["source"], "module": contract["module"], "ordered_audits": [],
        "original_run_id": H10_ACCEPTED_ORIGINAL_POLICY["original_run_id"],
        "original_job_id": H10_ACCEPTED_ORIGINAL_POLICY["original_job_id"], "original_head": H10_ACCEPTED_ORIGINAL_POLICY["original_head"],
        "original_binding_path": contract["original_global_path"],
        "original_binding_identity": contract["original_binding_identity"],
        "original_binding_commit": contract["original_binding_commit"], "original_binding": old_binding,
        "original_create_file_arguments": old_custody["arguments"],
        "original_create_file_response": old_custody["original_response"],
        "original_single_added_file_commit": {
            "sha": old_commit["sha"], "parents": [x["sha"] for x in old_commit["parents"]],
            "file": {k: old_commit["files"][0][k] for k in ("filename", "status", "sha")}},
        "original_commit_verification_provenance": {
            "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE",
            "container": H10_ACCEPTED_ORIGINAL_POLICY["pins"]["original_creation_custody_3"],
            "original_create_file_success_container": H10_ACCEPTED_ORIGINAL_POLICY["pins"]["original_creation_custody_3"]},
        "original_owner_admission": {
            "status": "ACCEPTED_BY_ORIGINAL_RUN",
            "complete_original_admission": historical["original_admission_parsed"],
            "original_authority_container": H10_ACCEPTED_ORIGINAL_POLICY["pins"]["original_actual_authority"],
            "original_raw_admission": H10_ACCEPTED_ORIGINAL_POLICY["pins"]["original_raw_admission"],
            "original_owner_anchor": H10_ACCEPTED_ORIGINAL_POLICY["original_owner_anchor"],
            "accepted_root_bindings": old_summary["root_bindings"]},
        "original_summary_record": contract["original_summary_record"],
        "original_summary_row": old_summary["targets"][2], "original_native_entries": 0,
        "zero_entry_evidence": H10_ACCEPTED_ORIGINAL_POLICY["pins"],
        "zero_entry_control_flow": "EXACT_ORIGINAL_SEQUENTIAL_RUN_COHORT_BLOCKED_TARGET3_AFTER_TARGET2_REJECTION",
        "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
        "current_dependency_plan": contract["current_dependency_plan"], "recursive_continuation": False}
    child = d["part03_receipt"]
    need(len(preserved) == 25 and child["original_entry"]["original_run_authority"] == preserved
         and preserved["original_summary_row"]["status"] == "UNENTERED_BLOCKED"
         and preserved["original_summary_row"]["invocations"] == 0
         and preserved["original_summary_row"]["original_entry"] is None
         and child["original_run_source_native_entries"] == 0
         and child["maximum_total_selected_source_native_entries"] == 1
         and child["recursive_continuation"] is False
         and child["original_zero_entry_adoption"] == H10_ACCEPTED_ORIGINAL_POLICY["pins"]["adoption"]
         and child["source_entry_claim_creation_authority"] ==
             "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY",
         "complete original twenty-five-field zero-to-one authority")
    guards = child["continuation_authority_revalidations"]
    need(set(guards) == {"compile", "official_checker", "imported_audit"}, "all three continuation process guards")
    for stage, suffix in (("compile", "compile"), ("official_checker", "official-checker"),
                          ("imported_audit", "imported-audit")):
        need(guards[stage] == {
            "source": contract["source"], "original_binding": contract["original_binding_identity"],
            "original_binding_commit": contract["original_binding_commit"],
            "zero_entry_adoption": H10_ACCEPTED_ORIGINAL_POLICY["pins"]["adoption"],
            "continuation_binding": p["providers"][1]["original_binding"],
            "continuation_commit": p["providers"][1]["original_binding_commit"],
            "runtime": p["native_runtime"], "providers_unchanged": True,
            "local_exclusive_intent_unchanged": True, "current_run_id": p["run_id"], "current_head": p["head"],
            "native_stage_label": "target002-" + suffix, "process_not_created_before_this_guard": True},
            "complete original continuation guard " + stage)
    need(adopted["continued_source"] == {
        "source": contract["source"], "original_run_entries": 0, "current_entries": 1,
        "preserved_original_binding": contract["original_binding_identity"]["git_blob"],
        "original_commit": contract["original_binding_commit"],
        "current_continuation_binding": p["providers"][1]["original_binding"]["git_blob"],
        "current_commit": p["providers"][1]["original_binding_commit"],
        "per_native_revalidations": 3, "recursive_continuation": False}, "Root original continuation adoption")
    need(adopted["verification_counts"] == {
        "target_count": 2, "source_compiler_entries": 2, "official_checker_entries": 2,
        "imported_drivers": 2, "full_type_assertions": 102, "selected_public_axiom_reports": 0,
        "whole_source_kernel_replays": 2, "accepted_provider_compiles": 0, "accepted_provider_replays": 0},
        "original exact qualification totals")
    return d

def validate_h10_current14_physical_copy(index, records):
    """Qualify one exact RAW copy; the other recovered object is not required or installed."""
    def need(ok, label):
        if not ok:
            raise RuntimeError("H10 recovered copy: " + label)
    need(index in (0, 1), "one of the two fixed original objects")
    p = H10_CURRENT14_COPY_POLICY
    spec, actual = p["providers"][index], p["transport_runs"][index]
    need(spec in HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"]
         and spec["transport"] == {"kind": "RAW_GIT", "payload": spec["object"]}
         and spec["status"] == "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY"
         and spec["physical_copy_available"] is True
         and spec["compiler_invocations_in_current_context"] == 0
         and spec["checker_replays_in_current_context"] == 0, "selected literal copied row")
    physical_inputs = {}
    for role, key in (("transport", "transport_receipt"), ("reconstruction", "materialization"),
                      ("physical", "physical_readback"), ("manifest", "original_transport_manifest")):
        physical_inputs[role], _ = pinned_json(spec[key], "H10 exact " + role)
    tr, rc, ph, tm = (physical_inputs[k] for k in ("transport", "reconstruction", "physical", "manifest"))
    source, obj = spec["source"], spec["object"]
    receipt = records["part0" + str(index + 2) + "_receipt"]
    carrier = receipt["compile_carrier"]
    member = "object/" + spec["module"].replace(".", "/") + ".olean"
    need(tr["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
         and tr["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and tr["repository"] == REPO and tr["source"] == source and tr["object"] == obj
         and type(tr["current_run"]) is str and tr["current_run"] == actual["run"]
         and tr["current_head"] == actual["head"] and tr["current_attempt"] == 1
         and type(tr["original_run"]) is int and tr["original_run"] == int(p["run_id"])
         and tr["original_head"] == p["head"]
         and tr["original_full_PASS_receipt"] == spec["qualified_receipt"]
         and tr["Root_adoption"] == spec["root_adoption"]
         and tr["manifest"] == spec["original_transport_manifest"]
         and tr["artifact_id"] == carrier["artifact_id"] and tr["artifact_name"] == carrier["artifact_name"]
         and tr["outer_archive"] == carrier["outer_archive"] and tr["package"] == carrier["package"]
         and tr["package_member"] == carrier["package_member"] and tr["extracted_member"] == member,
         "actual transport original source/object/carrier joins")
    need(all(tr[k] == 0 for k in ("archive_extractions_to_filesystem", "checker_invocations",
         "compiler_invocations", "non_object_tar_file_contents_read", "original_job_log_endpoint_reads",
         "provider_rebuilds", "repository_mutations", "request_retries", "source_entries"))
         and tr["signed_redirect_authorization_forwarded"] is False
         and len(tr["requests"]) == 4 and all(q["method"] == "GET" for q in tr["requests"])
         and [q["status"] for q in tr["requests"]] == [200, 200, 302, 200]
         and [q["authorization_attached"] for q in tr["requests"]] == [True, True, True, False]
         and tr["limits"] == tm["limits"] and tr["elapsed_seconds"] <= tr["limits"]["wall_seconds"],
         "bounded four-GET transport and zero proof activity")
    metadata = tr["artifact_metadata"]
    need(metadata["id"] == carrier["artifact_id"] and metadata["name"] == carrier["artifact_name"]
         and metadata["expired"] is False and metadata["size_in_bytes"] == carrier["outer_archive"]["bytes"]
         and metadata["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
         and metadata["workflow_run"]["id"] == int(p["run_id"])
         and metadata["workflow_run"]["head_sha"] == p["head"], "original artifact metadata")
    need(rc["mode"] == "RAW_GIT" and rc["run"] == int(actual["run"]) and rc["job"] == actual["job"]
         and rc["head"] == actual["head"] and rc["object"] == obj
         and rc["receipt"] == spec["transport_receipt"] and rc["manifest"] == spec["original_transport_manifest"]
         and rc["original_receipt"] == spec["qualified_receipt"] and rc["root_adoption"] == spec["root_adoption"]
         and rc["frames"] == actual["frame_count"] and len(rc["chunks"]) == actual["chunk_count"]
         and rc["all_byte_hashes_exact"] is True and rc["physical_readback_pending"] is True
         and rc["no_new_mathematical_credit"] is True, "exact reconstruction and historical pending readback")
    need(ph["schema"] == "P196_EXACT_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1"
         and ph["repository"] == REPO and ph["mode"] == "RAW_GIT"
         and ph["commit"] == actual["physical_commit"] == spec["physical_commit"]
         and ph["path"] == actual["physical_path"] == spec["physical_path"]
         and ph["object"] == obj and ph["physical_payload"] == obj and ph["descriptor"] is None
         and ph["transport_receipt"] == spec["transport_receipt"] and ph["root_reconstruction"] == spec["materialization"]
         and ph["original_PASS_receipt"] == spec["qualified_receipt"] and ph["Root_adoption"] == spec["root_adoption"]
         and ph["all_decoded_bytes_equal"] is True and ph["raw_git_availability_asserted"] is True
         and ph["proof_credit_added"] is False, "later complete physical custody")
    wrapper = ph["supported_full_base64_response"]
    need(wrapper.get("isError") is False, "supported physical readback success")
    file_record = wrapper["structuredContent"]
    need(file_record["encoding"] == "base64" and file_record["sha"] == obj["git_blob"]
         and file_record["display_url"] == "https://github.com/" + REPO + "/blob/" + ph["commit"] + "/" + ph["path"]
         and len(file_record["content"]) <= 4 * ((obj["bytes"] + 2) // 3) + obj["bytes"] // 16 + 1024,
         "bounded full physical response")
    payload = base64.b64decode("".join(file_record["content"].split()), validate=True)
    checked(payload, obj, "All actual recovered object bytes")
    offset = 0
    for n, chunk in enumerate(rc["chunks"], 1):
        need(chunk["index"] == n and chunk["offset"] == offset
             and chunk["bytes"] == min(actual["chunk_bytes"], obj["bytes"] - offset)
             and hashlib.sha256(payload[offset:offset + chunk["bytes"]]).hexdigest() == chunk["sha256"],
             "complete physical chunk " + str(n))
        offset += chunk["bytes"]
    need(offset == obj["bytes"] and tr["chunk_count"] == actual["chunk_count"]
         and tr["chunk_bytes"] == actual["chunk_bytes"], "exact complete chunk coverage")
    return {"kind": "EXACT_ORIGINAL_H10_CURRENT14_FULL_PASS_COPY_ONLY",
            "qualified_receipt": spec["qualified_receipt"], "Root_adoption": spec["root_adoption"],
            "source": source, "object": obj, "original_run": p["run_id"], "original_compile_entries": 1,
            "imported_full_type_assertions": p["imported_full_type_vector"][index],
            "inline_axiom_audits": 0, "imported_axiom_audits": 0,
            "transport_receipt": spec["transport_receipt"], "physical_readback": spec["physical_readback"],
            "no_compile": True, "no_replay": True}

def validate_part02_original_pass():
    """Independent Part02 qualification; never requires or installs the Part03 copy."""
    global PART02_COPY_VALIDATED
    PART02_COPY_VALIDATED = False
    records = validate_h10_current14_original_records()
    origin = validate_h10_current14_physical_copy(0, records)
    PART02_COPY_VALIDATED = True
    return origin

def validate_safe_ancestry_original_pass():
    """Original selected target3 is now one exact copied provider; no proof replay."""
    global SAFE_COPY_VALIDATED
    SAFE_COPY_VALIDATED = False
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted SafeAncestry original copy: " + label)
    need(PART02_COPY_VALIDATED is True, "accepted Part02 qualification precedes Safe")
    p, pins = SAFE_PROVIDER_SPEC, SAFE_EVIDENCE_PINS
    d = {}
    for name, pin in pins.items():
        d[name], _ = pinned_json(pin, "SafeAncestry complete " + name)
    r, a = d["original_receipt"], d["adoption"]
    om, oc, op = d["original_manifest"], d["original_source_catalog"], d["original_provider_catalog"]
    auth, summary, terminal = d["original_actual_authority"], d["terminal_summary"], d["terminal_metadata"]
    t, tm, reconstruction, physical = d["transport"], d["transport_manifest"], d["reconstruction"], d["physical"]
    need(all(terminal[name]["isError"] is False and isinstance(terminal[name]["structuredContent"]["content"], str)
             for name in ("run", "jobs", "artifacts")), "supported terminal metadata wrappers")
    terminal = {name: json.loads(terminal[name]["structuredContent"]["content"]) for name in ("run", "jobs", "artifacts")}
    need(HISTORY24_AUTHORITY_CATALOG["count"] == 24 and HISTORY24_AUTHORITY_CATALOG["required_union"] == 24 and HISTORY24_AUTHORITY_CATALOG["unused_providers"] == 0
         and HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"] == HISTORY24_COMPILED_PROVIDER_SPECS
         and HISTORY24_COMPILED_PROVIDER_SPECS[-1] == p
         and HISTORY24_AUTHORITY_CATALOG["accepted_pairs"] == op["accepted_pairs"]
         and HISTORY24_COMPILED_PROVIDER_SPECS[:-1] == op["compiled_proof_providers"]
         and op["count"] == op["required_union"] == 23 and op["unused_providers"] == 0,
         "literal original23 plus sole appended Safe row")
    need(p["status"] == "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY"
         and p["transport"] == {"kind": "RAW_GIT", "payload": p["object"]}
         and p["imports"] == [PART02_PROVIDER_SPEC["module"]]
         and p["qualified_receipt"] == pins["original_receipt"]
         and p["root_adoption"] == pins["adoption"]
         and p["compiler_invocations_in_current_context"] == p["checker_replays_in_current_context"] == 0,
         "exact copied source/object/import/receipt")
    original = oc["sources"][2]
    need(len(oc["sources"]) == 4 and original["module"] == p["module"] and original["source_identity"] == p["source"]
         and original["imports"] == p["imports"] and original["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
         and original["exact_ordered_audit_names"] == p["ordered_audits"]
         and len(p["ordered_audits"]) == 7 and len(original["full_imported_type_assertions"]) == 7
         and original["imported_audit_source_identity"] == p["imported_full_type_driver"],
         "exact original selected source and seven complete public drivers")
    checked(original["full_source_utf8"].encode("utf-8"), p["source"], "Safe original source bytes")
    checked(original["imported_audit_source_utf8"].encode("utf-8"), p["imported_full_type_driver"], "Safe original full type driver")
    need(r["status"] == r["verification_status"] == PASS and r["invocations"] == 1
         and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"]
         and r["object"] == p["object"] and r["imports"] == p["imports"]
         and r["exact_source_utf8"] == original["full_source_utf8"]
         and r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 7
         and r["expected_existing_api_type_checks"] == [] and r["canonical_new_mathematics_credit"] == 0
         and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
         and r["input_manifest"] == pins["original_manifest"] and r["source_catalog"] == pins["original_source_catalog"]
         and r["source_commit"] == p["original_head"] and r["source_catalog_index"] == 2,
         "one original compiler entry with exact three-gate PASS")
    need(om["runtime"] == PINNED_RUNTIME and om["checker"] == PINNED_CHECKER
         and om["source_catalog"] == pins["original_source_catalog"]
         and om["provider_catalog"] == pins["original_provider_catalog"]
         and om["owner_anchor"] == 8297535583
         and r["runtime_integrity_before"] == r["runtime_integrity_after"],
         "historical owner and exact runtime remain literal")
    root = r["stages"]["compile"]["argv"][0].rsplit("/lean-4.19.0-linux/bin/lean", 1)[0]
    expected_argv = {
        "compile": [root + "/lean-4.19.0-linux/bin/lean", "-j1", "-o",
                    root + "/context/" + p["module"].replace(".", "/") + ".olean",
                    p["module"].replace(".", "/") + ".lean"],
        "official_checker": [root + "/lean4checker/.lake/build/bin/lean4checker", "-v", p["module"]],
        "imported_axiom_audit": [root + "/lean-4.19.0-linux/bin/lean", "-j1", root + "/Audit3.lean"]}
    need(root.endswith("/original196-history-obstructions-four-source-current23-artifact-only-" + p["original_run"])
         and set(r["stages"]) == set(expected_argv), "original three-stage invocation set")
    for name, expected in expected_argv.items():
        stage = r["stages"][name]
        need(stage["argv"] == expected and stage["exit_code"] == 0 and stage["wall_timeout"] is False,
             "original successful process " + name)
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "Safe original stdout " + name)
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "Safe original stderr " + name)
    need(r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n"
         and r["compile_preserved_before_checker"] is True
         and r["provider_source_objects_unchanged"] is True
         and r["object_versions"] and all(v["identity"] == p["object"] for v in r["object_versions"]),
         "same original object through all gates")
    for label, names in (("inline_axiom_audit", original["exact_ordered_audit_names"]),
                         ("imported_axiom_audit", original["exact_ordered_imported_audit_names"])):
        audit = r[label]
        need(audit["passed"] is True and audit["expected"] == names
             and [x["name"] for x in audit["reports"]] == names
             and all(set(x["axioms"]) <= set(M["allowed_axioms"]) for x in audit["reports"]),
             "complete ordered allowed axioms " + label)
    need(r["imported_audit_source_utf8"] == original["imported_audit_source_utf8"]
         and r["imported_api_type_checks"]["passed"] is True
         and r["imported_api_type_checks"]["names"] == []
         and r["imported_api_type_checks"]["source"] == p["imported_full_type_driver"],
         "same literal seven-type imported driver")
    entry, binding = r["original_entry"], r["original_entry"]["binding"]
    files = auth["rendered"]["files"]
    need(len(files) == 4 and files[2]["binding"] == binding and len(binding) == 31
         and files[2]["content_identity"] == entry["binding_identity"] == p["original_binding"]
         and files[2]["path"] == entry["binding_path"] == binding["global_entry_path"],
         "complete original31-field binding and full emitted bytes")
    checked(files[2]["content_utf8"].encode("utf-8"), entry["binding_identity"], "Safe original binding UTF8")
    need(json.loads(files[2]["content_utf8"]) == binding and entry["readback_complete"] is True
         and entry["created_by_this_controller"] is False and entry["source_invocations"] == 0
         and entry["repository_write_by_runner"] is False and entry["commit"] == p["original_binding_commit"],
         "original first-entry creation/readback with no runner write")
    initial = {q["module"]: q for q in op["accepted_pairs"] + op["compiled_proof_providers"]}
    dependency = [{"kind": "COPIED_EXACT_PROVIDER", "module": name,
                   "source": initial[name]["source"], "object": initial[name]["object"]} for name in p["imports"]]
    need(binding["schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
         and binding["status"] == "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
         and binding["repository"] == REPO and binding["branch"] == "main"
         and binding["run_id"] == p["original_run"] and binding["run_attempt"] == 1
         and binding["head"] == p["original_head"] and binding["job_id"] == p["original_job"]
         and binding["owner_anchor"] == om["owner_anchor"] and binding["claim_marker"] == om["claim_marker"]
         and binding["manifest"] == pins["original_manifest"] and binding["controller"] == om["controller_identity"]
         and binding["source_catalog"] == pins["original_source_catalog"]
         and binding["provider_catalog"] == pins["original_provider_catalog"]
         and binding["source"] == p["source"] and binding["module"] == p["module"]
         and binding["ordered_audits"] == p["ordered_audits"]
         and binding["direct_project_dependency_plan"] == dependency
         and binding["max_original_compiler_entries"] == 1
         and binding["global_entry_path"] == GLOBAL_ENTRY_PREFIX + "/" + p["source"]["git_blob"] + ".json",
         "historical authority fields and exact copied parent")
    created = auth["original_successes"][2]
    need(created["tool"] == "mcp__codex_apps__github_create_file"
         and created["source_git_blob"] == p["source"]["git_blob"]
         and created["arguments"]["repository_full_name"] == REPO and created["arguments"]["branch"] == "main"
         and created["arguments"]["path"] == binding["global_entry_path"]
         and created["arguments"]["content"] == files[2]["content_utf8"]
         and "sha" not in created["arguments"]
         and created["original_response"]["structuredContent"] == {"commit_sha": entry["commit"]},
         "original supported create-only response")
    commit = created["full_creation_commit"]
    need(commit["sha"] == entry["commit"] and len(commit["parents"]) == len(commit["files"]) == 1
         and commit["files"][0]["filename"] == binding["global_entry_path"]
         and commit["files"][0]["status"] == "added"
         and commit["files"][0]["sha"] == entry["binding_identity"]["git_blob"],
         "sole-added original creation commit")
    admitted = auth["rendered"]["admission"]
    need(auth["manifest"] == pins["original_manifest"] and auth["controller"] == om["controller_identity"]
         and auth["run"]["id"] == int(p["original_run"]) and auth["run"]["head_sha"] == p["original_head"]
         and len(admitted) == 7 and admitted["schema"] == "FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1"
         and admitted["run_id"] == p["original_run"] and admitted["head"] == p["original_head"]
         and admitted["manifest"] == pins["original_manifest"] and len(admitted["entries"]) == 4
         and admitted["entries"][2] == entry["creation_authority"]["original_connector_record"],
         "complete original four-success admission")
    row = summary["targets"][2]
    need(str(summary["run_id"]) == p["original_run"] and summary["head"] == p["original_head"]
         and len(summary["targets"]) == 4 and row["module"] == p["module"] and row["source"] == p["source"]
         and row["status"] == row["verification_status"] == PASS and row["invocations"] == 1
         and row["original_entry"] == entry and summary["root_bindings"][p["source"]["git_blob"]] == entry["commit"],
         "independent original terminal target and root binding")
    accepted = a["accepted_targets"]
    need(a["schema"] == "P196_HISTORY_FOUR_NATIVE_OUTCOME_ROOT_ADOPTION_V1"
         and a["status"] == "ONE_FULL_NATIVE_PASS_TWO_REJECTIONS_ONE_UNENTERED"
         and str(a["run"]) == p["original_run"] and a["job"] == p["original_job"] and a["head"] == p["original_head"]
         and a["frozen_manifest"] == pins["original_manifest"] and a["original_summary"] == pins["terminal_summary"]
         and len(accepted) == 1 and accepted[0]["index"] == 3 and accepted[0]["module"] == p["module"]
         and accepted[0]["source"] == p["source"] and accepted[0]["object"] == p["object"]
         and accepted[0]["receipt"] == pins["original_receipt"]
         and accepted[0]["compiler_entries"] == accepted[0]["official_checker_entries"] == accepted[0]["imported_driver_entries"] == 1,
         "Root original partial adoption credits only this accepted target")
    need(terminal["run"]["id"] == int(p["original_run"]) and terminal["run"]["head_sha"] == p["original_head"]
         and terminal["run"]["status"] == "completed"
         and any(j["id"] == p["original_job"] and j["status"] == "completed" for j in terminal["jobs"]["jobs"]),
         "saved original terminal run and job")
    artifacts = terminal["artifacts"]["artifacts"]
    for key in ("compile_carrier", "final_carrier"):
        carrier = r[key]
        found = [x for x in artifacts if x["id"] == carrier["artifact_id"]]
        need(len(found) == 1 and found[0]["name"] == carrier["artifact_name"]
             and found[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and found[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and found[0]["workflow_run"]["id"] == int(p["original_run"])
             and found[0]["workflow_run"]["head_sha"] == p["original_head"]
             and carrier["immutable_overwrite"] is False,
             "original complete carrier " + key)
    need(tm["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT" and tm["repository"] == REPO
         and tm["original_run"] == int(p["original_run"]) and tm["original_head"] == p["original_head"]
         and tm["source"] == p["source"] and tm["object"] == p["object"]
         and tm["original_receipt"] == pins["original_receipt"] and tm["root_adoption"] == pins["adoption"]
         and tm["artifact_id"] == r["compile_carrier"]["artifact_id"]
         and tm["outer_archive"] == r["compile_carrier"]["outer_archive"]
         and tm["package"] == r["compile_carrier"]["package"]
         and tm["package_member"] == "target003-compile.tar.gz"
         and tm["object_member"] == "object/" + p["module"].replace(".", "/") + ".olean"
         and tm["no_proof_execution"] is True and tm["distinct_root_review"] is not None,
         "exact reviewed original-object transport manifest")
    need(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
         and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and t["source"] == p["source"] and t["object"] == p["object"]
         and t["original_run"] == int(p["original_run"]) and t["original_head"] == p["original_head"]
         and t["original_full_PASS_receipt"] == pins["original_receipt"] and t["Root_adoption"] == pins["adoption"]
         and t["manifest"] == pins["transport_manifest"] and t["controller"] == tm["controller"]
         and t["artifact_id"] == tm["artifact_id"] and t["outer_archive"] == tm["outer_archive"]
         and t["package"] == tm["package"] and t["package_member"] == tm["package_member"]
         and t["extracted_member"] == tm["object_member"] and t["limits"] == tm["limits"]
         and t["chunk_bytes"] == 16384 and t["chunk_count"] == 49,
         "actual exact single-object transport result")
    need(all(t[k] == 0 for k in ("compiler_invocations", "checker_invocations", "source_entries",
               "original_job_log_endpoint_reads", "repository_mutations", "provider_rebuilds",
               "archive_extractions_to_filesystem", "request_retries"))
         and t["signed_redirect_authorization_forwarded"] is False and len(t["requests"]) == 4
         and all(x["method"] == "GET" and x["status"] == [200, 200, 302, 200][i]
                 and x["authorization_attached"] is (i != 3) for i, x in enumerate(t["requests"]))
         and t["elapsed_seconds"] <= 180, "transport zero-proof and exact four-request sequence")
    need(physical["schema"] == "ROOT361_EXACT_ORIGINAL_OBJECT_RAW_GIT_PHYSICAL_CUSTODY_V1"
         and physical["status"] == "FULL_PHYSICAL_READBACK_VERIFIED" and physical["mode"] == "RAW_GIT"
         and physical["source"] == p["source"] and physical["object"] == p["object"]
         and physical["full_decoded_identity"] == p["object"] and physical["all_bytes_exact"] is True
         and physical["original_receipt"] == pins["original_receipt"] and physical["root_adoption"] == pins["adoption"]
         and physical["transport_manifest"] == pins["transport_manifest"]
         and physical["transport_receipt"] == pins["transport"] and physical["reconstruction"] == pins["reconstruction"]
         and physical["physical_commit"] == p["physical_commit"] and physical["physical_path"] == p["physical_path"]
         and physical["new_proof_execution"] is False
         and str(physical["transport_run"]) == str(t["current_run"]) and physical["transport_head"] == t["current_head"],
         "complete original physical custody")
    value = physical["full_file_readback"]["structuredContent"]
    need(value["encoding"] == "base64" and value["sha"] == p["object"]["git_blob"]
         and value["display_url"] == "https://github.com/" + REPO + "/blob/" + p["physical_commit"] + "/" + p["physical_path"],
         "supported full physical readback exact commit/path")
    binary = base64.b64decode(re.sub(r"\s+", "", value["content"]), validate=True)
    checked(binary, p["object"], "Complete original SafeAncestry physical bytes")
    need(reconstruction["object"] == p["object"] and reconstruction["receipt"] == pins["transport"]
         and reconstruction["manifest"] == pins["transport_manifest"]
         and reconstruction["original_receipt"] == pins["original_receipt"]
         and reconstruction["root_adoption"] == pins["adoption"]
         and reconstruction["all_byte_hashes_exact"] is True
         and reconstruction["physical_readback_pending"] is True
         and physical["reconstruction_historical_pending_flag_preserved"] is True
         and reconstruction["no_new_mathematical_credit"] is True,
         "historical pending reconstruction retained with later actual physical completion")
    SAFE_COPY_VALIDATED = True
    return {"kind": "EXACT_ORIGINAL_SAFE_ANCESTRY_THREE_GATE_PASS_COPY",
            "module": p["module"], "source": p["source"], "object": p["object"],
            "original_evidence": pins, "original_source_compiler_invocations": 1,
            "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
            "original_separate_official_checker": True, "physical_copy_verified": True,
            "no_compile": True, "no_replay": True}

def validate_stage33_support_original(available):
    """Qualify the one original Support67ca result and its already recovered RAW object."""
    p, pins = STAGE33_SUPPORT_PROVIDER_SPEC, STAGE33_SUPPORT_EVIDENCE_PINS
    def need(ok, label):
        if not ok:
            raise RuntimeError("Accepted Stage33 Support67ca copy: " + label)
    need(p in LITERAL89_PROVIDER_SPECS and all(i in available for i in p["imports"]),
         "exact selected provider and already qualified direct imports")
    d = {name: pinned_json(pin, "Support67ca complete " + name)[0] for name, pin in pins.items()}
    r, a, om, oc = d["receipt"], d["adoption"], d["manifest"], d["source_catalog"]
    authority, creation = d["original_authority"], d["creation"]
    tr, tm, rec, ph = d["transport"], d["transport_manifest"], d["reconstruction"], d["physical"]
    old = oc["sources"][0]
    need(len(oc["sources"]) == 1 and om["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
         and om["source_catalog"] == pins["source_catalog"] and om["provider_catalog"] == SUPPORT26_CATALOG_PIN
         and om["controller_identity"] == SUPPORT26_CONTROLLER_PIN
         and om["runtime"] == PINNED_RUNTIME and om["checker"] == PINNED_CHECKER
         and om["limits"] == PINNED_LIMITS and om["standard_object_catalog"] == M["standard_object_catalog"],
         "complete original one-source/current26 context")
    need(old["module"] == p["module"] and old["source_identity"] == p["source"] and old["imports"] == p["imports"]
         and old["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
         and old["exact_ordered_audit_names"] == p["ordered_audits"]
         and old["exact_ordered_imported_audit_names"] == p["ordered_audits"]
         and old["expected_audit_count"] == old["expected_imported_audit_count"] == 6,
         "original source, imports and six audits")
    checked(old["full_source_utf8"].encode(), p["source"], "Support67ca exact source")
    need(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1" and r["module"] == p["module"]
         and r["source"] == p["source"] and r["exact_source_utf8"] == old["full_source_utf8"]
         and r["source_after"] == p["source"] and r["imports"] == p["imports"]
         and r["input_manifest"] == pins["manifest"] and r["source_catalog"] == pins["source_catalog"]
         and r["source_catalog_index"] == 0 and r["source_commit"] == p["original_head"]
         and r["status"] == r["verification_status"] == PASS and r["invocations"] == 1
         and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
         and r["object"] == p["object"] and r["provider_source_objects_unchanged"] is True
         and r["compile_preserved_before_checker"] is True
         and r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
         "one actually successful original source/object result")
    need(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
         "exact three original process stages")
    for stage in r["stages"].values():
        need(stage["status"] == "COLLECTED" and stage["process_created"] is True
             and stage["exit_code"] == 0 and stage["wall_timeout"] is False
             and 0 <= stage["elapsed_seconds"] <= PINNED_LIMITS["per_process_seconds"],
             "actual bounded successful process")
        checked(stage["stdout"].encode(), stage["stdout_identity"], "Support original stdout")
        checked(stage["stderr"].encode(), stage["stderr_identity"], "Support original stderr")
    need(r["stages"]["compile"]["argv"][-1] == p["module"].replace(".", "/") + ".lean"
         and r["stages"]["compile"]["argv"][1:3] == ["-j1", "-o"]
         and r["stages"]["official_checker"]["argv"][1:] == ["-v", p["module"]]
         and r["stages"]["imported_axiom_audit"]["argv"][1] == "-j1"
         and len({s["cwd"] for s in r["stages"].values()}) == 1
         and r["object_versions"] and all(v["identity"] == p["object"] for v in r["object_versions"]),
         "same original module/object and context")
    for field, stage_name in (("inline_axiom_audit", "compile"), ("imported_axiom_audit", "imported_axiom_audit")):
        stage = r["stages"][stage_name]
        actual = audit_output(stage, p["ordered_audits"])
        need(actual == r[field] and actual["passed"] is True, "six exact successful audit reports")
    checked(r["imported_audit_source_utf8"].encode(), old["imported_audit_source_identity"],
            "Support complete original imported driver")
    need(r["imported_audit_source_utf8"] == old["imported_audit_source_utf8"]
         and r["imported_api_type_checks"] == {"names": [], "command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS",
              "passed": True, "source": old["imported_audit_source_identity"]},
         "original imported driver qualification")
    rt = r["runtime_integrity_before"]
    need(rt == r["runtime_integrity_after"] and rt["status"] == "EXACT"
         and rt["standard_object_count"] == 1471 and rt["standard_catalog"] == M["standard_object_catalog"]
         and rt["lean_sha256"] == COPY_RUNTIME["compiler_sha256"]
         and rt["checker_identity"]["sha256"] == COPY_RUNTIME["checker_sha256"],
         "unchanged original compiler/checker/standard objects")
    b, entry = authority["binding"], r["original_entry"]
    need(b == STAGE33_SUPPORT_ORIGINAL_BINDING and len(b) == 31
         and b == creation["binding"] == entry["binding"]
         and b["owner_anchor"] == om["owner_anchor"] and b["claim_marker"] == om["claim_marker"]
         and b["manifest"] == pins["manifest"] and b["controller"] == SUPPORT26_CONTROLLER_PIN
         and b["source_catalog"] == pins["source_catalog"] and b["provider_catalog"] == SUPPORT26_CATALOG_PIN
         and b["module"] == p["module"] and b["source"] == p["source"]
         and b["run_id"] == str(p["original_run"]) and b["head"] == p["original_head"]
         and b["job_id"] == p["original_job"] and b["run_attempt"] == 1
         and b["ordered_audits"] == p["ordered_audits"],
         "complete original historical 31-field binding")
    args, response = creation["arguments"], creation["original_response"]
    checked(args["content"].encode(), authority["binding_identity"], "Complete original Support binding")
    need(json.loads(args["content"]) == b and creation["binding_identity"] == authority["binding_identity"]
         and entry["binding_identity"] == authority["binding_identity"]
         and authority["original_creation_custody"] == pins["creation"]
         and creation["tool"] == "mcp__codex_apps__github_create_file" and "sha" not in args
         and args["repository_full_name"] == REPO and args["branch"] == "main"
         and args["path"] == b["global_entry_path"] == entry["binding_path"]
         and response["isError"] is False and response["structuredContent"]["commit_sha"] == entry["commit"]
         and creation["full_creation_commit"]["sha"] == entry["commit"]
         and len(creation["full_creation_commit"]["files"]) == 1,
         "actual create-only success and single-file commit")
    added = creation["full_creation_commit"]["files"][0]
    need(added["filename"] == args["path"] and added["status"] == "added"
         and added["sha"] == authority["binding_identity"]["git_blob"]
         and creation["full_file_readback"]["isError"] is False
         and creation["full_file_readback"]["structuredContent"]["content"] == args["content"]
         and entry["created_by_this_controller"] is False and entry["readback_complete"] is True
         and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
         and entry["repository_write_by_runner"] is False and entry["source_invocations"] == 0
         and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True
         and r["source_entry_claim_created_by_runner"] is False,
         "original readback and pre-Popen authority")
    admission = authority["admission"]
    need(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
         and admission["schema"] == "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" and admission["repository"] == REPO
         and admission["run_id"] == b["run_id"] and admission["run_attempt"] == 1
         and admission["head"] == b["head"] and admission["manifest"] == pins["manifest"]
         and admission["entries"] == [entry["creation_authority"]["original_connector_record"]],
         "exact original seven-field admission")
    owner_response = authority["full_owner_readback"]
    need(owner_response["isError"] is False, "complete original owner readback")
    owner = json.loads(owner_response["structuredContent"]["content"])
    need(owner["id"] == b["owner_anchor"] and authority["delimited_admission"] in owner["body"],
         "historical owner and literal original admission")
    need(a["status"] == "FULL_PASS" and a["receipt"] == pins["receipt"] and a["original_authority"] == pins["original_authority"]
         and a["frozen_manifest"] == pins["manifest"] and a["controller"] == SUPPORT26_CONTROLLER_PIN
         and a["run"] == p["original_run"] and a["head"] == p["original_head"] and a["job"] == p["original_job"]
         and a["verification"]["source"] == p["source"] and a["verification"]["object"] == p["object"]
         and a["verification"]["inline_audits"] == a["verification"]["imported_audits"] == 6,
         "Root original adoption")
    terminal = {}
    for name in ("run", "jobs", "artifacts"):
        wrapper = d["actual_metadata"][name]
        need(wrapper["isError"] is False, "original terminal metadata response")
        terminal[name] = json.loads(wrapper["structuredContent"]["content"])
    need(terminal["run"]["id"] == p["original_run"] and terminal["run"]["head_sha"] == p["original_head"]
         and terminal["run"]["run_attempt"] == 1 and terminal["run"]["status"] == "completed",
         "actual original terminal run")
    for field in ("compile_carrier", "final_carrier"):
        carrier = r[field]
        need(carrier == a[field] and carrier["run"] == str(p["original_run"])
             and carrier["head"] == p["original_head"] and carrier["immutable_overwrite"] is False
             and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False,
             "two original immutable successful artifacts")
        matches = [x for x in terminal["artifacts"]["artifacts"] if x["id"] == carrier["artifact_id"]]
        need(len(matches) == 1 and matches[0]["name"] == carrier["artifact_name"]
             and matches[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
             and matches[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
             and matches[0]["workflow_run"]["id"] == p["original_run"]
             and matches[0]["workflow_run"]["head_sha"] == p["original_head"], "original artifact metadata")
    carrier = r["compile_carrier"]
    need(tr["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
         and tr["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
         and tr["source"] == p["source"] and tr["object"] == p["object"]
         and tr["original_full_PASS_receipt"] == pins["receipt"] and tr["Root_adoption"] == pins["adoption"]
         and tr["original_run"] == p["original_run"] and tr["original_head"] == p["original_head"]
         and tr["artifact_id"] == carrier["artifact_id"] and tr["package"] == carrier["package"]
         and tr["outer_archive"] == carrier["outer_archive"] and tr["artifact_name"] == carrier["artifact_name"]
         and tr["package_member"] == carrier["package_member"] and tr["manifest"] == pins["transport_manifest"]
         and tr["controller"] == tm["controller"] and tr["limits"] == tm["limits"]
         and tm["status"] == "ROOT_FROZEN_FOR_ONE_TRANSPORT" and tm["no_proof_execution"] is True
         and tm["object"] == p["object"] and tm["source"] == p["source"]
         and tm["original_receipt"] == pins["receipt"] and tm["root_adoption"] == pins["adoption"],
         "successful exact object-only transport")
    need(all(tr[k] == 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds",
             "source_entries", "repository_mutations", "request_retries", "original_job_log_endpoint_reads"))
         and len(tr["requests"]) == 4 and [x["method"] for x in tr["requests"]] == ["GET"] * 4
         and [x["status"] for x in tr["requests"]] == [200, 200, 302, 200]
         and [x["authorization_attached"] for x in tr["requests"]] == [True, True, True, False]
         and tr["signed_redirect_authorization_forwarded"] is False, "no proof execution or transport replay")
    need(rec["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1" and rec["mode"] == "RAW_GIT"
         and str(rec["run"]) == tr["current_run"] and rec["head"] == tr["current_head"]
         and rec["object"] == p["object"] and rec["receipt"] == pins["transport"]
         and rec["original_receipt"] == pins["receipt"] and rec["root_adoption"] == pins["adoption"]
         and rec["manifest"] == pins["transport_manifest"] and rec["all_byte_hashes_exact"] is True
         and rec["physical_readback_pending"] is True and rec["no_new_mathematical_credit"] is True,
         "historical reconstruction remains separately qualified")
    need(ph["schema"] == "P196_EXACT_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1" and ph["repository"] == REPO
         and ph["commit"] == p["physical_commit"] and ph["path"] == p["physical_path"] and ph["mode"] == "RAW_GIT"
         and ph["object"] == ph["physical_payload"] == p["object"] and ph["descriptor"] is None
         and ph["transport_receipt"] == pins["transport"] and ph["root_reconstruction"] == pins["reconstruction"]
         and ph["original_PASS_receipt"] == pins["receipt"] and ph["Root_adoption"] == pins["adoption"]
         and ph["all_decoded_bytes_equal"] is True and ph["raw_git_availability_asserted"] is True
         and ph["proof_credit_added"] is False, "later exact physical RAW custody")
    response, captured = ph["supported_full_base64_response"], ph["supported_full_base64_response"]["structuredContent"]
    need(response["isError"] is False and captured["encoding"] == "base64"
         and captured["sha"] == p["object"]["git_blob"]
         and captured["display_url"] == "https://github.com/" + REPO + "/blob/" + ph["commit"] + "/" + ph["path"],
         "supported complete physical response")
    checked(base64.b64decode(re.sub(r"\s+", "", captured["content"]), validate=True),
            p["object"], "Support67ca full original RAW object readback")
    return d

def validate_legacy_copy_catalog():
    """Join two unchanged historical qualification contexts to the exact current33 union."""
    global SUPPORT26_AUTHORITY_CATALOG, HISTORY24_AUTHORITY_CATALOG
    expected = LITERAL89_PROVIDER_SPECS
    if (PROVIDERS["schema"] != "P196_LITERAL89_EXACT_THIRTY_THREE_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "ALL_THIRTY_THREE_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or PROVIDERS["count"] != 33 or PROVIDERS["required_union"] != 33 or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["accepted_pairs"] != expected[:12]
            or PROVIDERS["compiled_proof_providers"] != expected[12:]
            or PROVIDERS["native_inline_providers"] != [] or PROVIDERS["donors"] != []
            or PROVIDERS["authorities"] != LITERAL89_COPY_AUTHORITY_PINS
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in expected]
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in expected)):
        raise RuntimeError("Only the exact literal89 thirty-three original copied providers are selected")
    SUPPORT26_AUTHORITY_CATALOG, _ = pinned_json(SUPPORT26_CATALOG_PIN, "Executed Support26 qualification catalogue")
    HISTORY24_AUTHORITY_CATALOG, _ = pinned_json(HISTORY24_CATALOG_PIN, "Executed history24 qualification catalogue")
    union, _ = pinned_json(LITERAL89_COPY_AUTHORITY_PINS["source_union"], "Reviewed literal89 exact33 source union")
    if (union["count"] != 33 or len(union["providers"]) != 33
            or union["providers"][:31] != expected[:31]
            or union["providers"][32] != expected[32]
            or union["providers"][31] != STAGE33_SUPPORT_UNION_ROW
            or {k: union["providers"][31][k] for k in ("module", "source", "object", "imports")}
               != {k: expected[31][k] for k in ("module", "source", "object", "imports")}
            or SUPPORT26_AUTHORITY_CATALOG["accepted_pairs"] + SUPPORT26_AUTHORITY_CATALOG["compiled_proof_providers"] != expected[:26]):
        raise RuntimeError("Reviewed source union and complete original Support26 rows differ")
    original24 = HISTORY24_AUTHORITY_CATALOG["accepted_pairs"] + HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"]
    if (len(original24) != 24 or HISTORY24_AUTHORITY_CATALOG["count"] != 24
            or HISTORY24_AUTHORITY_CATALOG["compiled_proof_providers"] != HISTORY24_COMPILED_PROVIDER_SPECS):
        raise RuntimeError("Complete historical history24 authority differs")
    for old in original24:
        matches = [p for p in expected if p["module"] == old["module"]]
        if (len(matches) != 1
                or any(matches[0][k] != old[k] for k in ("source", "object", "imports", "transport"))):
            raise RuntimeError("Historical history24 source/object/import/carrier projection differs")
    available = validate_support26_copy_authority()
    if available != {p["module"] for p in expected[:26]}:
        raise RuntimeError("Complete original twenty-six qualification did not close")
    for provider, validator in ((MOD11_PROVIDER_SPEC, validate_mod11_original_pass),
                                (HISTORY_PROVIDER_SPEC, validate_history_original_pass),
                                (D434_PROVIDER_SPEC, validate_d434_original_pass),
                                (PART01_PROVIDER_SPEC, validate_part01_original_pass),
                                (PART02_PROVIDER_SPEC, validate_part02_original_pass)):
        if provider not in expected or provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Accepted history prerequisite order differs")
        validator()
        available.add(provider["module"])
    validate_stage33_support_original(available)
    available.add(STAGE33_SUPPORT_PROVIDER_SPEC["module"])
    if SAFE_PROVIDER_SPEC != expected[32] or any(i not in available for i in SAFE_PROVIDER_SPEC["imports"]):
        raise RuntimeError("Accepted SafeAncestry direct prerequisite differs")
    validate_safe_ancestry_original_pass()
    available.add(SAFE_PROVIDER_SPEC["module"])
    ordered, edges = set(), []
    for p in expected:
        if p["module"] in ordered:
            raise RuntimeError("Duplicate copied provider")
        for imported in p["imports"]:
            if imported.startswith("P196."):
                if imported not in ordered:
                    raise RuntimeError("Copied provider topology differs")
                edges.append({"module": p["module"], "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external provider import")
        ordered.add(p["module"])
    if (available != ordered or len(ordered) != 33 or len(edges) != 41
            or PROVIDERS["project_edges"] != edges or PROVIDERS["standard_roots"] != ["Std"]):
        raise RuntimeError("Exact literal89 copied graph did not close")
    return available

def hydrate_providers():
    validate_legacy_copy_catalog()
    original17, _ = pinned_json(CURRENT_PROVIDER_AUTHORITY_PINS["original17_catalog"],
                                "Complete original qualification for copied-context evidence")
    restoration = []
    for index, provider in enumerate(LITERAL89_PROVIDER_SPECS, 1):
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
        if index <= 12:
            evidence = {
                "kind": "EXACT_CURRENT9074621_QUALIFIED_COPY",
                "canonical_authority": COPY_AUTHORITIES["current_provider_catalog"],
                "canonical_provider_index": provider["canonical_provider_index"],
                "complete_original_qualification": original17["canonical_provider_records"][index - 1],
                "original_guard6_cache": COPY_AUTHORITIES["original_guard6_cache"],
                "qualified_receipt": provider["qualified_receipt"],
                "later_six_portability": COPY_AUTHORITIES["later_object_portability"] if index >= 7 else None,
                "retained_transport": transport, "new_official_checker_credit": False,
                "no_compile": True, "no_replay": True}
        else:
            evidence = {
                "kind": "EXACT_LITERAL89_ORIGINAL_QUALIFIED_PROOF_COPY",
                "complete_selected_qualification": provider,
                "original_native_invocations": 1,
                "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
                "retained_transport": transport, "no_compile": True, "no_replay": True}
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"], evidence))
    if len(PROVIDER_PINS) != 33 or len(INITIAL_PROVIDER_MODULES) != 33:
        raise RuntimeError("The exact thirty-three copied providers are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "P196_LITERAL89_THIRTY_THREE_COPY_CONTEXT_V1",
        "accepted": 12, "owned_actual_PASS": 21, "native_inline_only": 0, "installed": restoration,
        "original_authorities": LITERAL89_COPY_AUTHORITY_PINS, "archive_donor_downloads": 0,
        "original_support26_qualification": SUPPORT26_CATALOG_PIN,
        "original_history24_qualification": HISTORY24_CATALOG_PIN,
        "accepted_support_original_evidence": STAGE33_SUPPORT_EVIDENCE_PINS,
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
    })
    return restoration


if __name__ == "__main__":
    sys.exit(main())
