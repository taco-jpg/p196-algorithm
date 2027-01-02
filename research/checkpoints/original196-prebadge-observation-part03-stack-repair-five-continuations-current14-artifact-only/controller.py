#!/usr/bin/env python3
"""One fresh Observation Part03 repair and five original zero-entry continuations.
Fourteen exact accepted copies preserve their original qualification and physical custody.
Root alone freezes, activates and creates the fresh and first-continuation binding files.
Six complete drivers retain 36 full types and 10 ordered imported axiom reports.
All native, HTTP and artifact limits remain unchanged; the finite entry cutoff may leave later subjects unentered.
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
PREFIX = "research/checkpoints/original196-prebadge-observation-part03-stack-repair-five-continuations-current14-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original196-prebadge-observation-part03-stack-repair-five-continuations-current14-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8302706624
CLAIM_MARKER = "ORIGINAL196_PREBADGE_OBSERVATION_PART03_STACK_REPAIR_FIVE_CONTINUATIONS_CURRENT14_HOSTED_RESERVED"
TARGET_SOURCES = ("f8291b057e50653d58ac3fdbe341bbf3b78de4cc", "ca5a0c76d6a04471f182657c7c69394b79609458", "207e263b691dbcfb00fc7d6e1be89e76fd9fb27d", "97929bfcc063a1de5e317a6a7d4f9af372fdd22a", "fa5a0281118cd7ccbbcf03a4e4481e144da0e73f", "1550b8023a09f7e263d906aa4a955ab6b0ed8a6c")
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

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3", "bcc6e37845e38b79d19f76624d9a71be148ff7c9", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "4352d49a986003e9fe1dab52714233109faf099a", "3909b7a1d8a2e90fd84dc0aa376965aa60342407", "48e519de0dbdbcdeb43144a855bc56de75e0bb3e", "ebc1388c7ac2776911ea7f8224180d89d18bf9fb", "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "b8cbeabbe2e037a3d2c899002acb4b447609b163", "e44b8bfe5361720837db4ebccad28e9d7ac8a2da", "aa53a52fc6d4303d5159678e05e26d092df3f56d", "cec139129bd249c277312632f7dc9a6589dd71ab", "0bbb3d636457794a2c78b871bd5b1232e62509af", "4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb", "936e2df6389e74e4d020f2faee2bf9aea77d8f0f", "9db953ecf6fdbe4ab107beeda095cc908102065d", "d4345497be977509ee01f9f9fad20ac249d169c5", "4bc0ed5e9cd28ce8f1eda68126aa948730d789e1", "7a6c51b38ea907c087e0b225400186ec61bffb79", "9afd9e9e1dcf71a2d3ce0f16765c5147e65fd8ab", "6c50ae21375785baf7a50bb111901d632795f878", "72f84996bd55006839ad1d316733b646d7b154b0", "994a7e69a80cafe30ba2e1c873d86e76fa3ee70b", "deefa852a33bb36b3453898fae41bbe482581f65", "81c24ad8b1b0c5de670a61e5593f8c045ab45866", "fd1088211e103ef6515b33f4a6dbf776a8517bca", "b1541ba84c30f9b2231fa7801b059e185fb31495", "e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71", "6d48a2c32e3fca26f18065421a6642776f998c3f", "8d7552866eaf171de04592c8b3e883107464f2cd", "6d13a73be614cf3edd6ef862d1c8379c0527b54a", "32b4f270552a366c57055b65675080e4ad76c0b0", "36a6d71bc5b83742319422d6bd15477a94f296ff", "b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6", "196942d7e5039321c1b00cdd3105b292d8b4b915", "cddd907dc1982ad2c5556136a6f52c22d66882cc")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_OBSERVATION_PART03_REPAIR_FIVE_CONTINUATIONS_CURRENT14_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_OBSERVATION_PART03_REPAIR_FIVE_CONTINUATIONS_CURRENT14_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0

TARGET_SPECS = json.loads("[{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart03\",\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationCacheStart\"],\"audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\"],\"imported_audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact reviewed phase-cached finite Observation certification stage; no all-time original196 safety claim.\",\"predecessor\":{\"source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"Root_adoption\":{\"bytes\":9100,\"sha256\":\"455b5cf9edb18adca273ba7b597208ded5b4c8b433220a7da7ec7cbb1ba001c2\",\"git_blob\":\"a15f790582efc8d7cc28cd7f91b4d05da3fc9b85\"},\"original_summary\":{\"bytes\":108742,\"sha256\":\"6f2e3ead947a58e1a08bf751f3c99116398dbb324860d87ec3b7c039c1022435\",\"git_blob\":\"03fd1a384d2c667d485f11b319e05705608f678f\"},\"terminal_metadata\":{\"bytes\":29931,\"sha256\":\"a5014f8c1aa70e6e07bb4eda2da62734f8fa51fd671ab1a4b7a9e09284e3f24f\",\"git_blob\":\"14c6c31dee471ed3681af285efa98363c524c75e\"},\"disposition\":\"CONSUMED_ORIGINAL_STACK_OVERFLOW_NO_OBJECT_NO_REPLAY\",\"original_run_id\":\"53289231420\",\"original_job_id\":165029610100,\"compile_exit_code\":-6,\"elapsed_seconds\":106.08380328599992,\"measured_site\":null,\"exact_repair_delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"historical_source_basis\":{\"source\":{\"bytes\":64183,\"sha256\":\"e7d0f40db15a86f05b818ce9f9c2717b6bba6b8eb86e7a66365f074c170a2951\",\"git_blob\":\"8d7552866eaf171de04592c8b3e883107464f2cd\"},\"receipt\":{\"bytes\":141927,\"sha256\":\"fbb9d8c4ec1bab4d7c380aa72cb10f998a9093e5be0528e54046bff21f50b907\",\"git_blob\":\"806d7afd68bcfa8c272fe57fd6728357c4dab9fc\"},\"Root_adoption\":{\"bytes\":17141,\"sha256\":\"1859623343c775834f396a7b0a1eca5cb7d3df6340a4da90ceda5e0bb422c5b1\",\"git_blob\":\"302cfc58fa4726d5ad736accba9bec86efd093a5\"},\"disposition\":\"CONSUMED_ORIGINAL_INTERNAL_PANIC_OUT_OF_MEMORY_NO_OBJECT_NO_REPLAY\",\"elapsed_seconds\":179.53427710199998,\"measured_site\":null,\"exact_cache_repair_delta\":{\"bytes\":81510,\"sha256\":\"62fe476a86fda393caec68a893209ef22f21ece42d55ec5a0cecf03673641b31\",\"git_blob\":\"1a3ab2b737a50576f839ecef5db397dda747d846\"},\"prior_whole_split_history\":{\"source\":{\"bytes\":260702,\"sha256\":\"6b1ae50385e644097ab24b6573ffa4fa75b412fde2f7003b51b7b52e5e24ff05\",\"git_blob\":\"e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71\"},\"receipt\":{\"bytes\":346241,\"sha256\":\"14f5f5c10c3da0c71bb38d1a089b939227868ef942a25e70b9da44097398c9b4\",\"git_blob\":\"8aa02aa7c605bb7e93ff7a803638c3f54d1d0524\"},\"disposition\":\"CONSUMED_ORIGINAL_COMPILE_OUT_OF_MEMORY_EMPTY_STDOUT_NO_OBJECT_NO_RETRY\",\"elapsed_seconds\":324.77356,\"measured_site\":null,\"structural_split_delta\":{\"bytes\":172038,\"sha256\":\"40a4c08ac893c96be58837df9e3b226d7560d52b1a128ce080949e4ceb6c9a5a\",\"git_blob\":\"57ccc42c3831d34cae748612eb56ec05ab24c58f\"},\"mathematical_body_changes\":0}}},\"type_checks\":[],\"imported_type_bindings\":[{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\",\"complete_type\":\":\\n    (boundedViews 2).all (prefixCovered prefixGroups_2 2) = true\",\"command\":\"example :\\n    (boundedViews 2).all (prefixCovered prefixGroups_2 2) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\"}],\"imported_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"diagnostic_directives\":[\"#check prefix_check_2_36\",\"#check prefix_check_2_37\",\"#check prefix_check_2_38\",\"#check prefix_check_2_39\",\"#check prefix_check_2_40\",\"#check prefix_check_2_41\",\"#check prefix_check_2_42\",\"#check prefix_check_2_43\",\"#check prefix_check_2_44\",\"#check prefix_check_2_45\",\"#check prefix_check_2_46\",\"#check prefix_check_2_47\",\"#check prefix_check_2_48\",\"#check prefix_check_2_49\",\"#check prefix_check_2_50\",\"#check prefix_check_2_51\",\"#check prefix_check_2_52\",\"#check prefix_check_2_53\",\"#check prefix_check_2_54\",\"#check prefix_check_2_55\",\"#check prefix_check_2_56\",\"#check prefix_check_2_57\",\"#check prefix_check_2_58\",\"#check prefix_check_2_59\",\"#check prefix_check_2_60\",\"#check prefix_check_2_61\",\"#check prefix_check_2_62\",\"#check prefix_check_2_63\",\"#check prefix_check_2_64\",\"#check prefix_check_2_65\",\"#check prefix_check_2_66\",\"#check prefix_check_2_67\",\"#check prefix_check_2_68\",\"#check prefix_check_2_69\",\"#check prefix_check_2_70\",\"#check prefix_check_2_71\",\"#check input_family_two_shape\",\"#check input_range_nineteen\",\"#check input_family_blocks\",\"#check input_block_split_2_0\",\"#check input_block_split_2_1\",\"#check input_block_split_2_2\",\"#check input_block_split_2_3\",\"#check input_block_split_2_4\",\"#check input_block_split_2_5\",\"#check input_block_split_2_6\",\"#check input_block_split_2_7\",\"#check input_block_split_2_8\",\"#check input_block_split_2_9\",\"#check input_block_split_2_10\",\"#check input_block_split_2_11\",\"#check input_block_split_2_12\",\"#check input_block_split_2_13\",\"#check input_block_split_2_14\",\"#check input_block_split_2_15\",\"#check input_block_split_2_16\",\"#check input_block_split_2_17\",\"#check input_block_split_2_18\",\"#check input_block_split_2_19\",\"#check input_block_split_2_20\",\"#check input_block_split_2_21\",\"#check input_block_split_2_22\",\"#check input_block_split_2_23\",\"#check input_block_split_2_24\",\"#check input_block_split_2_25\",\"#check input_block_split_2_26\",\"#check input_block_split_2_27\",\"#check input_block_split_2_28\",\"#check input_block_split_2_29\",\"#check input_block_split_2_30\",\"#check input_block_split_2_31\",\"#check input_block_split_2_32\",\"#check input_block_split_2_33\",\"#check input_block_split_2_34\",\"#check input_block_split_2_35\",\"#check input_block_split_2_36\",\"#check input_block_split_2_37\",\"#check input_block_split_2_38\",\"#check input_block_split_2_39\",\"#check input_chunk_split_2_71\",\"#check input_split_2\",\"#check prefix_coverage_2\"],\"diagnostic_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_36\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_37\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_38\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_39\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_40\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_41\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_42\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_43\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_44\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_45\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_46\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_47\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_48\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_49\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_50\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_51\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_52\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_53\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_54\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_55\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_56\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_57\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_58\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_59\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_60\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_61\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_62\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_63\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_64\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_65\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_66\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_67\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_68\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_69\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_70\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_check_2_71\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_family_two_shape\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_range_nineteen\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_family_blocks\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_3\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_4\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_5\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_6\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_7\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_8\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_9\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_10\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_11\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_12\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_13\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_14\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_15\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_16\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_17\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_18\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_19\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_20\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_21\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_22\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_23\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_24\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_25\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_26\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_27\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_28\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_29\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_30\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_31\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_32\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_33\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_34\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_35\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_36\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_37\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_38\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_block_split_2_39\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_chunk_split_2_71\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.input_split_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\"],\"entry_kind\":\"FRESH_ORIGINAL\"},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationPart03\"],\"audits\":[],\"imported_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"predecessor\":{\"source\":{\"bytes\":260702,\"sha256\":\"6b1ae50385e644097ab24b6573ffa4fa75b412fde2f7003b51b7b52e5e24ff05\",\"git_blob\":\"e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71\"},\"receipt\":{\"bytes\":346241,\"sha256\":\"14f5f5c10c3da0c71bb38d1a089b939227868ef942a25e70b9da44097398c9b4\",\"git_blob\":\"8aa02aa7c605bb7e93ff7a803638c3f54d1d0524\"},\"disposition\":\"CONSUMED_ORIGINAL_COMPILE_OUT_OF_MEMORY_EMPTY_STDOUT_NO_OBJECT_NO_RETRY\",\"elapsed_seconds\":324.77356,\"measured_site\":null,\"structural_split_delta\":{\"bytes\":172038,\"sha256\":\"40a4c08ac893c96be58837df9e3b226d7560d52b1a128ce080949e4ceb6c9a5a\",\"git_blob\":\"57ccc42c3831d34cae748612eb56ec05ab24c58f\"},\"mathematical_body_changes\":0},\"type_checks\":[],\"imported_type_bindings\":[{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_0\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_0\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_1\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_1\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_1\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_1\"}],\"imported_driver\":{\"bytes\":962,\"sha256\":\"0229a9cef54dc0f20ed9213402365fe34c4c98470c2d1661ea815ce95e6d98b8\",\"git_blob\":\"2bb932d65d93910ef876d70a8dc57346eab1c194\"},\"diagnostic_directives\":[\"#check block_left_0_0_0_checked\",\"#check block_left_0_0_1_checked\",\"#check block_left_0_0_2_checked\",\"#check block_left_0_0_3_checked\",\"#check block_left_0_0_4_checked\",\"#check block_left_0_0_5_checked\",\"#check block_left_0_0_6_checked\",\"#check suffix_left_0_0\",\"#check block_right_0_0_0_checked\",\"#check block_right_0_0_1_checked\",\"#check block_right_0_0_2_checked\",\"#check block_right_0_0_3_checked\",\"#check block_right_0_0_4_checked\",\"#check block_right_0_0_5_checked\",\"#check block_right_0_0_6_checked\",\"#check suffix_right_0_0\",\"#check block_left_0_1_0_checked\",\"#check block_left_0_1_1_checked\",\"#check block_left_0_1_2_checked\",\"#check block_left_0_1_3_checked\",\"#check block_left_0_1_4_checked\",\"#check block_left_0_1_5_checked\",\"#check block_left_0_1_6_checked\",\"#check suffix_left_0_1\",\"#check block_right_0_1_0_checked\",\"#check block_right_0_1_1_checked\",\"#check block_right_0_1_2_checked\",\"#check block_right_0_1_3_checked\",\"#check block_right_0_1_4_checked\",\"#check block_right_0_1_5_checked\",\"#check block_right_0_1_6_checked\",\"#check suffix_right_0_1\"],\"diagnostic_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_0_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_0_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_0_1_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_0_1_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_1\"],\"entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\"},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationPart04\"],\"audits\":[],\"imported_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"predecessor\":{\"source\":{\"bytes\":260702,\"sha256\":\"6b1ae50385e644097ab24b6573ffa4fa75b412fde2f7003b51b7b52e5e24ff05\",\"git_blob\":\"e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71\"},\"receipt\":{\"bytes\":346241,\"sha256\":\"14f5f5c10c3da0c71bb38d1a089b939227868ef942a25e70b9da44097398c9b4\",\"git_blob\":\"8aa02aa7c605bb7e93ff7a803638c3f54d1d0524\"},\"disposition\":\"CONSUMED_ORIGINAL_COMPILE_OUT_OF_MEMORY_EMPTY_STDOUT_NO_OBJECT_NO_RETRY\",\"elapsed_seconds\":324.77356,\"measured_site\":null,\"structural_split_delta\":{\"bytes\":172038,\"sha256\":\"40a4c08ac893c96be58837df9e3b226d7560d52b1a128ce080949e4ceb6c9a5a\",\"git_blob\":\"57ccc42c3831d34cae748612eb56ec05ab24c58f\"},\"mathematical_body_changes\":0},\"type_checks\":[],\"imported_type_bindings\":[{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_0\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_0\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_1\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_1\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_1\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_1\"}],\"imported_driver\":{\"bytes\":962,\"sha256\":\"a2d637351805a96559f5c733afe7db438d1ab8f5993bdef4d1fc052b857ee47a\",\"git_blob\":\"b2a02711d2934b087fa04c2499103f66e84ff89f\"},\"diagnostic_directives\":[\"#check block_left_1_0_0_checked\",\"#check block_left_1_0_1_checked\",\"#check block_left_1_0_2_checked\",\"#check block_left_1_0_3_checked\",\"#check block_left_1_0_4_checked\",\"#check block_left_1_0_5_checked\",\"#check block_left_1_0_6_checked\",\"#check suffix_left_1_0\",\"#check block_right_1_0_0_checked\",\"#check block_right_1_0_1_checked\",\"#check block_right_1_0_2_checked\",\"#check block_right_1_0_3_checked\",\"#check block_right_1_0_4_checked\",\"#check block_right_1_0_5_checked\",\"#check block_right_1_0_6_checked\",\"#check suffix_right_1_0\",\"#check block_left_1_1_0_checked\",\"#check block_left_1_1_1_checked\",\"#check block_left_1_1_2_checked\",\"#check block_left_1_1_3_checked\",\"#check block_left_1_1_4_checked\",\"#check block_left_1_1_5_checked\",\"#check block_left_1_1_6_checked\",\"#check suffix_left_1_1\",\"#check block_right_1_1_0_checked\",\"#check block_right_1_1_1_checked\",\"#check block_right_1_1_2_checked\",\"#check block_right_1_1_3_checked\",\"#check block_right_1_1_4_checked\",\"#check block_right_1_1_5_checked\",\"#check block_right_1_1_6_checked\",\"#check suffix_right_1_1\"],\"diagnostic_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_0_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_0_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_1_1_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_1_1_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_1\"],\"entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\"},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationPart05\"],\"audits\":[],\"imported_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"predecessor\":{\"source\":{\"bytes\":260702,\"sha256\":\"6b1ae50385e644097ab24b6573ffa4fa75b412fde2f7003b51b7b52e5e24ff05\",\"git_blob\":\"e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71\"},\"receipt\":{\"bytes\":346241,\"sha256\":\"14f5f5c10c3da0c71bb38d1a089b939227868ef942a25e70b9da44097398c9b4\",\"git_blob\":\"8aa02aa7c605bb7e93ff7a803638c3f54d1d0524\"},\"disposition\":\"CONSUMED_ORIGINAL_COMPILE_OUT_OF_MEMORY_EMPTY_STDOUT_NO_OBJECT_NO_RETRY\",\"elapsed_seconds\":324.77356,\"measured_site\":null,\"structural_split_delta\":{\"bytes\":172038,\"sha256\":\"40a4c08ac893c96be58837df9e3b226d7560d52b1a128ce080949e4ceb6c9a5a\",\"git_blob\":\"57ccc42c3831d34cae748612eb56ec05ab24c58f\"},\"mathematical_body_changes\":0},\"type_checks\":[],\"imported_type_bindings\":[{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_0\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_0\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_1\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_1\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_1\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_1\"}],\"imported_driver\":{\"bytes\":962,\"sha256\":\"820a1d7ca59c353fd95c56c84cf409edef99c59ae2211803079ed78224b42590\",\"git_blob\":\"eadcf12473e266846d7a7c7d0f5ff4dc6320d10c\"},\"diagnostic_directives\":[\"#check block_left_2_0_0_checked\",\"#check block_left_2_0_1_checked\",\"#check block_left_2_0_2_checked\",\"#check block_left_2_0_3_checked\",\"#check block_left_2_0_4_checked\",\"#check block_left_2_0_5_checked\",\"#check block_left_2_0_6_checked\",\"#check suffix_left_2_0\",\"#check block_right_2_0_0_checked\",\"#check block_right_2_0_1_checked\",\"#check block_right_2_0_2_checked\",\"#check block_right_2_0_3_checked\",\"#check block_right_2_0_4_checked\",\"#check block_right_2_0_5_checked\",\"#check block_right_2_0_6_checked\",\"#check suffix_right_2_0\",\"#check block_left_2_1_0_checked\",\"#check block_left_2_1_1_checked\",\"#check block_left_2_1_2_checked\",\"#check block_left_2_1_3_checked\",\"#check block_left_2_1_4_checked\",\"#check block_left_2_1_5_checked\",\"#check block_left_2_1_6_checked\",\"#check suffix_left_2_1\",\"#check block_right_2_1_0_checked\",\"#check block_right_2_1_1_checked\",\"#check block_right_2_1_2_checked\",\"#check block_right_2_1_3_checked\",\"#check block_right_2_1_4_checked\",\"#check block_right_2_1_5_checked\",\"#check block_right_2_1_6_checked\",\"#check suffix_right_2_1\"],\"diagnostic_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_0_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_0_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_1_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_1_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_1\"],\"entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\"},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationPart06\"],\"audits\":[],\"imported_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"predecessor\":{\"source\":{\"bytes\":260702,\"sha256\":\"6b1ae50385e644097ab24b6573ffa4fa75b412fde2f7003b51b7b52e5e24ff05\",\"git_blob\":\"e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71\"},\"receipt\":{\"bytes\":346241,\"sha256\":\"14f5f5c10c3da0c71bb38d1a089b939227868ef942a25e70b9da44097398c9b4\",\"git_blob\":\"8aa02aa7c605bb7e93ff7a803638c3f54d1d0524\"},\"disposition\":\"CONSUMED_ORIGINAL_COMPILE_OUT_OF_MEMORY_EMPTY_STDOUT_NO_OBJECT_NO_RETRY\",\"elapsed_seconds\":324.77356,\"measured_site\":null,\"structural_split_delta\":{\"bytes\":172038,\"sha256\":\"40a4c08ac893c96be58837df9e3b226d7560d52b1a128ce080949e4ceb6c9a5a\",\"git_blob\":\"57ccc42c3831d34cae748612eb56ec05ab24c58f\"},\"mathematical_body_changes\":0},\"type_checks\":[],\"imported_type_bindings\":[{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_2\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_2\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_2\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_2\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_3\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_3\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_3\",\"complete_type\":\":\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3\",\"command\":\"example :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_3\"}],\"imported_driver\":{\"bytes\":962,\"sha256\":\"3d55763a3d765c352593afa039b40ae69cfa2f2f76865e6bea8e3bf91dd463d6\",\"git_blob\":\"0a7fc27ea47e08480ff2f86e0b4fa1df8422deb3\"},\"diagnostic_directives\":[\"#check block_left_2_2_0_checked\",\"#check block_left_2_2_1_checked\",\"#check block_left_2_2_2_checked\",\"#check block_left_2_2_3_checked\",\"#check block_left_2_2_4_checked\",\"#check block_left_2_2_5_checked\",\"#check block_left_2_2_6_checked\",\"#check suffix_left_2_2\",\"#check block_right_2_2_0_checked\",\"#check block_right_2_2_1_checked\",\"#check block_right_2_2_2_checked\",\"#check block_right_2_2_3_checked\",\"#check block_right_2_2_4_checked\",\"#check block_right_2_2_5_checked\",\"#check block_right_2_2_6_checked\",\"#check suffix_right_2_2\",\"#check block_left_2_3_0_checked\",\"#check block_left_2_3_1_checked\",\"#check block_left_2_3_2_checked\",\"#check block_left_2_3_3_checked\",\"#check block_left_2_3_4_checked\",\"#check block_left_2_3_5_checked\",\"#check block_left_2_3_6_checked\",\"#check suffix_left_2_3\",\"#check block_right_2_3_0_checked\",\"#check block_right_2_3_1_checked\",\"#check block_right_2_3_2_checked\",\"#check block_right_2_3_3_checked\",\"#check block_right_2_3_4_checked\",\"#check block_right_2_3_5_checked\",\"#check block_right_2_3_6_checked\",\"#check suffix_right_2_3\"],\"diagnostic_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_2_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_2_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_left_2_3_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_3\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_0_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_1_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_2_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_3_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_4_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_5_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.block_right_2_3_6_checked\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_3\"],\"entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\"},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservation\",\"source\":{\"bytes\":39662,\"sha256\":\"bffaa6f4fb053a815f71275cad402b261afdb7606ef4747773fad0f1d3764003\",\"git_blob\":\"1550b8023a09f7e263d906aa4a955ab6b0ed8a6c\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationPart07\"],\"audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"],\"imported_audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact reviewed finite prebadge Observation theorem and its nine original endpoints; no literal196 ancestry or all-time safety claim.\",\"predecessor\":{\"source\":{\"bytes\":260702,\"sha256\":\"6b1ae50385e644097ab24b6573ffa4fa75b412fde2f7003b51b7b52e5e24ff05\",\"git_blob\":\"e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71\"},\"receipt\":{\"bytes\":346241,\"sha256\":\"14f5f5c10c3da0c71bb38d1a089b939227868ef942a25e70b9da44097398c9b4\",\"git_blob\":\"8aa02aa7c605bb7e93ff7a803638c3f54d1d0524\"},\"disposition\":\"CONSUMED_ORIGINAL_COMPILE_OUT_OF_MEMORY_EMPTY_STDOUT_NO_OBJECT_NO_RETRY\",\"elapsed_seconds\":324.77356,\"measured_site\":null,\"structural_split_delta\":{\"bytes\":172038,\"sha256\":\"40a4c08ac893c96be58837df9e3b226d7560d52b1a128ce080949e4ceb6c9a5a\",\"git_blob\":\"57ccc42c3831d34cae748612eb56ec05ab24c58f\"},\"mathematical_body_changes\":0},\"type_checks\":[],\"imported_type_bindings\":[{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_0\",\"complete_type\":\": prefixGroups_0.all (suffixAgrees 0) = true\",\"command\":\"example : prefixGroups_0.all (suffixAgrees 0) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_0\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_1\",\"complete_type\":\": prefixGroups_1.all (suffixAgrees 1) = true\",\"command\":\"example : prefixGroups_1.all (suffixAgrees 1) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_1\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_2\",\"complete_type\":\": prefixGroups_2.all (suffixAgrees 2) = true\",\"command\":\"example : prefixGroups_2.all (suffixAgrees 2) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_2\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"complete_type\":\"(k : Nat) (hk : k ≤ 2)\\n    (v : CausalView) (hv : CausalViewBound k v) (z : CausalView) :\\n    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z\",\"command\":\"example (k : Nat) (hk : k ≤ 2)\\n    (v : CausalView) (hv : CausalViewBound k v) (z : CausalView) :\\n    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal k hk v hv z\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableD\",\"complete_type\":\": Array (Array Nat)\",\"command\":\"example : Array (Array Nat) :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableD\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableH\",\"complete_type\":\": Array (Array Nat)\",\"command\":\"example : Array (Array Nat) :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableH\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawStep\",\"complete_type\":\"(table : Array (Array Nat)) (q a : Nat) : Nat\",\"command\":\"example (table : Array (Array Nat)) (q a : Nat) : Nat :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawStep table q a\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawRun\",\"complete_type\":\"(table : Array (Array Nat)) : Nat → List Nat → Nat\",\"command\":\"example (table : Array (Array Nat)) : Nat → List Nat → Nat :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawRun table\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawMap\",\"complete_type\":\"(table : Array (Array Nat)) (xs : List Nat) : List Nat\",\"command\":\"example (table : Array (Array Nat)) (xs : List Nat) : List Nat :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawMap table xs\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"complete_type\":\": rawMap rawTableD leftCodes = rawMap rawTableD rightCodes\",\"command\":\"example : rawMap rawTableD leftCodes = rawMap rawTableD rightCodes :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"complete_type\":\": rawMap rawTableH leftCodes = rawMap rawTableH rightCodes\",\"command\":\"example : rawMap rawTableH leftCodes = rawMap rawTableH rightCodes :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"complete_type\":\":\\n    rawRun rawTableD 1 (leftCodes ++ [44]) = 23 ∧\\n    rawRun rawTableD 1 (rightCodes ++ [44]) = 23 ∧\\n    rawRun rawTableH 1 (leftCodes ++ [44]) = 4 ∧\\n    rawRun rawTableH 1 (rightCodes ++ [44]) = 4\",\"command\":\"example :\\n    rawRun rawTableD 1 (leftCodes ++ [44]) = 23 ∧\\n    rawRun rawTableD 1 (rightCodes ++ [44]) = 23 ∧\\n    rawRun rawTableH 1 (leftCodes ++ [44]) = 4 ∧\\n    rawRun rawTableH 1 (rightCodes ++ [44]) = 4 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.CurrentObserverEquivalent\",\"complete_type\":\"(xs ys : List Nat) (badgeX badgeY : Nat) : Prop\",\"command\":\"example (xs ys : List Nat) (badgeX badgeY : Nat) : Prop :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.CurrentObserverEquivalent xs ys badgeX badgeY\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"complete_type\":\":\\n    CurrentObserverEquivalent leftCodes rightCodes 44 44\",\"command\":\"example :\\n    CurrentObserverEquivalent leftCodes rightCodes 44 44 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"complete_type\":\":\\n    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5])\",\"command\":\"example :\\n    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.HasSameTwoLowScans\",\"complete_type\":\"(ps : List State) : Prop\",\"command\":\"example (ps : List State) : Prop :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.HasSameTwoLowScans ps\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"complete_type\":\": HasSameTwoLowScans rightPorts\",\"command\":\"example : HasSameTwoLowScans rightPorts :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"complete_type\":\": ¬ HasSameTwoLowScans leftPorts\",\"command\":\"example : ¬ HasSameTwoLowScans leftPorts :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\"},{\"qualified_name\":\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\",\"complete_type\":\":\\n    CurrentObserverEquivalent leftCodes rightCodes 44 44 ∧\\n    (∃ ini ps, initStack ini ∧ Column ini 7 ps 9 ∧\\n      Scan (.center (some 18)) ps (.pair 2) leftPorts) ∧\\n    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) ∧\\n    CausalTrace 2 rightPorts (.full [] none) (.truncated [9,5]) ∧\\n    ¬ HasSameTwoLowScans leftPorts ∧ HasSameTwoLowScans rightPorts\",\"command\":\"example :\\n    CurrentObserverEquivalent leftCodes rightCodes 44 44 ∧\\n    (∃ ini ps, initStack ini ∧ Column ini 7 ps 9 ∧\\n      Scan (.center (some 18)) ps (.pair 2) leftPorts) ∧\\n    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) ∧\\n    CausalTrace 2 rightPorts (.full [] none) (.truncated [9,5]) ∧\\n    ¬ HasSameTwoLowScans leftPorts ∧ HasSameTwoLowScans rightPorts :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"}],\"imported_driver\":{\"bytes\":4270,\"sha256\":\"bd25c09d8adbc005037b5a4f1bff6e5b02f0218abc2846ee52dae2e557cdf855\",\"git_blob\":\"2c2e22a666a7f171f9836942130ee41c6dc79147\"},\"diagnostic_directives\":[\"#check suffix_agreement_0\",\"#check suffix_agreement_1\",\"#check suffix_agreement_2\",\"#check complete_causal_relations_equal\",\"#check raw_D_transform_equal\",\"#check raw_H_transform_equal\",\"#check proper_terminal_badge\",\"#check current_observer_equal\",\"#check left_input_depth_two\",\"#check right_has_same_two_low_scans\",\"#check left_lacks_same_two_low_scans\",\"#check current_observer_loses_same_successor_correlation\"],\"diagnostic_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"],\"entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\"}]")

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

CORE_PROVIDER_SPEC = json.loads(r'''{
  "module": "P196.VerticalStack.LiteralCore",
  "source": {
    "bytes": 9245,
    "sha256": "7ed1965d572fc540ac9fe744971aeef7ace8a9f8a7de4167eb42452c64f8ae63",
    "git_blob": "6c50ae21375785baf7a50bb111901d632795f878"
  },
  "object": {
    "bytes": 657472,
    "sha256": "611b613905173bf9508e562bee86fa6dc8c18795abd403c60a3c7d519a0c7701",
    "git_blob": "edef351bc86d66d9b128b886d93e5b17212686c1"
  },
  "imports": [
    "P196.Agent107FoldedTransducer.Agent107TransducerOutput"
  ],
  "transport": {
    "kind": "RAW_GIT",
    "payload": {
      "bytes": 657472,
      "sha256": "611b613905173bf9508e562bee86fa6dc8c18795abd403c60a3c7d519a0c7701",
      "git_blob": "edef351bc86d66d9b128b886d93e5b17212686c1"
    }
  },
  "qualification": {
    "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
    "original_receipt": {
      "bytes": 85332,
      "sha256": "60677f400ed33f066b6d9e03602484700a62e54a08f6d3fa76aac893af97c02b",
      "git_blob": "505b943251cd4f54bb92c8e8ce1c7e9d9ddd0f10"
    },
    "Root_adoption": {
      "bytes": 5685,
      "sha256": "dc411cdf924cc8260f3858dd58bd359ad389fa0287f08a4d4322bd502d25a249",
      "git_blob": "9fe2726c0ea8ca1f12b7c9f4d5fb1e9d1df274f0"
    },
    "physical_readback": {
      "bytes": 907756,
      "sha256": "5969989c9c4adc066070fd05a82e32ad30816e553f8ac9e25d1cd540680f3bb6",
      "git_blob": "69469a2d04aaf0ebca09a0a3a248e66ab4ce785f"
    },
    "compiler_invocations_in_current_context": 0,
    "checker_replays_in_current_context": 0,
    "transport_receipt": {
      "bytes": 4792,
      "sha256": "7ab07f1b82fb7d9cb7360bae73ffb715636dc514f988921a5703c4bb290e8c8c",
      "git_blob": "b78e06e4a50f587297fad800facfa22afe907b9e"
    },
    "root_reconstruction": {
      "bytes": 7823,
      "sha256": "2cdaf6aa3e7b74f59b6d25fa813fdfdad8c2abe7c63a36e5701ceaf50a202761",
      "git_blob": "75d265c5400185a8a2625a8bdf9f08b45b14a05e"
    }
  }
}''')
CORE_EVIDENCE_PINS = json.loads(r'''{
  "original_receipt": {
    "bytes": 85332,
    "sha256": "60677f400ed33f066b6d9e03602484700a62e54a08f6d3fa76aac893af97c02b",
    "git_blob": "505b943251cd4f54bb92c8e8ce1c7e9d9ddd0f10"
  },
  "Root_adoption": {
    "bytes": 5685,
    "sha256": "dc411cdf924cc8260f3858dd58bd359ad389fa0287f08a4d4322bd502d25a249",
    "git_blob": "9fe2726c0ea8ca1f12b7c9f4d5fb1e9d1df274f0"
  },
  "original_provider_catalog": {
    "bytes": 153014,
    "sha256": "a705283050cd5c347cf533d24d68b2379c6956276a864cea01e0259895f19c3b",
    "git_blob": "b72969ec5fe9e937c337d83b5950ef6776ccb18d"
  }
}''')
CORE_PHYSICAL_PINS = json.loads(r'''{
  "transport": {
    "bytes": 4792,
    "sha256": "7ab07f1b82fb7d9cb7360bae73ffb715636dc514f988921a5703c4bb290e8c8c",
    "git_blob": "b78e06e4a50f587297fad800facfa22afe907b9e"
  },
  "reconstruction": {
    "bytes": 7823,
    "sha256": "2cdaf6aa3e7b74f59b6d25fa813fdfdad8c2abe7c63a36e5701ceaf50a202761",
    "git_blob": "75d265c5400185a8a2625a8bdf9f08b45b14a05e"
  },
  "physical_readback": {
    "bytes": 907756,
    "sha256": "5969989c9c4adc066070fd05a82e32ad30816e553f8ac9e25d1cd540680f3bb6",
    "git_blob": "69469a2d04aaf0ebca09a0a3a248e66ab4ce785f"
  }
}''')
SUPPORT_PROVIDER_SPEC = json.loads(r'''{
  "module": "P196.VerticalStack.PrebadgeCausalSupport",
  "source": {
    "bytes": 46599,
    "sha256": "ed4be1f7cc3a016663799b0b387b5d6335fca637b0262fec5ace6dcd632e536b",
    "git_blob": "fd1088211e103ef6515b33f4a6dbf776a8517bca"
  },
  "object": {
    "bytes": 2203464,
    "sha256": "3dabddca7afaf9454fc5c2bcefacea20484e94f65a5280e713064f35018d3dee",
    "git_blob": "b85f91baf857030619c991c027aeb348a5ca1fa4"
  },
  "imports": [
    "P196.VerticalStack.LiteralCore",
    "P196.Drafts.Agent1Agent104MonitorVerification.Agent107DFA"
  ],
  "transport": {
    "kind": "BOUNDED_ZLIB_GIT",
    "descriptor": {
      "bytes": 1055,
      "sha256": "f620454a3483439a29ca5beeb174c62f60b03cffcf115651a2fa2e13e84475a2",
      "git_blob": "9f8fdc7f7da5e442f2b08c944c003e2827bf456e"
    },
    "payload": {
      "bytes": 744989,
      "git_blob": "0cd7664a7e9a12259f9df386ffc9a1870d8d5d16",
      "sha256": "e665d7ef1a3abb7374448a2993521784adc43c54fe97c5eee2f4928fe6d80d85"
    },
    "maximum_decoded_bytes": 2203465
  },
  "qualification": {
    "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
    "original_receipt": {
      "bytes": 88280,
      "sha256": "05068d99ae780daa05ea6204527ce4d806e4907f2dc9d335cff2c5843eb04ae8",
      "git_blob": "1dc9be76db925b98df84f6e7b83679bb51245798"
    },
    "Root_adoption": {
      "bytes": 10557,
      "sha256": "a55109c12852849117c46d375e4a8832a2f6cf609676bd00123b00ba508831e1",
      "git_blob": "bf0cfd104e2c5cd3017bafffcf0fed7d2f79b616"
    },
    "physical_readback": {
      "bytes": 1029039,
      "sha256": "5d10e6b9fa70aebce2f10a8ee84694530ba95ba45653203c57d0b700f1ccdbb4",
      "git_blob": "23f897fe6bae93f6f9691ee374f11e77f1c498bc"
    },
    "compiler_invocations_in_current_context": 0,
    "checker_replays_in_current_context": 0,
    "transport_receipt": {
      "bytes": 5431,
      "sha256": "b47aeec0714542bf7963aebb6ba3a6f52427a58d0254fc9bc4cdeaa9e7bcfc72",
      "git_blob": "7ef70ea069064acd185c6f392de6b1b98f22afd4"
    },
    "root_reconstruction": {
      "bytes": 9209,
      "sha256": "f764ee3b06d8f640db0ec10926443549b085a398367172903d256cdb956c598b",
      "git_blob": "a15be3657f564bfff0a5cbc53b4202eee171e585"
    }
  }
}''')
SUPPORT_EVIDENCE_PINS = json.loads(r'''{
  "original_receipt": {
    "bytes": 88280,
    "sha256": "05068d99ae780daa05ea6204527ce4d806e4907f2dc9d335cff2c5843eb04ae8",
    "git_blob": "1dc9be76db925b98df84f6e7b83679bb51245798"
  },
  "Root_adoption": {
    "bytes": 10557,
    "sha256": "a55109c12852849117c46d375e4a8832a2f6cf609676bd00123b00ba508831e1",
    "git_blob": "bf0cfd104e2c5cd3017bafffcf0fed7d2f79b616"
  },
  "original_provider_catalog": {
    "bytes": 428674,
    "sha256": "0a2d20131864ab76908d16e31f3fbab78e3e315f93733405da9e32169cdc0ef1",
    "git_blob": "9dc3af9167a86007106a5340923ddf36301030b5"
  },
  "original_actual_authority": {
    "bytes": 153189,
    "sha256": "0172b0770ae0d67d9e298675f80c1578e466caf8baa76b4f202b82110c1acce8",
    "git_blob": "945aac3a38da114d0caf5089886f3d2ffc42d6a3"
  }
}''')
SUPPORT_PHYSICAL_PINS = json.loads(r'''{
  "transport": {
    "bytes": 5431,
    "sha256": "b47aeec0714542bf7963aebb6ba3a6f52427a58d0254fc9bc4cdeaa9e7bcfc72",
    "git_blob": "7ef70ea069064acd185c6f392de6b1b98f22afd4"
  },
  "reconstruction": {
    "bytes": 9209,
    "sha256": "f764ee3b06d8f640db0ec10926443549b085a398367172903d256cdb956c598b",
    "git_blob": "a15be3657f564bfff0a5cbc53b4202eee171e585"
  },
  "physical_readback": {
    "bytes": 1029039,
    "sha256": "5d10e6b9fa70aebce2f10a8ee84694530ba95ba45653203c57d0b700f1ccdbb4",
    "git_blob": "23f897fe6bae93f6f9691ee374f11e77f1c498bc"
  },
  "descriptor": {
    "bytes": 1055,
    "sha256": "f620454a3483439a29ca5beeb174c62f60b03cffcf115651a2fa2e13e84475a2",
    "git_blob": "9f8fdc7f7da5e442f2b08c944c003e2827bf456e"
  }
}''')
GEOMETRY_PROVIDER_SPEC = json.loads(r'''{
  "module": "P196.VerticalStack.PrebadgeFixedGeometry",
  "source": {
    "bytes": 53211,
    "sha256": "215b87ac3636a30c939627feda6dbecc1549f9386cbfdb8f68052edb06b438b3",
    "git_blob": "4cb534806f1a87b85b8fdaadb65d73cf547875f7"
  },
  "object": {
    "bytes": 738016,
    "sha256": "aadb92b9d8960034ad1c451b2c6226800afa51bcb1375211a69609510e03ee2b",
    "git_blob": "5b78695071c8f72598f48129b5727e82a0891541"
  },
  "imports": [
    "P196.VerticalStack.PrebadgeCausalSupport"
  ],
  "transport": {
    "kind": "RAW_GIT",
    "payload": {
      "bytes": 738016,
      "sha256": "aadb92b9d8960034ad1c451b2c6226800afa51bcb1375211a69609510e03ee2b",
      "git_blob": "5b78695071c8f72598f48129b5727e82a0891541"
    }
  },
  "qualification": {
    "status": "EXACT_ORIGINAL_GEOMETRY_FULL_PASS_OBJECT_COPY",
    "original_receipt": {
      "bytes": 91390,
      "sha256": "a1ffa0903f5e1cdf7ae1050a13de653e1196723b56006396316d5248acc4f0a8",
      "git_blob": "c1381ae9080886540ae19f9624d63d970426602b"
    },
    "Root_adoption": {
      "bytes": 5406,
      "sha256": "f0b0328e5f642bc35e84d8b46066603cab7af4354a3d42b95708ef56245c4505",
      "git_blob": "f178deaae24ef0dff72b0b8376eaf078f9c8a099"
    },
    "original_actual_authority": {
      "bytes": 166022,
      "sha256": "3501388873818055972abf86fdb8b088628baaa0e38a3bbed1037e9a0367eef1",
      "git_blob": "ef5448a5455f92202d8666506e7b94e53362b0a3"
    },
    "transport_receipt": {
      "bytes": 4853,
      "sha256": "d9f0acca7f4713902f5c5eb22f41ec7a0478e15df9c80d2ea7756a569565692d",
      "git_blob": "7e61529908e9da7f1e9ba98e65ea2dbb06e47d08"
    },
    "root_reconstruction": {
      "bytes": 8627,
      "sha256": "9f31e4c189491c9d873c2b5a8ff096b779456f8f8fcc514dec27798c72e3286b",
      "git_blob": "d84c84fddf78d0fcaa257b8c4b780a9a2cd2a226"
    },
    "physical_readback": {
      "bytes": 1019216,
      "sha256": "1254962382434b674622303f9303cf7f9b8f2733466e41a3565649faf3548b77",
      "git_blob": "71d8dd195b1310438ef2ceaae1e56d0c43c076ce"
    },
    "original_native_invocations": 1,
    "current_source_compiler_invocations": 0,
    "current_checker_invocations": 0,
    "no_compile": true,
    "no_replay": true
  }
}''')
GEOMETRY_EVIDENCE_PINS = json.loads(r'''{
  "original_receipt": {
    "bytes": 91390,
    "sha256": "a1ffa0903f5e1cdf7ae1050a13de653e1196723b56006396316d5248acc4f0a8",
    "git_blob": "c1381ae9080886540ae19f9624d63d970426602b"
  },
  "Root_adoption": {
    "bytes": 5406,
    "sha256": "f0b0328e5f642bc35e84d8b46066603cab7af4354a3d42b95708ef56245c4505",
    "git_blob": "f178deaae24ef0dff72b0b8376eaf078f9c8a099"
  },
  "original_manifest": {
    "bytes": 94032,
    "sha256": "d3f31f84b45600eac67bea430b17e35e1ae5a4986ca14b5e6e7d399deffb2389",
    "git_blob": "7d3518859cbca184f427c2c80f5c4cbb84a8d006"
  },
  "original_provider_catalog": {
    "bytes": 1199333,
    "sha256": "462b49a283b5bf19fe0dd5856ca86668aade569479ed647d435281e85b5ef3f7",
    "git_blob": "2b1a84f31e80d3b6bf1ea8e1bc0f3b342e61464f"
  },
  "original_source_catalog": {
    "bytes": 350527,
    "sha256": "a2a85ffe68c8d5bf80fc9247d65a4d7c70526be87c14bc23649e441eaa9da568",
    "git_blob": "7fecf2c7c202ae8f09633c259e9966b7554aa1a1"
  },
  "original_actual_authority": {
    "bytes": 166022,
    "sha256": "3501388873818055972abf86fdb8b088628baaa0e38a3bbed1037e9a0367eef1",
    "git_blob": "ef5448a5455f92202d8666506e7b94e53362b0a3"
  }
}''')
GEOMETRY_PHYSICAL_PINS = json.loads(r'''{
  "transport": {
    "bytes": 4853,
    "sha256": "d9f0acca7f4713902f5c5eb22f41ec7a0478e15df9c80d2ea7756a569565692d",
    "git_blob": "7e61529908e9da7f1e9ba98e65ea2dbb06e47d08"
  },
  "reconstruction": {
    "bytes": 8627,
    "sha256": "9f31e4c189491c9d873c2b5a8ff096b779456f8f8fcc514dec27798c72e3286b",
    "git_blob": "d84c84fddf78d0fcaa257b8c4b780a9a2cd2a226"
  },
  "physical_readback": {
    "bytes": 1019216,
    "sha256": "1254962382434b674622303f9303cf7f9b8f2733466e41a3565649faf3548b77",
    "git_blob": "71d8dd195b1310438ef2ceaae1e56d0c43c076ce"
  }
}''')

CACHE_PROVIDER_SPECS = json.loads("[{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationCacheTerminal\",\"source\":{\"bytes\":41758,\"sha256\":\"b427c7d2093a83df67351f217b53b12adec465d3316d80b92beb75d2d9873caa\",\"git_blob\":\"36a6d71bc5b83742319422d6bd15477a94f296ff\"},\"object\":{\"bytes\":1903640,\"sha256\":\"255d7a6581f2e497b407bfe4b9de0517b100e95418cc3d6f633aeac1eb97943c\",\"git_blob\":\"eec865ee6618cc2a44096c01385e08d77f28b07d\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationPart02\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1070,\"sha256\":\"4c84d73b4f526af0c30d238639f804d360be4015db30e5f6c237d589caa661b5\",\"git_blob\":\"c887c8bc72435cb6a5d6b9f6004cd5a95c474313\"},\"payload\":{\"bytes\":495097,\"git_blob\":\"461767b86a5035bc3d90c95bb76fa4403241a249\",\"sha256\":\"39994312f55070b1fa99905093cef95f1e0aed3c518aa6d00efad52fc2d2d972\"},\"maximum_decoded_bytes\":1903641},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"original_receipt\":{\"bytes\":90656,\"sha256\":\"cb516d1f37d00d38e6bc8470bb68fd4cbf49cbcfe293a52c861478c0105d9293\",\"git_blob\":\"d21b6d01a553b097ea315ac6e437cbadc44b3249\"},\"Root_adoption\":{\"bytes\":9100,\"sha256\":\"455b5cf9edb18adca273ba7b597208ded5b4c8b433220a7da7ec7cbb1ba001c2\",\"git_blob\":\"a15f790582efc8d7cc28cd7f91b4d05da3fc9b85\"},\"original_actual_authority\":{\"bytes\":545609,\"sha256\":\"2893f546fd9cc08de5a663af33631037526fab162fab8544efeb4a2834963d9a\",\"git_blob\":\"1200451c2521eef509859c8c4d6b70e1c8c7625b\"},\"original_entry_kind\":\"FRESH_ORIGINAL\",\"full_imported_type_count\":73,\"inline_axiom_report_count\":0,\"imported_axiom_report_count\":0,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0,\"transport_receipt\":{\"bytes\":5490,\"sha256\":\"8a0c5140976128865aae8084389ea86fb0a9bec7804fedafc335ab143f366756\",\"git_blob\":\"2b40c133b5e41f479bcc26bb9afc444375868fea\"},\"root_reconstruction\":{\"bytes\":6793,\"sha256\":\"8254f3236c9c99290e8a5f2d4a8d9eb1a72a4a683988907d008a85088d080303\",\"git_blob\":\"f55a5113cf67827116ffadaf146ba5c242310580\"},\"physical_readback\":{\"bytes\":2401,\"sha256\":\"b3867ade9038b3d5d01042467877554c1d0932a060a80e3aaecf5949e83647f9\",\"git_blob\":\"053e4eb1e2b5408f2ca6926195aad65788f85dad\"}}},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationCacheMiddle\",\"source\":{\"bytes\":71560,\"sha256\":\"a0b8d05b8b0522539785bfea62127feb363ccf93490325972db9c369930a4234\",\"git_blob\":\"b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6\"},\"object\":{\"bytes\":2827088,\"sha256\":\"9052a840508c99238176a37556cc4086abfcd4f710cb2f0f35300b264560ab37\",\"git_blob\":\"9cf848ff16231eff93f6fa2bf622dd6e7a28214e\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationCacheTerminal\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1069,\"sha256\":\"a8806599535d94178258582daceeae39eb15874db2dadd35d3bbbe64b96a395c\",\"git_blob\":\"0eaafcb1a5f797abf4c53a236952a1880a2c29fc\"},\"payload\":{\"bytes\":737469,\"git_blob\":\"be19f4c6d6226739a8071f86cdc49809cfb3b785\",\"sha256\":\"c4fa290f84f5dcfb96a44ef2622c70bc2f337c00f6db7ee894b81839d0f4c94d\"},\"maximum_decoded_bytes\":2827089},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"original_receipt\":{\"bytes\":147479,\"sha256\":\"677f97c96e422adaa46218e3772bfe91f4e400dae054df4d05f1b3000f58331f\",\"git_blob\":\"cc7698df410e71e4725a7998f4aa89f8ee1a5d6c\"},\"Root_adoption\":{\"bytes\":9100,\"sha256\":\"455b5cf9edb18adca273ba7b597208ded5b4c8b433220a7da7ec7cbb1ba001c2\",\"git_blob\":\"a15f790582efc8d7cc28cd7f91b4d05da3fc9b85\"},\"original_actual_authority\":{\"bytes\":545609,\"sha256\":\"2893f546fd9cc08de5a663af33631037526fab162fab8544efeb4a2834963d9a\",\"git_blob\":\"1200451c2521eef509859c8c4d6b70e1c8c7625b\"},\"original_entry_kind\":\"FRESH_ORIGINAL\",\"full_imported_type_count\":148,\"inline_axiom_report_count\":0,\"imported_axiom_report_count\":0,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0,\"transport_receipt\":{\"bytes\":5479,\"sha256\":\"7e854ded982c5d357ab0c62513439381eb828bc8c392ecd669f822e9bdb1853b\",\"git_blob\":\"e3ad984d1c3eea3e05afb018af24f57ace852680\"},\"root_reconstruction\":{\"bytes\":9208,\"sha256\":\"595929c878cb48c76f4f7037d098edb84c02ddffb8c29ce71684ad6228ee45b3\",\"git_blob\":\"d30f4c5a60602250034de5f0b6a388285cd830fc\"},\"physical_readback\":{\"bytes\":2398,\"sha256\":\"3f1d92bff7ae7ea315a552e8172c9d8bec48a61707ddbff2c0356fa5af06068e\",\"git_blob\":\"3e6a5bb9ca615dd8274ff45c0dafc6ad7b55e3f4\"}}},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationCacheStart\",\"source\":{\"bytes\":66308,\"sha256\":\"364c943600cad3bbda490db7b1feca7004fa2955e2fc5e50bf592f8413fc2355\",\"git_blob\":\"196942d7e5039321c1b00cdd3105b292d8b4b915\"},\"object\":{\"bytes\":1915080,\"sha256\":\"361b85ef8cecf91fb9ddfbaaa9d39ed4cf55798aa6f87d407ee4e401299c970b\",\"git_blob\":\"210b89b3445bdf458cac27bbafe006f8353873c0\"},\"imports\":[\"P196.VerticalStack.PrebadgeFixedObservationCacheMiddle\"],\"transport\":{\"kind\":\"BOUNDED_ZLIB_GIT\",\"descriptor\":{\"bytes\":1068,\"sha256\":\"143c7bfc7206d83155143cf6853bb462520c7b44c15191ba8b65bb8377b0355c\",\"git_blob\":\"b99db87562f70304f43c5c298ec830da6d912088\"},\"payload\":{\"bytes\":531077,\"git_blob\":\"76948099f05c15fe097348b80541bfdf13a12769\",\"sha256\":\"7ef3d46025ac885ac845b498fcba81cbeb8aa9c15ac24e656f655224f11be543\"},\"maximum_decoded_bytes\":1915081},\"qualification\":{\"kind\":\"ORIGINAL_FULL_PASS_EXACT_COPY\",\"original_receipt\":{\"bytes\":180493,\"sha256\":\"794975d594767b88664860b9509bb8456113e45f3048e8792ed7aada49797569\",\"git_blob\":\"302d938dc0145573690d0ab01dbbaa076d572f72\"},\"Root_adoption\":{\"bytes\":9100,\"sha256\":\"455b5cf9edb18adca273ba7b597208ded5b4c8b433220a7da7ec7cbb1ba001c2\",\"git_blob\":\"a15f790582efc8d7cc28cd7f91b4d05da3fc9b85\"},\"original_actual_authority\":{\"bytes\":545609,\"sha256\":\"2893f546fd9cc08de5a663af33631037526fab162fab8544efeb4a2834963d9a\",\"git_blob\":\"1200451c2521eef509859c8c4d6b70e1c8c7625b\"},\"original_entry_kind\":\"FRESH_ORIGINAL\",\"full_imported_type_count\":274,\"inline_axiom_report_count\":3,\"imported_axiom_report_count\":3,\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0,\"transport_receipt\":{\"bytes\":5484,\"sha256\":\"53707accb5b860a56388e9f2cd29e56e6bf2672d79fb2f63d6aaece24ad52201\",\"git_blob\":\"55814c20e5cdcba26a535b7710566b92ee81dd1d\"},\"root_reconstruction\":{\"bytes\":7116,\"sha256\":\"ae4ebcb81bf341642cb90f29d8392547c255fadb5b39f57f4c8bbea152f665b8\",\"git_blob\":\"c43c78a9d3d0ae4573946ec995cf53d8dcaf7206\"},\"physical_readback\":{\"bytes\":2396,\"sha256\":\"769a5344a77b0ecf921c024d9948bd3bf2de1bbd73128b7cfcd149221ae5a8a5\",\"git_blob\":\"5949132edf35ae5c9c6fa5623e9d5fc791c8ed72\"}}}]")
CACHE_EVIDENCE_PINS = json.loads("{\"original_manifest\":{\"bytes\":68718,\"sha256\":\"c5858355b950ce5784bda5e26dc09785813d3e595dc51e0e57c7aba34ad85d12\",\"git_blob\":\"8f8b65f11d70d47bc9e08718119e25d93ef98948\"},\"original_source_catalog\":{\"bytes\":796426,\"sha256\":\"6bdc10d7c4a64df3e70bb1a7f4ada726eb004feee0b65d9378ed766b8cf1558d\",\"git_blob\":\"618137f0f43dd429dafb9d9dbe371eec298b82e2\"},\"original_provider_catalog\":{\"bytes\":3382562,\"sha256\":\"7174dc28dd049960b379df9b934532c206994ce7e243ea55361be79d41bd1401\",\"git_blob\":\"88cf0cd55b66513448149a2b06a868aa919339bd\"},\"original_actual_authority\":{\"bytes\":545609,\"sha256\":\"2893f546fd9cc08de5a663af33631037526fab162fab8544efeb4a2834963d9a\",\"git_blob\":\"1200451c2521eef509859c8c4d6b70e1c8c7625b\"},\"original_summary\":{\"bytes\":108742,\"sha256\":\"6f2e3ead947a58e1a08bf751f3c99116398dbb324860d87ec3b7c039c1022435\",\"git_blob\":\"03fd1a384d2c667d485f11b319e05705608f678f\"},\"Root_adoption\":{\"bytes\":9100,\"sha256\":\"455b5cf9edb18adca273ba7b597208ded5b4c8b433220a7da7ec7cbb1ba001c2\",\"git_blob\":\"a15f790582efc8d7cc28cd7f91b4d05da3fc9b85\"},\"terminal_metadata\":{\"bytes\":29931,\"sha256\":\"a5014f8c1aa70e6e07bb4eda2da62734f8fa51fd671ab1a4b7a9e09284e3f24f\",\"git_blob\":\"14c6c31dee471ed3681af285efa98363c524c75e\"},\"cache_terminal_receipt\":{\"bytes\":90656,\"sha256\":\"cb516d1f37d00d38e6bc8470bb68fd4cbf49cbcfe293a52c861478c0105d9293\",\"git_blob\":\"d21b6d01a553b097ea315ac6e437cbadc44b3249\"},\"cache_middle_receipt\":{\"bytes\":147479,\"sha256\":\"677f97c96e422adaa46218e3772bfe91f4e400dae054df4d05f1b3000f58331f\",\"git_blob\":\"cc7698df410e71e4725a7998f4aa89f8ee1a5d6c\"},\"cache_start_receipt\":{\"bytes\":180493,\"sha256\":\"794975d594767b88664860b9509bb8456113e45f3048e8792ed7aada49797569\",\"git_blob\":\"302d938dc0145573690d0ab01dbbaa076d572f72\"}}")
CACHE_PHYSICAL_PINS = json.loads("[{\"transport\":{\"bytes\":5490,\"sha256\":\"8a0c5140976128865aae8084389ea86fb0a9bec7804fedafc335ab143f366756\",\"git_blob\":\"2b40c133b5e41f479bcc26bb9afc444375868fea\"},\"reconstruction\":{\"bytes\":6793,\"sha256\":\"8254f3236c9c99290e8a5f2d4a8d9eb1a72a4a683988907d008a85088d080303\",\"git_blob\":\"f55a5113cf67827116ffadaf146ba5c242310580\"},\"physical_readback\":{\"bytes\":2401,\"sha256\":\"b3867ade9038b3d5d01042467877554c1d0932a060a80e3aaecf5949e83647f9\",\"git_blob\":\"053e4eb1e2b5408f2ca6926195aad65788f85dad\"},\"descriptor\":{\"bytes\":1070,\"sha256\":\"4c84d73b4f526af0c30d238639f804d360be4015db30e5f6c237d589caa661b5\",\"git_blob\":\"c887c8bc72435cb6a5d6b9f6004cd5a95c474313\"}},{\"transport\":{\"bytes\":5479,\"sha256\":\"7e854ded982c5d357ab0c62513439381eb828bc8c392ecd669f822e9bdb1853b\",\"git_blob\":\"e3ad984d1c3eea3e05afb018af24f57ace852680\"},\"reconstruction\":{\"bytes\":9208,\"sha256\":\"595929c878cb48c76f4f7037d098edb84c02ddffb8c29ce71684ad6228ee45b3\",\"git_blob\":\"d30f4c5a60602250034de5f0b6a388285cd830fc\"},\"physical_readback\":{\"bytes\":2398,\"sha256\":\"3f1d92bff7ae7ea315a552e8172c9d8bec48a61707ddbff2c0356fa5af06068e\",\"git_blob\":\"3e6a5bb9ca615dd8274ff45c0dafc6ad7b55e3f4\"},\"descriptor\":{\"bytes\":1069,\"sha256\":\"a8806599535d94178258582daceeae39eb15874db2dadd35d3bbbe64b96a395c\",\"git_blob\":\"0eaafcb1a5f797abf4c53a236952a1880a2c29fc\"}},{\"transport\":{\"bytes\":5484,\"sha256\":\"53707accb5b860a56388e9f2cd29e56e6bf2672d79fb2f63d6aaece24ad52201\",\"git_blob\":\"55814c20e5cdcba26a535b7710566b92ee81dd1d\"},\"reconstruction\":{\"bytes\":7116,\"sha256\":\"ae4ebcb81bf341642cb90f29d8392547c255fadb5b39f57f4c8bbea152f665b8\",\"git_blob\":\"c43c78a9d3d0ae4573946ec995cf53d8dcaf7206\"},\"physical_readback\":{\"bytes\":2396,\"sha256\":\"769a5344a77b0ecf921c024d9948bd3bf2de1bbd73128b7cfcd149221ae5a8a5\",\"git_blob\":\"5949132edf35ae5c9c6fa5623e9d5fc791c8ed72\"},\"descriptor\":{\"bytes\":1068,\"sha256\":\"143c7bfc7206d83155143cf6853bb462520c7b44c15191ba8b65bb8377b0355c\",\"git_blob\":\"b99db87562f70304f43c5c298ec830da6d912088\"}}]")
CACHE_TRANSPORT_EXECUTIONS = json.loads("[{\"run\":53296817532,\"job\":165053421293,\"head\":\"ed6b1babfd6495703397c73f965209927e97a5b1\",\"controller\":{\"bytes\":20848,\"git_blob\":\"75cfa32d163556fe0de81e181f3e4474d789479c\",\"sha256\":\"37dd044980aee0fa0745d534ed7cbd032c466051d2453eebb633d9456309b09d\"},\"manifest\":{\"bytes\":3191,\"git_blob\":\"ea662288c4e402d4ac5d3a8e435e0609e52f2484\",\"sha256\":\"58136f9af625cd6064349b2e9ed1c2032bde5a743dc3ba61d80e56f92c19c147\"},\"chunk_count\":31,\"frames\":35,\"payload_commit\":\"758b94c5f31eb97ab18063bea922df3c4cf49d0d\",\"payload_path\":\"research/checkpoints/original196-prebadge-observation-cache-terminal-object-once-zlib-transport01/object/eec865ee6618cc2a44096c01385e08d77f28b07d.olean.zlib\"},{\"run\":53296839504,\"job\":165053488973,\"head\":\"fd95b1306ff680a47cbdeeda99eeaa760f8ac745\",\"controller\":{\"bytes\":20841,\"git_blob\":\"9016a9e2dc0a2606941ce92b42f2caa1609ebcba\",\"sha256\":\"3ec3d645c0f55338c7aa417673e7c6fd4d8b02da31081906ea476c6517eb63f9\"},\"manifest\":{\"bytes\":3182,\"git_blob\":\"74010903dcfcd108af76002188f51fbfbca333d7\",\"sha256\":\"ebf326b0945c37842e682956680e5a3a6ea35ab5e013269e99233b200ed93d1f\"},\"chunk_count\":46,\"frames\":50,\"payload_commit\":\"758b94c5f31eb97ab18063bea922df3c4cf49d0d\",\"payload_path\":\"research/checkpoints/original196-prebadge-observation-cache-middle-object-once-zlib-transport01/object/9cf848ff16231eff93f6fa2bf622dd6e7a28214e.olean.zlib\"},{\"run\":53296851554,\"job\":165053526508,\"head\":\"078f8169928af6249347919273e928ded6f609ce\",\"controller\":{\"bytes\":20837,\"git_blob\":\"0c5b0c412f681745b4a219ae9ed191718b81f634\",\"sha256\":\"b3f5170f56335df762037af488cf97c873f0c300e3868587ec042ac67dc4c487\"},\"manifest\":{\"bytes\":3177,\"git_blob\":\"854bfa8e10582115427674006936533f62c72a0e\",\"sha256\":\"89106209cdf6d9ef9d03b952df2e23ded8a3691d25ec703a075bee1e548cea5f\"},\"chunk_count\":33,\"frames\":37,\"payload_commit\":\"758b94c5f31eb97ab18063bea922df3c4cf49d0d\",\"payload_path\":\"research/checkpoints/original196-prebadge-observation-cache-start-object-once-zlib-transport01/object/210b89b3445bdf458cac27bbafe006f8353873c0.olean.zlib\"}]")
CACHE_COPY_VALIDATED = False
CACHE_PHYSICAL_VALIDATED = False
ZERO_ENTRY_POLICY_PIN = json.loads("{\"bytes\":72270,\"sha256\":\"6249a606612ebc271f5beb2d20435627ddebdc51424b2d4d3ee7827e3276c66f\",\"git_blob\":\"ea6fbd342afd5a3913fed446f8c259d9c4cc3a50\"}")
ZERO_ENTRY_POLICY = json.loads("{\"schema\":\"P196_OBSERVATION_STACK_REPAIR_FIVE_ZERO_ENTRY_POLICY_V1\",\"status\":\"PREPARED_EXACT_FIVE_ORIGINAL_ZERO_ENTRY_CONTINUATIONS\",\"original_run_id\":\"53289231420\",\"original_job_id\":165029610100,\"original_head\":\"c43b092c34bf1503655bd602b5e5d11b527b65b3\",\"original_workflow_id\":477720371,\"original_workflow_path\":\".github/workflows/original196-prebadge-observation-cache-and-remaining-nine-current11-artifact-only.yml\",\"original_job_name\":\"Original196 Observation cache and remaining nine current11 artifact-only\",\"original_owner_anchor\":8302706624,\"original_claim_marker\":\"ORIGINAL196_PREBADGE_OBSERVATION_CACHE_REMAINING_NINE_CURRENT11_HOSTED_RESERVED\",\"original_binding_schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"current_binding_schema\":\"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1\",\"current_admission_schema\":\"FFBA_ROOT_OBSERVATION_PART03_REPAIR_FIVE_CONTINUATIONS_CURRENT14_ADMISSIONS_V1\",\"continuation_entry_schema\":\"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1\",\"continuation_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"maximum_continuation_claims_per_source\":1,\"maximum_total_compiler_entries_per_source\":1,\"recursive_continuation\":false,\"old_run_retry\":false,\"old_global_file_overwrites\":0,\"global_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries\",\"continuation_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations\",\"per_native_guard_metadata_seconds\":60,\"original_probe_artifact\":18461814642,\"original_context_artifact\":18462636301,\"original_admission_accepted\":true,\"original_admission_failure\":null,\"original_admission_schema\":\"FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1\",\"original_admission_begin\":\"<!-- FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->\",\"original_admission_end\":\"<!-- /FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->\",\"pins\":{\"original_controller\":{\"bytes\":707835,\"sha256\":\"b9d01507b1f58b64b82de67e0311629e61e0b081fd5aee62a739cd76923e8b6f\",\"git_blob\":\"a74b8000fac852f1ce77b206cd01c01985bf2bae\"},\"original_manifest\":{\"bytes\":68718,\"sha256\":\"c5858355b950ce5784bda5e26dc09785813d3e595dc51e0e57c7aba34ad85d12\",\"git_blob\":\"8f8b65f11d70d47bc9e08718119e25d93ef98948\"},\"original_source_catalog\":{\"bytes\":796426,\"sha256\":\"6bdc10d7c4a64df3e70bb1a7f4ada726eb004feee0b65d9378ed766b8cf1558d\",\"git_blob\":\"618137f0f43dd429dafb9d9dbe371eec298b82e2\"},\"original_provider_catalog\":{\"bytes\":3382562,\"sha256\":\"7174dc28dd049960b379df9b934532c206994ce7e243ea55361be79d41bd1401\",\"git_blob\":\"88cf0cd55b66513448149a2b06a868aa919339bd\"},\"terminal_summary\":{\"bytes\":108742,\"sha256\":\"6f2e3ead947a58e1a08bf751f3c99116398dbb324860d87ec3b7c039c1022435\",\"git_blob\":\"03fd1a384d2c667d485f11b319e05705608f678f\"},\"adoption\":{\"bytes\":9100,\"sha256\":\"455b5cf9edb18adca273ba7b597208ded5b4c8b433220a7da7ec7cbb1ba001c2\",\"git_blob\":\"a15f790582efc8d7cc28cd7f91b4d05da3fc9b85\"},\"terminal_metadata\":{\"bytes\":29931,\"sha256\":\"a5014f8c1aa70e6e07bb4eda2da62734f8fa51fd671ab1a4b7a9e09284e3f24f\",\"git_blob\":\"14c6c31dee471ed3681af285efa98363c524c75e\"},\"original_actual_authority\":{\"bytes\":545609,\"sha256\":\"2893f546fd9cc08de5a663af33631037526fab162fab8544efeb4a2834963d9a\",\"git_blob\":\"1200451c2521eef509859c8c4d6b70e1c8c7625b\"},\"original_raw_admission_preservation\":{\"bytes\":16774,\"sha256\":\"e3ab44f8a693f7b6eba613c5c78dcd9d5abe1b70146e737179eb2f0c9d59036a\",\"git_blob\":\"5e3bb322f36363b7abac6b5ec7e4d948bb60d285\"},\"original_failed_parent_receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"parent_repair_delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"parent_repair_author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"parent_repair_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"original_creation_custody_5\":{\"bytes\":30052,\"sha256\":\"f468340e64300ef58b8cc5dd6a1a4dfe000f438870a16214fa7a972dfc91f363\",\"git_blob\":\"9585c17241dd25d3b1c22a431df4ce6b7db61b02\"},\"original_binding_5\":{\"bytes\":11173,\"sha256\":\"0a1fc0f522f1847a3b0e5c50e9a77d4ca016209abc47e892ded5b0719bafc7bf\",\"git_blob\":\"987e2f95110a2cc44a0b4d69607621771d9c22ee\"},\"original_creation_custody_6\":{\"bytes\":29872,\"sha256\":\"e9469d2810daf2947f35f500ecc099b86e751b926af383839eda57dffab1eae6\",\"git_blob\":\"4ce35adeddd0fdf8a37b5c24e58a2f06b39cab63\"},\"original_binding_6\":{\"bytes\":11088,\"sha256\":\"148a9ef146772bfc7398cdcbef2009d3056b26d256dec43059572676ef7d84eb\",\"git_blob\":\"3d908eaea96e396e04fbdcc456258295ff1f0e5b\"},\"original_creation_custody_7\":{\"bytes\":29872,\"sha256\":\"0c6ad4f9c493c302a64bd5962b997a997d7f94cf95f3248d97d59659bc4c5933\",\"git_blob\":\"aab9f7ec980503f933a2f2f32261b4a27447f8bc\"},\"original_binding_7\":{\"bytes\":11088,\"sha256\":\"adbd2fc5fc13c6bf11fd4b0b72a37791d7faccfc0aef258a18402530deb7047f\",\"git_blob\":\"8ed7f2793dd545a8557f43ae23c1725db26ef783\"},\"original_creation_custody_8\":{\"bytes\":29872,\"sha256\":\"7e71e304a68fa31e2c56832b3c77f4fe6a2752f5206b7fc2c4a01e2d8f8b510d\",\"git_blob\":\"642d9500fcfc046827bf3411a97003ee2203988c\"},\"original_binding_8\":{\"bytes\":11088,\"sha256\":\"02457f86e4e181595ccfb34f9b4452d0a78d1fbe099e441d04582c0bf164bdaa\",\"git_blob\":\"814160333acd08da6bf960b4eb388a31885c7a6d\"},\"original_creation_custody_9\":{\"bytes\":31482,\"sha256\":\"88207b8490a44457f4253e21208c91936e435ff5114b484ef5c8efbc1ce22130\",\"git_blob\":\"ddfbe4375912c47c46ffcac05dfbb68799e29852\"},\"original_binding_9\":{\"bytes\":11860,\"sha256\":\"bf9039a3ede2943ff7f42abf4ec6d240ee31ddb0038200e5220e33e10df1314a\",\"git_blob\":\"7bb54c8299306c4ab3fe8073abc6c2b9d770c396\"}},\"original_entry_invariant_functions\":{\"main\":{\"identity\":{\"bytes\":3677,\"sha256\":\"e96c2f0c11b36898a8de1aef1fe37de833a72f361fd63c5e9186f88db5c2b89b\",\"git_blob\":\"3a2bc2c9d5609a600dd54a90c14bf550cb448be6\"},\"text\":\"def main():\\n    global CONTROL_STAGE\\n    signal.signal(signal.SIGTERM, request_stop)\\n    signal.signal(signal.SIGINT, request_stop)\\n    final_carrier = None\\n    try:\\n        CONTROL_STAGE = \\\"READ_ONLY_PREFLIGHT\\\"\\n        preflight()\\n        CONTROL_STAGE = \\\"PINNED_RUNTIME_AND_OFFICIAL_CHECKER_SETUP\\\"\\n        lean, checker, env = setup_runtime()\\n        CONTROL_STAGE = \\\"OFFICIAL_ARTIFACT_RUNTIME_SETUP\\\"\\n        setup_uploader()\\n        CONTROL_STAGE = \\\"NONPROJECT_PRIVATE_AUDIT_PROBE\\\"\\n        audit_bridge_probe(lean, env)\\n        CONTROL_STAGE = \\\"EXACT_ELEVEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION\\\"\\n        hydrate_providers()\\n        CONTROL_STAGE = \\\"INITIAL_CONTEXT_METADATA_ARTIFACT\\\"\\n        preserve_initial_context()\\n        CONTROL_STAGE = \\\"WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS\\\"\\n        await_root_bindings()\\n        CONTROL_STAGE = \\\"ORIGINAL_NINE_FRESH_OBSERVATION_CACHE_AND_REMAINING_CHECK\\\"\\n        SUMMARY[\\\"status\\\"] = \\\"RUNNING_NEW_TOPOLOGICAL_SOURCES\\\"\\n        run_cohort(lean, checker, env)\\n    except Exception as exc:\\n        if ACTIVE_PROCESS is not None:\\n            request_stop(signal.SIGTERM, None)\\n            try:\\n                ACTIVE_PROCESS.wait(timeout=30)\\n            except subprocess.TimeoutExpired:\\n                pass\\n        SUMMARY[\\\"status\\\"] = \\\"INCOMPLETE\\\"\\n        SUMMARY[\\\"exception\\\"] = public_exception(exc)\\n        SUMMARY[\\\"exception_stage\\\"] = CONTROL_STAGE\\n        print(\\\"FFBA_CONTROLLER_EXCEPTION \\\" + json.dumps({\\n            \\\"stage\\\": CONTROL_STAGE, \\\"exception\\\": SUMMARY[\\\"exception\\\"]}), flush=True)\\n        try:\\n            collect_incomplete_target(exc)\\n        except Exception as collection_error:\\n            SUMMARY[\\\"collection_error\\\"] = public_exception(collection_error)\\n        finish_unentered(\\\"UNENTERED_INFRASTRUCTURE_STOP\\\")\\n    finally:\\n        CONTROL_STAGE = \\\"FINAL_ORIGINAL_EVIDENCE\\\"\\n        write_json(\\\"summary.json\\\", current_summary())\\n        public_frame(\\\"cohort/summary-before-final-artifact.json\\\", (EVIDENCE / \\\"summary.json\\\").read_bytes())\\n        if UPLOADER is not None and NETWORK_BLOCKED is None:\\n            try:\\n                final_carrier = final_evidence_artifact()\\n            except Exception as preservation_error:\\n                SUMMARY[\\\"final_preservation_error\\\"] = public_exception(preservation_error)\\n                print(\\\"FFBA_FINAL_PRESERVATION_ERROR \\\" + json.dumps(\\n                    SUMMARY[\\\"final_preservation_error\\\"]), flush=True)\\n                write_json(\\\"final_preservation_error.json\\\", SUMMARY[\\\"final_preservation_error\\\"])\\n        elif NETWORK_BLOCKED is not None:\\n            SUMMARY[\\\"final_transport_status\\\"] = \\\"STOPPED_AFTER_OBSERVED_DENIAL_NO_RETRY\\\"\\n        else:\\n            SUMMARY[\\\"final_transport_status\\\"] = \\\"OFFICIAL_UPLOADER_NOT_INITIALIZED\\\"\\n        write_json(\\\"summary.json\\\", current_summary())\\n        public_frame(\\\"cohort/final-summary.json\\\", (EVIDENCE / \\\"summary.json\\\").read_bytes())\\n    print(\\\"FFBA_ORIGINAL_COHORT_OUTCOME \\\" + json.dumps({\\n        \\\"status\\\": SUMMARY[\\\"status\\\"], \\\"selected_sources\\\": list(TARGET_SOURCES),\\n        \\\"fully_checked_passes\\\": sum(r.get(\\\"verification_status\\\") == PASS for r in OUTCOMES.values()),\\n        \\\"artifact_verified_passes\\\": sum(r[\\\"status\\\"] == PASS for r in OUTCOMES.values()),\\n        \\\"unentered\\\": sum(r[\\\"status\\\"].startswith(\\\"UNENTERED\\\") for r in OUTCOMES.values()),\\n        \\\"rest_requests\\\": API_REQUESTS, \\\"repository_api_mutations\\\": 0,\\n        \\\"artifacts\\\": len(ARTIFACT_HISTORY), \\\"final_carrier\\\": final_carrier,\\n        \\\"prior_sources_excluded_from_this_cohort\\\": list(EXCLUDED_PRIOR_SOURCES),\\n        \\\"p196_impossibility_claims\\\": 0}), flush=True)\\n    return 0 if SUMMARY[\\\"status\\\"] == \\\"PASS\\\" and final_carrier is not None else 1\\n\\n\\n\"},\"run_cohort\":{\"identity\":{\"bytes\":797,\"sha256\":\"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866\",\"git_blob\":\"2015e9d3f24a379edb6ccc87081b0f9ec7931538\"},\"text\":\"def run_cohort(lean, checker, env):\\n    for index, target in enumerate(TARGETS, 1):\\n        if STOP_SIGNAL is not None:\\n            finish_unentered(\\\"UNENTERED_CANCELED\\\")\\n            break\\n        if time.time() >= ENTRY_CUTOFF or API_REQUESTS + 150 > 750:\\n            finish_unentered(\\\"UNENTERED_TIME_OR_TRANSPORT_BUDGET\\\")\\n            break\\n        blockers = [i for i in target[\\\"imports\\\"] if i.startswith(\\\"P196.\\\") and i not in PROVIDER_PINS]\\n        if blockers:\\n            record_unentered(index, target, \\\"UNENTERED_BLOCKED\\\", blockers)\\n            continue\\n        check_target(index, target, lean, checker, env)\\n    statuses = [OUTCOMES[t[\\\"module\\\"]][\\\"status\\\"] for t in TARGETS]\\n    SUMMARY[\\\"status\\\"] = \\\"PASS\\\" if all(s == PASS for s in statuses) else \\\"COMPLETE_WITH_REJECTIONS_OR_UNENTERED\\\"\\n\\n\\n\"},\"check_target\":{\"identity\":{\"bytes\":7741,\"sha256\":\"b3ec9618f6f578b59b3124babaea8379f668ba477821a1b367f774818cbf787f\",\"git_blob\":\"ccb5b9b141e5ee220b5766997167c88117b66a86\"},\"text\":\"def check_target(index, target, lean, checker, env):\\n    global CURRENT_RECORD, CURRENT_INDEX\\n    type_names = (target[\\\"full_imported_type_names\\\"]\\n                  if target[\\\"verification_scope\\\"] == \\\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\\\"\\n                  else target[\\\"imported_type_check_names\\\"])\\n    name = \\\"target\\\" + str(index).zfill(3)\\n    sp, op = module_path(target[\\\"module\\\"], \\\".lean\\\"), module_path(target[\\\"module\\\"], \\\".olean\\\")\\n    if sp.exists() or op.exists():\\n        raise RuntimeError(\\\"Target destination already exists\\\")\\n    assert_provider_integrity()\\n    live_claim()\\n    record = {\\\"schema\\\": \\\"FFBA_ROOT361_ORIGINAL_TARGET_V1\\\", \\\"module\\\": target[\\\"module\\\"],\\n              \\\"source\\\": target[\\\"source\\\"], \\\"exact_source_utf8\\\": target[\\\"source_utf8\\\"],\\n              \\\"verification_scope\\\": target[\\\"verification_scope\\\"], \\\"proof_claim\\\": target[\\\"proof_claim\\\"],\\n              \\\"expected_public_theorem_audits\\\": len(target[\\\"audits\\\"]),\\n              \\\"expected_imported_axiom_reports\\\": len(target[\\\"imported_audits\\\"]),\\n              \\\"expected_existing_api_type_checks\\\": type_names,\\n              \\\"canonical_new_mathematics_credit\\\": 0,\\n              \\\"source_catalog\\\": M[\\\"source_catalog\\\"], \\\"source_catalog_index\\\": index - 1,\\n              \\\"input_manifest\\\": ident(MANIFEST_PATH.read_bytes()), \\\"source_commit\\\": HEAD,\\n              \\\"original_catalog_sequence\\\": target[\\\"original_catalog_sequence\\\"],\\n              \\\"runtime_integrity_before\\\": assert_runtime_integrity(),\\n              \\\"record_path\\\": \\\"targets/\\\" + name + \\\".json\\\", \\\"imports\\\": target[\\\"imports\\\"],\\n              \\\"status\\\": \\\"UNENTERED\\\", \\\"stages\\\": {}, \\\"invocations\\\": 0,\\n              \\\"accepted_provider_compiles\\\": 0, \\\"accepted_provider_replays\\\": 0}\\n    CURRENT_RECORD, CURRENT_INDEX = record, index\\n    OUTCOMES[target[\\\"module\\\"]] = record\\n\\n\\n    sp.parent.mkdir(parents=True, exist_ok=True)\\n    sp.write_bytes(SOURCE_BYTES[target[\\\"module\\\"]])\\n    record[\\\"source_entry_claim_created\\\"] = False\\n    record[\\\"root_original_binding_exists\\\"] = target[\\\"source\\\"][\\\"git_blob\\\"] in ROOT_BINDINGS\\n    record[\\\"intended_source_entry_file\\\"] = GLOBAL_ENTRY_PREFIX + \\\"/\\\" + target[\\\"source\\\"][\\\"git_blob\\\"] + \\\".json\\\"\\n    record[\\\"original_entry\\\"] = reserve_original(target)\\n    record[\\\"source_entry_claim_created\\\"] = True\\n    record[\\\"source_entry_claim_created_by_runner\\\"] = False\\n    record[\\\"source_entry_claim_creation_authority\\\"] = \\\"ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT\\\"\\n    record[\\\"root_original_binding_validated\\\"] = True\\n    record[\\\"local_exclusive_intent_created\\\"] = True\\n    record[\\\"status\\\"] = \\\"ORIGINAL_ENTRY_CLAIMED_RESULT_UNCOLLECTED\\\"\\n    write_json(name + \\\".json\\\", record)\\n    result = run_process(name + \\\"-compile\\\", [lean, \\\"-j1\\\", \\\"-o\\\", op, sp.relative_to(CONTEXT)], CONTEXT, env)\\n    record[\\\"invocations\\\"] = 1\\n    record[\\\"stages\\\"][\\\"compile\\\"] = result\\n    record[\\\"inline_axiom_audit\\\"] = audit_output(result, target[\\\"audits\\\"])\\n    record[\\\"source_after\\\"] = file_identity(sp)\\n    emitted = capture_emitted_object(record, op, \\\"compile\\\")\\n    if emitted is not None:\\n        record[\\\"object\\\"] = emitted[\\\"identity\\\"]\\n    clean_source = record[\\\"source_after\\\"] == target[\\\"source\\\"]\\n    compile_ok = (result[\\\"exit_code\\\"] == 0 and not result[\\\"wall_timeout\\\"] and clean_source\\n                  and emitted is not None and record[\\\"inline_axiom_audit\\\"][\\\"passed\\\"])\\n    record[\\\"status\\\"] = \\\"COMPILE_COLLECTED_AWAITING_CHECKS\\\" if compile_ok else \\\"COMPILE_OR_INLINE_AUDIT_REJECTED\\\"\\n    if not compile_ok:\\n        op.unlink(missing_ok=True)\\n    capture_path = Path(emitted[\\\"path\\\"]) if emitted else ROOT / \\\"no-emitted-object\\\"\\n    record[\\\"compile_carrier\\\"] = preserve_compile_stage(index, record, sp, capture_path)\\n    record[\\\"compile_preserved_before_checker\\\"] = True\\n    write_json(name + \\\".json\\\", record)\\n    if compile_ok and STOP_SIGNAL is None:\\n        kr = run_process(name + \\\"-official-checker\\\", [checker, \\\"-v\\\", target[\\\"module\\\"]], CONTEXT, env)\\n        record[\\\"stages\\\"][\\\"official_checker\\\"] = kr\\n        after_checker = capture_emitted_object(record, op, \\\"after-checker\\\")\\n        object_same = after_checker is not None and after_checker[\\\"identity\\\"] == record[\\\"object\\\"]\\n        record[\\\"status\\\"] = \\\"OFFICIAL_CHECKER_REJECTED\\\"\\n        checker_ok = (kr[\\\"exit_code\\\"] == 0 and not kr[\\\"wall_timeout\\\"] and object_same\\n                      and (\\\"replaying \\\" + target[\\\"module\\\"]) in kr[\\\"stdout\\\"])\\n\\n\\n        if checker_ok and STOP_SIGNAL is None:\\n            audit_text = build_imported_audit(target)\\n            audit_path = ROOT / (\\\"Audit\\\" + str(index) + \\\".lean\\\")\\n            audit_path.write_text(audit_text)\\n            record[\\\"imported_audit_path\\\"] = str(audit_path)\\n            record[\\\"imported_audit_source_utf8\\\"] = audit_text\\n            ar = run_process(name + \\\"-imported-audit\\\", [lean, \\\"-j1\\\", audit_path], CONTEXT, env)\\n            record[\\\"stages\\\"][\\\"imported_axiom_audit\\\"] = ar\\n            record[\\\"imported_axiom_audit\\\"] = audit_output(ar, target[\\\"imported_audits\\\"])\\n            record[\\\"imported_api_type_checks\\\"] = {\\n                \\\"names\\\": type_names,\\n                \\\"command_template\\\": (\\\"LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_AND_EXACT_ORDERED_AXIOM_REPORTS\\\"\\n                                     if target[\\\"verification_scope\\\"] == \\\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\\\"\\n                                     else \\\"LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS\\\"),\\n                \\\"passed\\\": ar[\\\"exit_code\\\"] == 0 and not ar[\\\"wall_timeout\\\"],\\n                \\\"source\\\": ident(audit_text.encode())}\\n            after_audit = capture_emitted_object(record, op, \\\"after-imported-audit\\\")\\n            same = after_audit is not None and after_audit[\\\"identity\\\"] == record[\\\"object\\\"]\\n            record[\\\"status\\\"] = PASS if same and record[\\\"imported_axiom_audit\\\"][\\\"passed\\\"] else \\\"IMPORTED_AXIOM_AUDIT_REJECTED\\\"\\n    if STOP_SIGNAL is not None and record[\\\"status\\\"] != PASS:\\n        record[\\\"status\\\"] = \\\"INTERRUPTED_AFTER_ORIGINAL_ENTRY\\\"\\n    if file_identity(sp) != target[\\\"source\\\"]:\\n        record[\\\"status\\\"] = \\\"SOURCE_IDENTITY_CHANGED_REJECTED\\\"\\n    assert_provider_integrity()\\n    record[\\\"provider_source_objects_unchanged\\\"] = True\\n    record[\\\"runtime_integrity_after\\\"] = assert_runtime_integrity()\\n    record[\\\"verification_status\\\"] = record[\\\"status\\\"]\\n    if record[\\\"status\\\"] != PASS:\\n        op.unlink(missing_ok=True)\\n    record[\\\"final_carrier\\\"] = preserve_final_stage(index, record)\\n    record[\\\"transport_status\\\"] = \\\"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED\\\"\\n    if record[\\\"status\\\"] == PASS:\\n        PROVIDER_PINS[target[\\\"module\\\"]] = {\\n            \\\"source\\\": target[\\\"source\\\"], \\\"object\\\": record[\\\"object\\\"], \\\"imports\\\": target[\\\"imports\\\"],\\n            \\\"origin\\\": {\\\"kind\\\": \\\"PRIOR_FULLY_CHECKED_PASS_THIS_COHORT\\\",\\n                       \\\"verification_scope\\\": target[\\\"verification_scope\\\"],\\n                       \\\"source_inline_audits\\\": len(target[\\\"audits\\\"]),\\n                       \\\"imported_api_type_checks\\\": type_names,\\n                       \\\"canonical_new_mathematics_credit\\\": 0,\\n                       \\\"root_binding_commit\\\": record[\\\"original_entry\\\"][\\\"commit\\\"],\\n                       \\\"compile_carrier\\\": record[\\\"compile_carrier\\\"][\\\"artifact_id\\\"],\\n                       \\\"final_carrier\\\": record[\\\"final_carrier\\\"][\\\"artifact_id\\\"]}}\\n    write_json(name + \\\".json\\\", record)\\n    emit_target_evidence(name + \\\"-complete\\\", record)\\n    print(\\\"FFBA_ORIGINAL_TARGET_OUTCOME \\\" + json.dumps({\\n        \\\"run_id\\\": RUN, \\\"module\\\": target[\\\"module\\\"], \\\"source\\\": target[\\\"source\\\"],\\n        \\\"verification_status\\\": record[\\\"verification_status\\\"], \\\"transport_status\\\": record[\\\"transport_status\\\"],\\n        \\\"invocations\\\": record[\\\"invocations\\\"], \\\"object\\\": record.get(\\\"object\\\"),\\n        \\\"compile_artifact\\\": record[\\\"compile_carrier\\\"], \\\"result_artifact\\\": record[\\\"final_carrier\\\"]}), flush=True)\\n    CURRENT_RECORD = None\\n    CURRENT_INDEX = None\\n\\n\\n\"},\"reserve_original\":{\"identity\":{\"bytes\":978,\"sha256\":\"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480\",\"git_blob\":\"02138a52d3b0fe3939e14974d9f50235f305dc5d\"},\"text\":\"def reserve_original(target):\\n    require_entry_budget()\\n    source = target[\\\"source\\\"][\\\"git_blob\\\"]\\n    if source not in ROOT_BINDINGS or source in EXCLUDED_PRIOR_SOURCES:\\n        raise RuntimeError(\\\"No exact fresh Root source binding exists\\\")\\n    binding = read_root_binding(target)\\n    resolved = resolve_direct_dependencies(target)\\n    require_entry_budget()\\n    path = EVIDENCE / \\\"local_source_entries\\\" / (source + \\\".json\\\")\\n    path.parent.mkdir(parents=True, exist_ok=True)\\n    entry = {**binding, \\\"local_status\\\": \\\"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN\\\",\\n             \\\"source_invocations\\\": 0, \\\"repository_write_by_runner\\\": False,\\n             \\\"resolved_project_providers_before_entry\\\": resolved,\\n             \\\"once_only_claim_remains_held_on_any_failure\\\": True}\\n    with path.open(\\\"xb\\\") as stream:\\n        stream.write((json.dumps(entry, ensure_ascii=False, indent=2) + \\\"\\\\n\\\").encode())\\n    public_frame(\\\"source-entry/\\\" + source + \\\".json\\\", path.read_bytes())\\n    return entry\\n\\n\"},\"record_unentered\":{\"identity\":{\"bytes\":1323,\"sha256\":\"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948\",\"git_blob\":\"dbcba05f4ca36efc9955988a46ad30e3947e9929\"},\"text\":\"def record_unentered(index, target, status, blockers=()):\\n    module = target[\\\"module\\\"]\\n    source = target.get(\\\"source\\\", target[\\\"source_identity\\\"])\\n    roots = set()\\n    for name in blockers:\\n        prior = OUTCOMES.get(name, {})\\n        roots.update(prior.get(\\\"blocking_roots\\\") or [name])\\n    record = {\\\"module\\\": module, \\\"source\\\": source, \\\"status\\\": status, \\\"invocations\\\": 0,\\n              \\\"verification_scope\\\": target[\\\"verification_scope\\\"], \\\"proof_claim\\\": target[\\\"proof_claim\\\"],\\n              \\\"expected_public_theorem_audits\\\": target[\\\"expected_audit_count\\\"],\\n              \\\"expected_imported_axiom_reports\\\": target[\\\"expected_imported_audit_count\\\"],\\n              \\\"expected_existing_api_type_checks\\\": target[\\\"imported_type_check_names\\\"],\\n              \\\"canonical_new_mathematics_credit\\\": 0,\\n              \\\"source_entry_claim_created\\\": False,\\n              \\\"root_original_binding_exists\\\": source[\\\"git_blob\\\"] in ROOT_BINDINGS,\\n              \\\"root_binding_disposition\\\": \\\"HELD_ONCE_BOUND_NO_REENTRY\\\" if source[\\\"git_blob\\\"] in ROOT_BINDINGS else \\\"NOT_OBSERVED\\\",\\n              \\\"blocked_by\\\": list(blockers),\\n              \\\"blocking_roots\\\": sorted(roots),\\n              \\\"record_path\\\": \\\"targets/target\\\" + str(index).zfill(3) + \\\".json\\\"}\\n    OUTCOMES[module] = record\\n    write_json(record[\\\"record_path\\\"], record)\\n    return record\\n\\n\"},\"finish_unentered\":{\"identity\":{\"bytes\":434,\"sha256\":\"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b\",\"git_blob\":\"38b5e14681b1760926633283d3ded66beb532ca1\"},\"text\":\"def finish_unentered(reason):\\n    records = []\\n    for index, target in enumerate(TARGETS, 1):\\n        if target[\\\"module\\\"] in OUTCOMES:\\n            continue\\n        blockers = [i for i in target[\\\"imports\\\"]\\n                    if i.startswith(\\\"P196.\\\") and i not in PROVIDER_PINS]\\n        status = \\\"UNENTERED_BLOCKED\\\" if blockers else reason\\n        records.append(record_unentered(index, target, status, blockers))\\n    return records\\n\\n\"},\"await_root_bindings\":{\"identity\":{\"bytes\":1858,\"sha256\":\"d9904170b2a8b9fb94a485a8b2e8f1b83c9f7521ee7a01751d8ed7fbf9d6f2ec\",\"git_blob\":\"05786b5760f6b0c2ed6e7a5e4ebe960ab1ceed2f\"},\"text\":\"def await_root_bindings():\\n    global HTTP_METADATA_DEADLINE\\n    if SUMMARY.get(\\\"audit_probe\\\", {}).get(\\\"status\\\") != \\\"PROBE_PASS_NO_P196_CREDIT\\\":\\n        raise RuntimeError(\\\"Root source-binding wait requires a validated nonproject probe\\\")\\n    if len(INITIAL_PROVIDER_MODULES) != 11:\\n        raise RuntimeError(\\\"Root source-binding wait requires the exact copied context\\\")\\n    deadline = min(time.monotonic() + 600,\\n                   time.monotonic() + max(0, ENTRY_CUTOFF - time.time()))\\n    requests = {t[\\\"source\\\"][\\\"git_blob\\\"]: root_binding_expected(t) for t in TARGETS}\\n    write_json(\\\"root_reservation_requests.json\\\", requests)\\n    print(\\\"FFBA_ROOT_RESERVATION_REQUESTS \\\" + json.dumps(requests, sort_keys=True), flush=True)\\n    HTTP_METADATA_DEADLINE = deadline\\n    try:\\n        for poll in range(20):\\n            require_entry_budget()\\n            live_claim()\\n            for target in TARGETS:\\n                source = target[\\\"source\\\"][\\\"git_blob\\\"]\\n                if source in ROOT_BINDINGS:\\n                    continue\\n                result = read_root_binding(target, allow_absent=True)\\n                if result is not None:\\n                    ROOT_BINDINGS[source] = result\\n            if len(ROOT_BINDINGS) == len(TARGETS):\\n                print(\\\"FFBA_ROOT_BINDINGS_VALIDATED \\\" + json.dumps({\\n                    \\\"run_id\\\": RUN, \\\"attempt\\\": 1, \\\"head\\\": HEAD,\\n                    \\\"source_commits\\\": {key: value[\\\"commit\\\"] for key, value in ROOT_BINDINGS.items()}}), flush=True)\\n                return\\n            remaining = deadline - time.monotonic()\\n            if poll == 19 or remaining <= 15:\\n                break\\n            time.sleep(min(15, remaining))\\n    finally:\\n        HTTP_METADATA_DEADLINE = None\\n    raise EntryBudgetReached(\\\"No project process: exact Root original-run source bindings were not available within the finite wait\\\")\\n\\n\"}},\"source_contracts\":[{\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"ordered_audits\":[],\"ordered_imported_audits\":[],\"imported_type_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_1\"],\"imported_type_driver\":{\"bytes\":962,\"sha256\":\"0229a9cef54dc0f20ed9213402365fe34c4c98470c2d1661ea815ce95e6d98b8\",\"git_blob\":\"2bb932d65d93910ef876d70a8dc57346eab1c194\"},\"original_target_index\":5,\"current_target_index\":2,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ca5a0c76d6a04471f182657c7c69394b79609458.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/ca5a0c76d6a04471f182657c7c69394b79609458.json\",\"original_binding_identity\":{\"bytes\":11173,\"sha256\":\"0a1fc0f522f1847a3b0e5c50e9a77d4ca016209abc47e892ded5b0719bafc7bf\",\"git_blob\":\"987e2f95110a2cc44a0b4d69607621771d9c22ee\"},\"original_binding_commit\":\"7d60ee502f7f0e0d1ed806e635472b33c661a2fa\",\"original_summary_record\":\"targets/target005.json\",\"original_summary_row\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"expected_public_theorem_audits\":0,\"expected_imported_axiom_reports\":0,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target005.json\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart03\"],\"original_entry\":null},\"Root_adoption_outcome\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"invocations\":0,\"status\":\"UNENTERED_BLOCKED\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart03\"]},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart03\",\"source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"target_index\":4,\"ordered_audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart03\",\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"target_index\":1,\"ordered_audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart03\"],\"current_parent_is_continued\":false,\"ancestor_repair\":{\"old_rejected_source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"original_failed_receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"repair_author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"repair_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"original_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"current_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"immediate_parent_repaired\":true,\"old_selected_ancestor_index\":4,\"current_selected_ancestor_index\":1},\"recursive_continuation\":false},{\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"ordered_audits\":[],\"ordered_imported_audits\":[],\"imported_type_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_1\"],\"imported_type_driver\":{\"bytes\":962,\"sha256\":\"a2d637351805a96559f5c733afe7db438d1ab8f5993bdef4d1fc052b857ee47a\",\"git_blob\":\"b2a02711d2934b087fa04c2499103f66e84ff89f\"},\"original_target_index\":6,\"current_target_index\":3,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/207e263b691dbcfb00fc7d6e1be89e76fd9fb27d.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/207e263b691dbcfb00fc7d6e1be89e76fd9fb27d.json\",\"original_binding_identity\":{\"bytes\":11088,\"sha256\":\"148a9ef146772bfc7398cdcbef2009d3056b26d256dec43059572676ef7d84eb\",\"git_blob\":\"3d908eaea96e396e04fbdcc456258295ff1f0e5b\"},\"original_binding_commit\":\"2b725a46ed4f67552e32093b58b20c08735db6b8\",\"original_summary_record\":\"targets/target006.json\",\"original_summary_row\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"expected_public_theorem_audits\":0,\"expected_imported_axiom_reports\":0,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target006.json\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart04\"],\"original_entry\":null},\"Root_adoption_outcome\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"invocations\":0,\"status\":\"UNENTERED_BLOCKED\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart04\"]},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"target_index\":5,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"target_index\":2,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart04\"],\"current_parent_is_continued\":true,\"ancestor_repair\":{\"old_rejected_source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"original_failed_receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"repair_author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"repair_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"original_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"current_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"immediate_parent_repaired\":false,\"old_selected_ancestor_index\":4,\"current_selected_ancestor_index\":1},\"recursive_continuation\":false},{\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"ordered_audits\":[],\"ordered_imported_audits\":[],\"imported_type_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_1\"],\"imported_type_driver\":{\"bytes\":962,\"sha256\":\"820a1d7ca59c353fd95c56c84cf409edef99c59ae2211803079ed78224b42590\",\"git_blob\":\"eadcf12473e266846d7a7c7d0f5ff4dc6320d10c\"},\"original_target_index\":7,\"current_target_index\":4,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/97929bfcc063a1de5e317a6a7d4f9af372fdd22a.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/97929bfcc063a1de5e317a6a7d4f9af372fdd22a.json\",\"original_binding_identity\":{\"bytes\":11088,\"sha256\":\"adbd2fc5fc13c6bf11fd4b0b72a37791d7faccfc0aef258a18402530deb7047f\",\"git_blob\":\"8ed7f2793dd545a8557f43ae23c1725db26ef783\"},\"original_binding_commit\":\"5a249ae4b4a3e221166e670e37135422ed39f7c6\",\"original_summary_record\":\"targets/target007.json\",\"original_summary_row\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"expected_public_theorem_audits\":0,\"expected_imported_axiom_reports\":0,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target007.json\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart05\"],\"original_entry\":null},\"Root_adoption_outcome\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"invocations\":0,\"status\":\"UNENTERED_BLOCKED\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart05\"]},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"target_index\":6,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"target_index\":3,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart05\"],\"current_parent_is_continued\":true,\"ancestor_repair\":{\"old_rejected_source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"original_failed_receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"repair_author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"repair_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"original_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"current_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"immediate_parent_repaired\":false,\"old_selected_ancestor_index\":4,\"current_selected_ancestor_index\":1},\"recursive_continuation\":false},{\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"ordered_audits\":[],\"ordered_imported_audits\":[],\"imported_type_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_3\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_3\"],\"imported_type_driver\":{\"bytes\":962,\"sha256\":\"3d55763a3d765c352593afa039b40ae69cfa2f2f76865e6bea8e3bf91dd463d6\",\"git_blob\":\"0a7fc27ea47e08480ff2f86e0b4fa1df8422deb3\"},\"original_target_index\":8,\"current_target_index\":5,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/fa5a0281118cd7ccbbcf03a4e4481e144da0e73f.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/fa5a0281118cd7ccbbcf03a4e4481e144da0e73f.json\",\"original_binding_identity\":{\"bytes\":11088,\"sha256\":\"02457f86e4e181595ccfb34f9b4452d0a78d1fbe099e441d04582c0bf164bdaa\",\"git_blob\":\"814160333acd08da6bf960b4eb388a31885c7a6d\"},\"original_binding_commit\":\"c044eb1131c86add1fb2fcca5459264f09e6c964\",\"original_summary_record\":\"targets/target008.json\",\"original_summary_row\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact unchanged reviewed finite Observation structural prefix; no literal196 ancestry or all-time safety claim.\",\"expected_public_theorem_audits\":0,\"expected_imported_axiom_reports\":0,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target008.json\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart06\"],\"original_entry\":null},\"Root_adoption_outcome\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"invocations\":0,\"status\":\"UNENTERED_BLOCKED\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart06\"]},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"target_index\":7,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"target_index\":4,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart06\"],\"current_parent_is_continued\":true,\"ancestor_repair\":{\"old_rejected_source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"original_failed_receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"repair_author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"repair_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"original_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"current_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"immediate_parent_repaired\":false,\"old_selected_ancestor_index\":4,\"current_selected_ancestor_index\":1},\"recursive_continuation\":false},{\"source\":{\"bytes\":39662,\"sha256\":\"bffaa6f4fb053a815f71275cad402b261afdb7606ef4747773fad0f1d3764003\",\"git_blob\":\"1550b8023a09f7e263d906aa4a955ab6b0ed8a6c\"},\"module\":\"P196.VerticalStack.PrebadgeFixedObservation\",\"ordered_audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"],\"ordered_imported_audits\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"],\"imported_type_names\":[\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_0\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_1\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_2\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableD\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableH\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawStep\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawRun\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawMap\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.CurrentObserverEquivalent\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.HasSameTwoLowScans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\",\"Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\"],\"imported_type_driver\":{\"bytes\":4270,\"sha256\":\"bd25c09d8adbc005037b5a4f1bff6e5b02f0218abc2846ee52dae2e557cdf855\",\"git_blob\":\"2c2e22a666a7f171f9836942130ee41c6dc79147\"},\"original_target_index\":9,\"current_target_index\":6,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/1550b8023a09f7e263d906aa4a955ab6b0ed8a6c.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/1550b8023a09f7e263d906aa4a955ab6b0ed8a6c.json\",\"original_binding_identity\":{\"bytes\":11860,\"sha256\":\"bf9039a3ede2943ff7f42abf4ec6d240ee31ddb0038200e5220e33e10df1314a\",\"git_blob\":\"7bb54c8299306c4ab3fe8073abc6c2b9d770c396\"},\"original_binding_commit\":\"ffddb5fefe9a9c078e0a083703f59d86d1cd78bd\",\"original_summary_record\":\"targets/target009.json\",\"original_summary_row\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservation\",\"source\":{\"bytes\":39662,\"sha256\":\"bffaa6f4fb053a815f71275cad402b261afdb7606ef4747773fad0f1d3764003\",\"git_blob\":\"1550b8023a09f7e263d906aa4a955ab6b0ed8a6c\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"proof_claim\":\"Exact reviewed finite prebadge Observation theorem and its nine original endpoints; no literal196 ancestry or all-time safety claim.\",\"expected_public_theorem_audits\":9,\"expected_imported_axiom_reports\":9,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target009.json\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart07\"],\"original_entry\":null},\"Root_adoption_outcome\":{\"module\":\"P196.VerticalStack.PrebadgeFixedObservation\",\"source\":{\"bytes\":39662,\"sha256\":\"bffaa6f4fb053a815f71275cad402b261afdb7606ef4747773fad0f1d3764003\",\"git_blob\":\"1550b8023a09f7e263d906aa4a955ab6b0ed8a6c\"},\"invocations\":0,\"status\":\"UNENTERED_BLOCKED\",\"blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart07\"]},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"target_index\":8,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"target_index\":5,\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_blocked_by\":[\"P196.VerticalStack.PrebadgeFixedObservationPart07\"],\"current_parent_is_continued\":true,\"ancestor_repair\":{\"old_rejected_source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"original_failed_receipt\":{\"bytes\":165972,\"sha256\":\"984136e2ed82aab9dc3696e0d31ce5218a8e0a8e31ffc840da5e7e42fee7db5f\",\"git_blob\":\"b7acffda66732c6890e2f1f925fbec0445eee02b\"},\"delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"repair_author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"repair_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"original_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"current_driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"immediate_parent_repaired\":false,\"old_selected_ancestor_index\":4,\"current_selected_ancestor_index\":1},\"recursive_continuation\":false}],\"current_source_catalog\":{\"bytes\":445593,\"sha256\":\"d768358aef54d3479d15adbf8795d13104615269362b916b84176e93bea85910\",\"git_blob\":\"5849abe2b6bccda8dfda3ca9a9c50f19e44c50ed\"},\"current_copy_base\":{\"bytes\":3396963,\"sha256\":\"4db0f1e951292b8f67f5bf24610c101325d8df7125aa5773bd296b9cafc2a851\",\"git_blob\":\"ed3087db432017bc496e70028fff806af7005359\"},\"current_context_count\":14,\"current_required_count\":14,\"current_unused_count\":0,\"current_donor_count\":0,\"current_same_run_edges\":[{\"consumer_index\":2,\"provider_index\":1,\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart03\",\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":3,\"provider_index\":2,\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":4,\"provider_index\":3,\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":5,\"provider_index\":4,\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":6,\"provider_index\":5,\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"required_status\":\"REQUIRE_FULL_PASS\"}],\"continued_target_indices\":[2,3,4,5,6],\"fresh_target_indices\":[1],\"current_paths_absence\":\"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION\",\"no_new_native_authority\":true,\"original_terminal_statuses\":[{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationCacheTerminal\",\"source\":{\"bytes\":41758,\"sha256\":\"b427c7d2093a83df67351f217b53b12adec465d3316d80b92beb75d2d9873caa\",\"git_blob\":\"36a6d71bc5b83742319422d6bd15477a94f296ff\"},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"invocations\":1,\"original_entry_is_null\":false},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationCacheMiddle\",\"source\":{\"bytes\":71560,\"sha256\":\"a0b8d05b8b0522539785bfea62127feb363ccf93490325972db9c369930a4234\",\"git_blob\":\"b4f36826cdb37d3b13c28c3e3d8c0b4b56934af6\"},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"invocations\":1,\"original_entry_is_null\":false},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationCacheStart\",\"source\":{\"bytes\":66308,\"sha256\":\"364c943600cad3bbda490db7b1feca7004fa2955e2fc5e50bf592f8413fc2355\",\"git_blob\":\"196942d7e5039321c1b00cdd3105b292d8b4b915\"},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"invocations\":1,\"original_entry_is_null\":false},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart03\",\"source\":{\"bytes\":134270,\"sha256\":\"64c799c3370491339569a2915ef6c636257c800c878f09d15f199e6a0eb1e7d6\",\"git_blob\":\"cddd907dc1982ad2c5556136a6f52c22d66882cc\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"invocations\":1,\"original_entry_is_null\":false},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart04\",\"source\":{\"bytes\":14866,\"sha256\":\"35ad56e8466762135cf8c234e9f254368b1fbeffedf12e1caa7f3296fb61d439\",\"git_blob\":\"ca5a0c76d6a04471f182657c7c69394b79609458\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart05\",\"source\":{\"bytes\":16186,\"sha256\":\"ba68aade6baf5cb041083d704274548f9303dce3fe94398712a5a1a4966a6812\",\"git_blob\":\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart06\",\"source\":{\"bytes\":22618,\"sha256\":\"0e64d2f70e2f559936938cdf5e918828138938995e3026426eb24af2980210e3\",\"git_blob\":\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservationPart07\",\"source\":{\"bytes\":30550,\"sha256\":\"2a7fbc91c202ee32d11f9f6237bab747908d163f416d959810595a10a18797fc\",\"git_blob\":\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"module\":\"P196.VerticalStack.PrebadgeFixedObservation\",\"source\":{\"bytes\":39662,\"sha256\":\"bffaa6f4fb053a815f71275cad402b261afdb7606ef4747773fad0f1d3764003\",\"git_blob\":\"1550b8023a09f7e263d906aa4a955ab6b0ed8a6c\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true}],\"fresh_repair_peer_record\":{\"schema\":\"P196_ROOT_DISTINCT_OBSERVATION_PART03_REPAIR_SOURCE_PEER_V1\",\"status\":\"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING\",\"reviewer\":\"/root\",\"author\":\"B581\",\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"},\"driver\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"complete_current_bank\":{\"bytes\":2065865,\"sha256\":\"85ce64aa648cf37c0e27b2aef4384671d45738d23aed12ad582380782fe3f96b\",\"git_blob\":\"4b39d0d9d3922b867f5f110491034702508114cf\"},\"complete_prior_api\":{\"bytes\":1326950,\"sha256\":\"0a2315317371e5a033ba20ec605a68d6c8fb63627d152cf69f5d4dbb8fbc624f\",\"git_blob\":\"5d305ae0e4016ffd4bdc285d6d3ff12616e807c3\"},\"exact_delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"reproduction\":{\"schema\":\"B581_OBS03_EXACT_REPLAY_V1\",\"source_regenerated\":true,\"forward_inverse\":\"EXACT_37_SPANS\",\"report_reproduced\":true,\"negative_report_reproduced\":true,\"comparisons\":1182,\"coherent_negatives\":15,\"native_or_Lean_execution\":false},\"semantic_review\":[\"Public prefix_coverage_2 statement/body,110 original declaration headers,72 original data definitions and36 row tables remain literal.\",\"Each of2248 changed same-row head checks retains the exact original row witness. The existing accepted rows_cover theorem assembles per-row decidable checks.\",\"The original4552-view universe is decomposed through its exact digitWords0/1/2 and boundedCenters definitions. List flatMap/map append identities preserve ordering and completeness.\",\"Forty canonical blocks and111 shared segments join by literal bounded checks; the largest block is209 and largest segment64. input_family_two_shape,input_range_nineteen,input_family_blocks and input_split_2 preserve exact boundedViews2 coverage.\",\"Original diagnostics had only stack overflow with no local marker, so no hotspot is claimed. This structural repair adds82 exact markers. It changes no options, resource limits, original transition definitions or public claim.\"],\"forbidden_proof_constructs\":false,\"source_kernel_status\":\"PENDING_NEW_EXACT_SOURCE\",\"accepted_cache_sources_replayed\":0,\"source_or_native_executions\":0,\"blocking_findings\":[],\"P196\":\"OPEN\"},\"qualification\":\"The original nine bindings and seven-field admission remain literal. Cache targets1-3 passed, original target4 consumed one stack-overflow entry, and original targets5-9 are each blocked with0 invocations/null entry. Current freshPart03 is the reviewed measured repair; each other source uses only its first separately created continuation. Old target5/current2 directly depends on the fresh repair; later held parents are unchanged and must pass all three gates and both artifacts in this same run. No current source entry is claimed by preparation.\"}")
CONTINUED_SOURCES = ("ca5a0c76d6a04471f182657c7c69394b79609458", "207e263b691dbcfb00fc7d6e1be89e76fd9fb27d", "97929bfcc063a1de5e317a6a7d4f9af372fdd22a", "fa5a0281118cd7ccbbcf03a4e4481e144da0e73f", "1550b8023a09f7e263d906aa4a955ab6b0ed8a6c")
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
CONTINUATION_ENTRY_PREFIX = CONTINUATION_PREFIX
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_CONTROLLER_BYTES = None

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
    if (PROVIDERS["schema"] != "ORIGINAL196_OBSERVATION_STACK_REPAIR_FOURTEEN_COPY_CATALOG_V1"
            or PROVIDERS["count"] != 14 or PROVIDERS["accepted_pairs"] != PROVIDER_SPECS
            or PROVIDERS["compiled_proof_providers"] != [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS or PROVIDERS["native_inline_providers"] != []
            or PROVIDERS["donors"] != [] or PROVIDERS["authorities"] != COPY_AUTHORITIES
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [CORE_PROVIDER_SPEC["module"], SUPPORT_PROVIDER_SPEC["module"], GEOMETRY_PROVIDER_SPEC["module"]] + [p["module"] for p in OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS]
            or PROVIDERS["required_union"] != 14 or PROVIDERS["unused_providers"] != 0
            or [p["canonical_provider_index"] for p in PROVIDER_SPECS] != [1, 2, 3, 5, 6, 7]):
        raise RuntimeError("Only six exact canonical indices1,2,3,5,6,7 and eight separately qualified original PASS copies may be copied")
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
    if (len(available) != 6 or len(edges) != 6
            or PROVIDERS["project_edges"] != edges + [{"module": p["module"], "dependency": m} for p in [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS for m in p["imports"]]):
        raise RuntimeError("Exact fourteen-provider topology differs")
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
    return available

def validate_literal_core_original_pass(available):
    """Check the pinned original Core acceptance; transport and installation stay separate."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted LiteralCore original PASS: " + label)
    p = CORE_PROVIDER_SPEC
    d = {}
    for name, pin in CORE_EVIDENCE_PINS.items():
        record = PROVIDERS["accepted_core_evidence"][name]
        require(record["identity"] == pin, "complete evidence pin differs: " + name)
        checked(record["full_text"].encode("utf-8"), pin, "LiteralCore original " + name)
        d[name] = json.loads(record["full_text"])
    r, a, old = d["original_receipt"], d["Root_adoption"], d["original_provider_catalog"]
    entry = r["original_entry"]
    b = entry["binding"]
    prior = b["original_run_authority"]
    preserved = entry["original_run_authority"]
    runtime = r["runtime_integrity_before"]
    creation = entry["creation_authority"]["original_connector_record"]
    names = ["Fusion196.VerticalStack.vertical_cons_iff","Fusion196.VerticalStack.row_actual_unique","Fusion196.VerticalStack.vertical_actual","Fusion196.VerticalStack.vertical_complete"]
    reports = [{"name": name, "axioms": [] if i == 0 else ["propext", "Quot.sound"]} for i, name in enumerate(names)]
    expected_stdout = "".join("'" + q["name"] + ("' depends on axioms: [" + ", ".join(q["axioms"]) + "]\n" if q["axioms"] else "' does not depend on any axioms\n") for q in reports)
    expected_probe = "import " + p["module"] + "\n" + "".join("\n#print axioms " + name + "\n" for name in names)
    original_path = "research/checkpoints/ffba-left-tail-verified52/original_source_entries/" + p["source"]["git_blob"] + ".json"
    continuation_path = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/" + p["source"]["git_blob"] + ".json"
    output = PROVIDER_SPECS[3]
    dependencies = [{"kind":"COPIED_EXACT_PROVIDER","module":output["module"],"source":output["source"],"object":output["object"]}]
    matches = [q for q in a["source_results"] if q["module"] == p["module"]]
    require(len(matches) == 1, "one unique adopted Core result is required")
    accepted = matches[0]
    require(PROVIDERS["accepted_pairs"] == PROVIDER_SPECS, "complete current selected legacy rows")
    require(PROVIDERS["compiled_proof_providers"] == [p, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS, "literal current Core prefix and appended Support row")
    require(available == set(q["module"] for q in PROVIDER_SPECS) and len(available) == 6, "exact six-member available set")
    require(set(PROVIDERS["accepted_core_evidence"]) == set(CORE_EVIDENCE_PINS) == {"original_receipt", "Root_adoption", "original_provider_catalog"}, "exact three pinned evidence names")
    require(old["count"] == 4 and old["accepted_pairs"] == PROVIDER_SPECS[:4] and old["compiled_proof_providers"] == [], "original four-provider current prefix")
    require(old["authorities"] == PROVIDERS["authorities"] and old["canonical_provider_records"] == PROVIDERS["canonical_provider_records"] and old["original_first_eight_qualified_receipts"] == PROVIDERS["original_first_eight_qualified_receipts"], "original canonical qualifications retained")
    require(old["runtime"] == PROVIDERS["runtime"], "old and current exact runtime")
    require(old["topological_order"] == [q["module"] for q in PROVIDER_SPECS[:4]] and old["required_union"] == 4 and old["unused_providers"] == 0, "original dependency graph retained")
    require(p["module"] == "P196.VerticalStack.LiteralCore" and p["source"]["git_blob"] == "6c50ae21375785baf7a50bb111901d632795f878" and p["object"]["git_blob"] == "edef351bc86d66d9b128b886d93e5b17212686c1" and p["imports"] == [PROVIDER_SPECS[3]["module"]] and p["transport"] == {"kind":"RAW_GIT","payload":p["object"]}, "Core source object imports and RAW carrier")
    require(p["qualification"]["kind"] == "ORIGINAL_FULL_PASS_EXACT_COPY" and p["qualification"]["original_receipt"] == CORE_EVIDENCE_PINS["original_receipt"] and p["qualification"]["Root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"] and p["qualification"]["compiler_invocations_in_current_context"] == 0 and p["qualification"]["checker_replays_in_current_context"] == 0, "Core exact receipt qualification pins")
    require(r["schema"] == "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1" and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"] and r["object"] == p["object"] and r["imports"] == p["imports"], "exact receipt schema and same source object")
    require(r["status"] == r["verification_status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS" and type(r["invocations"]) is int and r["invocations"] == 1, "actual full PASS and one invocation")
    require(type(r["source_catalog_index"]) is int and r["source_catalog_index"] == 0 and r["original_catalog_sequence"] is None and r["record_path"] == "targets/target001.json", "receipt original catalog and sequence")
    require(r["expected_public_theorem_audits"] == 4 and r["expected_imported_axiom_reports"] == 4 and r["expected_existing_api_type_checks"] == [], "four original audits and no imported type extras")
    require(type(r["accepted_provider_compiles"]) is int and r["accepted_provider_compiles"] == 0 and type(r["accepted_provider_replays"]) is int and r["accepted_provider_replays"] == 0 and r["provider_source_objects_unchanged"] is True, "original provider no-replay counters")
    require(r["runtime_integrity_before"] == r["runtime_integrity_after"] and runtime["status"] == "EXACT" and runtime["standard_object_count"] == 1471, "actual runtime stable")
    require(runtime["standard_catalog"] == old["runtime"]["standard_object_catalog"] and runtime["lean_sha256"] == old["runtime"]["compiler_sha256"] and runtime["checker_identity"]["sha256"] == old["runtime"]["checker_sha256"], "actual runtime same current copied runtime")
    require(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"}, "three exact process stages")
    require(type(r["stages"]["compile"]["exit_code"]) is int and r["stages"]["compile"]["exit_code"] == 0 and r["stages"]["compile"]["wall_timeout"] is False and r["stages"]["compile"]["process_created"] is True and r["stages"]["compile"]["status"] == "COLLECTED" and 0 <= r["stages"]["compile"]["elapsed_seconds"] <= 1200, "compile collected exit0")
    require(r["stages"]["compile"]["stderr"] == "", "compile empty stderr")
    require(type(r["stages"]["official_checker"]["exit_code"]) is int and r["stages"]["official_checker"]["exit_code"] == 0 and r["stages"]["official_checker"]["wall_timeout"] is False and r["stages"]["official_checker"]["process_created"] is True and r["stages"]["official_checker"]["status"] == "COLLECTED" and 0 <= r["stages"]["official_checker"]["elapsed_seconds"] <= 1200, "official_checker collected exit0")
    require(r["stages"]["official_checker"]["stderr"] == "", "official_checker empty stderr")
    require(type(r["stages"]["imported_axiom_audit"]["exit_code"]) is int and r["stages"]["imported_axiom_audit"]["exit_code"] == 0 and r["stages"]["imported_axiom_audit"]["wall_timeout"] is False and r["stages"]["imported_axiom_audit"]["process_created"] is True and r["stages"]["imported_axiom_audit"]["status"] == "COLLECTED" and 0 <= r["stages"]["imported_axiom_audit"]["elapsed_seconds"] <= 1200, "imported_axiom_audit collected exit0")
    require(r["stages"]["imported_axiom_audit"]["stderr"] == "", "imported_axiom_audit empty stderr")
    require(r["stages"]["compile"]["argv"][1:3] == ["-j1","-o"] and r["stages"]["compile"]["argv"][-1] == p["module"].replace(".", "/") + ".lean", "compile command exact module and single worker")
    require(r["stages"]["official_checker"]["argv"][1:] == ["-v",p["module"]] and r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n", "official checker exact same module")
    require(r["stages"]["imported_axiom_audit"]["argv"][1] == "-j1", "imported audit single worker")
    require(len(r["object_versions"]) == 1 and r["object_versions"][0] == {"stage":"compile","identity":p["object"],"path":r["stages"]["compile"]["cwd"].rsplit("/",1)[0] + "/quarantine/" + p["source"]["git_blob"] + "/compile.olean"} and r["compile_preserved_before_checker"] is True, "one unchanged preserved object")
    require(r["inline_axiom_audit"] == r["imported_axiom_audit"] == {"passed":True,"reports":reports,"expected":names}, "four exact ordered axiom records")
    require(r["stages"]["compile"]["stdout"] == r["stages"]["imported_axiom_audit"]["stdout"] == expected_stdout, "inline and imported actual stdout match four records")
    require(r["imported_audit_source_utf8"] == expected_probe and r["imported_api_type_checks"]["names"] == [] and r["imported_api_type_checks"]["command_template"] == "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS" and r["imported_api_type_checks"]["passed"] is True, "exact imported program no additional type assertions")
    require(r["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION" and r["original_run_id"] == "53236064240" and r["original_run_source_native_entries"] == 0 and r["maximum_total_selected_source_native_entries"] == 1 and r["recursive_continuation"] is False, "original receipt uses legitimate unchanged continuation")
    require(len(b) == 36 and b["schema"] == "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1" and b["status"] == "ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT", "complete current36 continuation binding")
    require(type(b["run_id"]) is str and b["run_id"] == "53240536665" and type(b["run_attempt"]) is int and b["run_attempt"] == 1 and b["head"] == "9b67b50cac66529433a2293480151857408c2508" and type(b["job_id"]) is int and b["job_id"] == 164874528145, "current accepted binding exact run head job")
    require(b["repository"] == "taco-jpg/p196-algorithm" and b["branch"] == "main" and b["module"] == p["module"] and b["source"] == p["source"] and b["ordered_audits"] == names and b["provider_catalog"] == CORE_EVIDENCE_PINS["original_provider_catalog"] and b["source_catalog"] == r["source_catalog"] and b["manifest"] == r["input_manifest"] and r["source_commit"] == b["head"], "current binding exact source audit catalogs")
    require(b["direct_project_dependency_plan"] == dependencies, "single copied Output dependency plan")
    require(b["global_entry_path"] == b["continuation_entry_path"] == continuation_path and b["original_global_entry_path"] == original_path and b["max_original_compiler_entries"] == b["maximum_total_selected_source_native_entries"] == 1 and b["recursive_continuation"] is False, "current continuation and original global paths distinct")
    require(len(prior) == 12 and prior["run_id"] == r["original_run_id"] and prior["run_attempt"] == 1 and prior["head"] == "6fecbf802bb40db06fbdb6d3dd9bbd5d9f9ea906" and prior["job_id"] == 164860252088 and prior["original_native_entries"] == 0 and prior["status"] == "UNENTERED_INFRASTRUCTURE_STOP", "old12-field zero-entry authority exact status")
    require(prior["binding_path"] == original_path and prior["binding_identity"]["git_blob"] == "ac98bcd8fe12130091626729d64167b1c4557af9" and prior["binding_commit"] == "1ea41bde9670d92a64387eb250e5666ab4c403e3" and prior["binding_schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2", "original global binding remains held")
    require(prior["summary_record"]["container"]["git_blob"] == "d26910ee135e82db29a86215007b5f5de5c22483" and prior["summary_record"]["json_pointer"] == "/targets/0" and prior["evidence"]["original_provider_catalog"] == CORE_EVIDENCE_PINS["original_provider_catalog"], "old summary proof is exact original target row")
    require(entry["binding_identity"]["git_blob"] == "9c555611eeb602d79f58783d8b8d6cefe9579ce3" and entry["commit"] == "98dd55af18b87cf27c032d7ae81638eafa03c085" and entry["binding_path"] == continuation_path, "entry reuses exact actual binding commit")
    require(type(entry["source_invocations"]) is int and entry["source_invocations"] == 0 and entry["original_run_source_invocations"] == 0 and entry["maximum_total_selected_source_native_entries"] == 1 and entry["recursive_continuation"] is False, "original pre-Popen zero is distinct from final one")
    require(entry["created_by_this_controller"] is False and entry["repository_write_by_runner"] is False and entry["readback_complete"] is True and entry["observed_ref"] == "main" and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN" and entry["readback_schema"] == "FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_READBACK_V1" and entry["once_only_claim_remains_held_on_any_failure"] is True, "exact readback and exclusive local authority")
    require(creation["source_git_blob"] == p["source"]["git_blob"] and creation["tool"] == "mcp__codex_apps__github_create_file" and creation["request"] == {"repository_full_name":"taco-jpg/p196-algorithm","branch":"main","path":continuation_path,"content_identity":entry["binding_identity"],"sha_argument_supplied":False} and creation["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED" and creation["response"] == {"commit_sha":entry["commit"]}, "actual Root create response custody")
    require(entry["creation_authority"]["commit"] == entry["commit"] and entry["creation_authority"]["single_added_file_commit_verified"] is True and entry["creation_authority"]["creation_method_authority"] == "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE" and entry["creation_authority"]["HTTP_status_not_exposed_by_connector"] is True, "actual sole added binding authority")
    require(entry["resolved_project_providers_before_entry"] == [dict(x, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for x in dependencies], "resolved Output exact pre-process object")
    require(r["root_original_binding_exists"] is True and r["root_current_binding_exists"] is True and r["source_entry_claim_created"] is True and r["source_entry_claim_created_by_runner"] is False and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True and r["source_entry_claim_creation_authority"] == "ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY", "Root validated old and current claimed files")
    require(set(r["continuation_authority_revalidations"]) == {"compile","official_checker","imported_audit"}, "all three continuation pre-process checks present")
    require(r["continuation_authority_revalidations"]["compile"] == {"source":p["source"],"original_binding":prior["binding_identity"],"original_binding_commit":prior["binding_commit"],"zero_entry_adoption":r["original_zero_entry_adoption"],"continuation_binding":entry["binding_identity"],"continuation_commit":entry["commit"],"runtime":runtime,"providers_unchanged":True,"local_exclusive_intent_unchanged":True,"current_run_id":b["run_id"],"current_head":b["head"],"native_stage_label":"target001-compile","process_not_created_before_this_guard":True}, "compile continuation exact full immutable revalidation")
    require(r["continuation_authority_revalidations"]["official_checker"] == {"source":p["source"],"original_binding":prior["binding_identity"],"original_binding_commit":prior["binding_commit"],"zero_entry_adoption":r["original_zero_entry_adoption"],"continuation_binding":entry["binding_identity"],"continuation_commit":entry["commit"],"runtime":runtime,"providers_unchanged":True,"local_exclusive_intent_unchanged":True,"current_run_id":b["run_id"],"current_head":b["head"],"native_stage_label":"target001-official-checker","process_not_created_before_this_guard":True}, "official_checker continuation exact full immutable revalidation")
    require(r["continuation_authority_revalidations"]["imported_audit"] == {"source":p["source"],"original_binding":prior["binding_identity"],"original_binding_commit":prior["binding_commit"],"zero_entry_adoption":r["original_zero_entry_adoption"],"continuation_binding":entry["binding_identity"],"continuation_commit":entry["commit"],"runtime":runtime,"providers_unchanged":True,"local_exclusive_intent_unchanged":True,"current_run_id":b["run_id"],"current_head":b["head"],"native_stage_label":"target001-imported-audit","process_not_created_before_this_guard":True}, "imported_audit continuation exact full immutable revalidation")
    require(a["schema"] == "ROOT361_ORIGINAL_NATIVE_TERMINAL_DISPOSITION_V1" and a["status"] == "TWO_SUBJECTS_QUALIFIED" and a["run_id"] == b["run_id"] and a["head"] == b["head"] and a["job_id"] == b["job_id"] and a["manifest"] == r["input_manifest"] and a["accepted_provider_compiles"] == 0 and a["accepted_provider_replays"] == 0, "Root original adoption exact run and receipt")
    require(len(matches) == 1, "one matching accepted Core row")
    require(accepted["source"] == p["source"] and accepted["object"] == p["object"] and accepted["receipt"] == CORE_EVIDENCE_PINS["original_receipt"] and accepted["status"] == r["status"] and accepted["invocations"] == 1 and accepted["mathematical_acceptance"] is True and accepted["ordered_public_audits"] == reports and accepted["proof_claim"] == r["proof_claim"], "Root full Core row exact source object receipt and audits")
    require(accepted["stages"] == {name:{key:r["stages"][name][key] for key in ("exit_code","wall_timeout","elapsed_seconds")} for name in ("compile","official_checker","imported_axiom_audit")}, "Root stage projection exact")
    require(r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED", "compile and final carriers preserved")
    require(r["compile_carrier"]["run"] == b["run_id"] and r["compile_carrier"]["head"] == b["head"] and type(r["compile_carrier"]["artifact_id"]) is int and r["compile_carrier"]["immutable_overwrite"] is False and r["compile_carrier"]["transport"]["exit_code"] == 0 and r["compile_carrier"]["transport"]["wall_timeout"] is False and r["compile_carrier"]["transport"]["package"] == r["compile_carrier"]["package"], "compile_carrier exact native run immutable upload")
    require(r["final_carrier"]["run"] == b["run_id"] and r["final_carrier"]["head"] == b["head"] and type(r["final_carrier"]["artifact_id"]) is int and r["final_carrier"]["immutable_overwrite"] is False and r["final_carrier"]["transport"]["exit_code"] == 0 and r["final_carrier"]["transport"]["wall_timeout"] is False and r["final_carrier"]["transport"]["package"] == r["final_carrier"]["package"], "final_carrier exact native run immutable upload")
    require(r["compile_carrier"]["artifact_id"] == 18441698757 and r["compile_carrier"]["package"]["git_blob"] == "03683ad2e8899698bab771d8ad67a86309663d54" and r["compile_carrier"]["package_member"] == "target001-compile.tar.gz", "original compile artifact fixed")
    require(len(preserved) == 25 and preserved["schema"] == "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1" and preserved["source"] == p["source"] and preserved["module"] == p["module"] and preserved["ordered_audits"] == names and preserved["recursive_continuation"] is False, "complete preserved25 authority remains distinct from binding12")
    require(prior == {"run_id":preserved["original_run_id"],"run_attempt":preserved["original_binding"]["run_attempt"],"head":preserved["original_head"],"job_id":preserved["original_job_id"],"binding_path":preserved["original_binding_path"],"binding_identity":preserved["original_binding_identity"],"binding_commit":preserved["original_binding_commit"],"binding_schema":preserved["original_binding"]["schema"],"summary_record":preserved["original_summary_record"],"evidence":preserved["zero_entry_evidence"],"original_native_entries":preserved["original_native_entries"],"status":preserved["original_summary_row"]["status"]}, "compact12 projection of full25 authority exact")
    require(len(preserved["original_binding"]) == 31 and preserved["original_binding"]["run_id"] == prior["run_id"] and preserved["original_binding"]["source"] == p["source"] and preserved["original_binding"]["module"] == p["module"] and preserved["original_binding"]["ordered_audits"] == names and preserved["original_binding"]["direct_project_dependency_plan"] == dependencies, "old31 binding source and original run literal")
    require(preserved["original_summary_row"]["source"] == p["source"] and preserved["original_summary_row"]["module"] == p["module"] and preserved["original_summary_row"]["status"] == "UNENTERED_INFRASTRUCTURE_STOP" and preserved["original_summary_row"]["invocations"] == 0 and preserved["original_summary_row"]["original_entry"] is None and preserved["original_native_entries"] == 0 and preserved["original_binding_run_id_preserved_as_string"] is True and preserved["original_failure_status_preserved"] is True and preserved["current_dependency_plan"] == dependencies, "old original summary and pre-entry record not collapsed")
    require(json.loads(preserved["original_create_file_arguments"]["content"]) == preserved["original_binding"] and preserved["original_create_file_arguments"]["path"] == original_path and preserved["original_create_file_arguments"]["branch"] == "main" and preserved["original_create_file_arguments"]["repository_full_name"] == "taco-jpg/p196-algorithm" and "sha" not in preserved["original_create_file_arguments"] and preserved["original_create_file_response"]["isError"] is False and preserved["original_create_file_response"]["structuredContent"] == {"commit_sha":prior["binding_commit"]}, "old binding create request is preserved exact")
    checked(preserved["original_create_file_arguments"]["content"].encode("utf-8"), prior["binding_identity"], "LiteralCore complete preserved old original binding")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "LiteralCore original complete Lean source")
    checked(r["imported_audit_source_utf8"].encode("utf-8"), r["imported_api_type_checks"]["source"], "LiteralCore original imported audit")
    checked((json.dumps(b, indent=2, ensure_ascii=False) + "\n").encode("utf-8"), entry["binding_identity"], "LiteralCore complete original binding")
    require([line.split()[1] for line in r["exact_source_utf8"].splitlines() if line.startswith("import ")] == p["imports"],
            "complete source literal imports differ")
    require(["Fusion196.VerticalStack." + line[len("#print axioms "):] for line in r["exact_source_utf8"].splitlines() if line.startswith("#print axioms ")] == names,
            "complete source literal public reports differ")
    for stage in r["stages"].values():
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "LiteralCore original process stdout")
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "LiteralCore original process stderr")
    return d

def validate_literal_core_physical_copy(original):
    """Join the completed object-only transport to the same originally accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted LiteralCore physical copy: " + label)
    p = CORE_PROVIDER_SPEC
    require(PROVIDERS["accepted_core_physical_pins"] == CORE_PHYSICAL_PINS
            and set(CORE_PHYSICAL_PINS) == {"transport", "reconstruction", "physical_readback"}
            and p["qualification"]["physical_readback"] == CORE_PHYSICAL_PINS["physical_readback"]
            and p["qualification"]["transport_receipt"] == CORE_PHYSICAL_PINS["transport"]
            and p["qualification"]["root_reconstruction"] == CORE_PHYSICAL_PINS["reconstruction"],
            "exact completed physical evidence pins differ")
    d = {name: pinned_json(pin, "LiteralCore original object physical " + name)[0]
         for name, pin in CORE_PHYSICAL_PINS.items()}
    t, reconstruction, ph = d["transport"], d["reconstruction"], d["physical_readback"]
    r, a = original["original_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == "taco-jpg/p196-algorithm"
            and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == CORE_EVIDENCE_PINS["original_receipt"]
            and type(t["original_run"]) is int and str(t["original_run"]) == a["run_id"]
            and t["original_head"] == a["head"],
            "original accepted object/source/native-run join differs")
    require(t["current_run"] == "53243349998" and t["current_attempt"] == 1
            and t["current_head"] == "0b2b0d0b5567f5c74d624e83d36b4e5808a66369"
            and t["controller"]["git_blob"] == "7696fcac6ed72e0297536d555bb918362fb71c10"
            and t["manifest"]["git_blob"] == "26ca179333e3da8c9f4bd5ad5f3c5b1a56312ead",
            "exact separate transport original execution differs")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"]
            and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"]
            and t["package_member"] == carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
            "exact original archive/package/object carrier differs")
    meta = t["artifact_metadata"]
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"]
            and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"]
            and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"]
            and meta["workflow_run"]["id"] == t["original_run"]
            and meta["workflow_run"]["head_sha"] == t["original_head"],
            "actual artifact metadata differs")
    require(all(type(t[k]) is int and t[k] == 0 for k in (
                "compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "request_retries",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False
            and [q["method"] for q in t["requests"]] == ["GET"] * 4
            and [q["status"] for q in t["requests"]] == [200, 200, 302, 200]
            and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False],
            "object-only once transport and redirect authority differs")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,
                "http_requests":4,"http_seconds":20,"maximum_chunks":64,"members":16,
                "metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":4194304,"wall_seconds":180}
            and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 4194304
            and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384
            and t["chunk_count"] == 41,
            "bounded original transport limits differ")
    require(reconstruction["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "RAW_GIT"
            and reconstruction["run"] == 53243349998 and reconstruction["job"] == 164883533066
            and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"]
            and reconstruction["receipt"] == CORE_PHYSICAL_PINS["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == CORE_EVIDENCE_PINS["original_receipt"]
            and reconstruction["root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"]
            and reconstruction["all_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["no_new_mathematical_credit"] is True,
            "Root historical reconstruction and later physical-readback boundary differ")
    chunks = reconstruction["chunks"]
    require(len(chunks) == 41 and reconstruction["frames"] == 44
            and all(q["index"] == i + 1 and q["offset"] == i * 16384
                    and q["bytes"] == min(16384, p["object"]["bytes"] - i * 16384)
                    and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None
                    for i, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["object"]["bytes"],
            "all exact ordered chunk boundaries differ")
    require(ph["schema"] == "P196_EXACT_RAW_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1"
            and ph["repository"] == "taco-jpg/p196-algorithm"
            and ph["commit"] == "8143b65a1d46ce4d813a262671a8b9257053d57c"
            and ph["path"] == "research/checkpoints/original196-literal-core-object-once-transport01/object/"
                              + p["module"].replace(".", "/") + ".olean"
            and ph["mode"] == "RAW_GIT" and ph["object"] == p["object"]
            and ph["transport_receipt"] == CORE_PHYSICAL_PINS["transport"]
            and ph["root_reconstruction"] == CORE_PHYSICAL_PINS["reconstruction"]
            and ph["original_PASS_receipt"] == CORE_EVIDENCE_PINS["original_receipt"]
            and ph["Root_adoption"] == CORE_EVIDENCE_PINS["Root_adoption"]
            and ph["all_decoded_bytes_equal"] is True and ph["proof_credit_added"] is False,
            "later complete supported physical readback differs")
    response = ph["supported_full_base64_response"]
    payload = response["structuredContent"]
    require(response["isError"] is False and payload["encoding"] == "base64"
            and payload["sha"] == p["object"]["git_blob"],
            "complete supported Git payload response differs")
    raw = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(raw, p["object"], "LiteralCore full supported physical object readback")
    require(p["transport"] == {"kind":"RAW_GIT","payload":p["object"]},
            "current exact retained RAW_GIT route differs")
    return d

def validate_causal_support_original_pass(available):
    """Validate the original fresh Support PASS; physical transport stays separate."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted CausalSupport original PASS: " + label)
    p = SUPPORT_PROVIDER_SPEC
    d = {}
    for name, pin in SUPPORT_EVIDENCE_PINS.items():
        record = PROVIDERS["accepted_support_evidence"][name]
        require(record["identity"] == pin, "complete evidence pin differs: " + name)
        checked(record["full_text"].encode("utf-8"), pin, "CausalSupport original " + name)
        d[name] = json.loads(record["full_text"])
    r, a, old, original = (d["original_receipt"], d["Root_adoption"],
                            d["original_provider_catalog"], d["original_actual_authority"])
    entry = r["original_entry"]
    b = entry["binding"]
    runtime = r["runtime_integrity_before"]
    creation = entry["creation_authority"]["original_connector_record"]
    accepted = a["accepted"]
    names = json.loads(r'''["Fusion196.VerticalStack.scan_center_pair_length","Fusion196.VerticalStack.finish_accepted_sound","Fusion196.VerticalStack.finish_accepted_complete","Fusion196.VerticalStack.stack_init_iff_vertical","Fusion196.VerticalStack.invariant_no_finish","Fusion196.VerticalStack.row_pair_prefix","Fusion196.VerticalStack.finish_causal_possible","Fusion196.VerticalStack.numeric_port_exact","Fusion196.VerticalStack.numeric_port_bounds","Fusion196.VerticalStack.semantic_pair_mem","Fusion196.VerticalStack.numeric_row_complete","Fusion196.VerticalStack.finish_numeric_causal_possible","Fusion196.VerticalStack.numeric_causal_run_bound","Fusion196.VerticalStack.two_delete_causal_lift","Fusion196.VerticalStack.causal_dead_delete_closed","Fusion196.VerticalStack.numeric_causal_run_sound","Fusion196.VerticalStack.causal_trace_numeric_complete"]''')
    reports = json.loads(r'''[{"name":"Fusion196.VerticalStack.scan_center_pair_length","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.finish_accepted_sound","axioms":["propext"]},{"name":"Fusion196.VerticalStack.finish_accepted_complete","axioms":["propext"]},{"name":"Fusion196.VerticalStack.stack_init_iff_vertical","axioms":["propext"]},{"name":"Fusion196.VerticalStack.invariant_no_finish","axioms":[]},{"name":"Fusion196.VerticalStack.row_pair_prefix","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.finish_causal_possible","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.numeric_port_exact","axioms":[]},{"name":"Fusion196.VerticalStack.numeric_port_bounds","axioms":["propext"]},{"name":"Fusion196.VerticalStack.semantic_pair_mem","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.numeric_row_complete","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.finish_numeric_causal_possible","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.numeric_causal_run_bound","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.two_delete_causal_lift","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.causal_dead_delete_closed","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.numeric_causal_run_sound","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.causal_trace_numeric_complete","axioms":["propext","Quot.sound"]}]''')
    expected_stdout = "".join("'" + q["name"] + ("' depends on axioms: [" + ", ".join(q["axioms"]) + "]\n" if q["axioms"] else "' does not depend on any axioms\n") for q in reports)
    expected_probe = "import " + p["module"] + "\n" + "".join("\n#print axioms " + name + "\n" for name in names)
    original_path = "research/checkpoints/ffba-left-tail-verified52/original_source_entries/" + p["source"]["git_blob"] + ".json"
    dependencies = [{"kind":"COPIED_EXACT_PROVIDER", "module":q["module"], "source":q["source"], "object":q["object"]} for q in (CORE_PROVIDER_SPEC, PROVIDER_SPECS[5])]
    require(PROVIDERS["accepted_pairs"] == PROVIDER_SPECS and PROVIDERS["compiled_proof_providers"] == [CORE_PROVIDER_SPEC, p, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS, "exact current accepted copy rows")
    require(available == set(q["module"] for q in PROVIDER_SPECS) | {CORE_PROVIDER_SPEC["module"]} and len(available) == 7, "available exact prior seven")
    require(set(PROVIDERS["accepted_support_evidence"]) == set(SUPPORT_EVIDENCE_PINS) == {"original_receipt", "Root_adoption", "original_provider_catalog", "original_actual_authority"}, "exact four original evidence names")
    require(old["count"] == 7 and old["accepted_pairs"] == PROVIDER_SPECS and old["compiled_proof_providers"] == [CORE_PROVIDER_SPEC], "literal old seven rows")
    require(all(old[k] == PROVIDERS[k] for k in ("authorities", "runtime", "canonical_provider_records", "original_first_eight_qualified_receipts", "accepted_core_evidence", "accepted_core_evidence_pins", "accepted_core_physical_pins")), "original runtime canonical qualifications")
    require(old["topological_order"] == [q["module"] for q in PROVIDER_SPECS] + [CORE_PROVIDER_SPEC["module"]] and old["required_union"] == 7 and old["unused_providers"] == 0, "old exact graph required union")
    require(p["module"] == "P196.VerticalStack.PrebadgeCausalSupport" and p["source"]["git_blob"] == "fd1088211e103ef6515b33f4a6dbf776a8517bca" and p["object"]["git_blob"] == "b85f91baf857030619c991c027aeb348a5ca1fa4" and p["imports"] == [CORE_PROVIDER_SPEC["module"], PROVIDER_SPECS[5]["module"]], "selected support original tuple")
    require(p["qualification"]["kind"] == "ORIGINAL_FULL_PASS_EXACT_COPY" and p["qualification"]["original_receipt"] == SUPPORT_EVIDENCE_PINS["original_receipt"] and p["qualification"]["Root_adoption"] == SUPPORT_EVIDENCE_PINS["Root_adoption"] and p["qualification"]["compiler_invocations_in_current_context"] == 0 and p["qualification"]["checker_replays_in_current_context"] == 0, "original qualification and current no-replay")
    require(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1" and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"] and r["object"] == p["object"] and r["imports"] == p["imports"], "original fresh receipt source object imports")
    require(r["status"] == r["verification_status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS" and type(r["invocations"]) is int and r["invocations"] == 1, "original full PASS one invocation")
    require(type(r["source_catalog_index"]) is int and r["source_catalog_index"] == 0 and r["original_catalog_sequence"] is None and r["record_path"] == "targets/target001.json", "original first source record")
    require(r["expected_public_theorem_audits"] == 17 and r["expected_imported_axiom_reports"] == 17 and r["expected_existing_api_type_checks"] == [], "seventeen original audits")
    require(type(r["accepted_provider_compiles"]) is int and r["accepted_provider_compiles"] == 0 and type(r["accepted_provider_replays"]) is int and r["accepted_provider_replays"] == 0 and r["provider_source_objects_unchanged"] is True, "no original provider replay")
    require(r["runtime_integrity_before"] == r["runtime_integrity_after"] and runtime["status"] == "EXACT" and runtime["standard_object_count"] == 1471, "runtime before after literal")
    require(runtime["standard_catalog"] == old["runtime"]["standard_object_catalog"] and runtime["lean_sha256"] == old["runtime"]["compiler_sha256"] and runtime["checker_identity"]["sha256"] == old["runtime"]["checker_sha256"], "same accepted runtime")
    require(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"}, "exact three process stages")
    require(type(r["stages"]["compile"]["exit_code"]) is int and r["stages"]["compile"]["exit_code"] == 0 and r["stages"]["compile"]["wall_timeout"] is False and r["stages"]["compile"]["process_created"] is True and r["stages"]["compile"]["status"] == "COLLECTED" and 0 <= r["stages"]["compile"]["elapsed_seconds"] <= 1200, "compile collected within limit")
    require(r["stages"]["compile"]["stderr"] == "", "compile empty stderr")
    require(type(r["stages"]["official_checker"]["exit_code"]) is int and r["stages"]["official_checker"]["exit_code"] == 0 and r["stages"]["official_checker"]["wall_timeout"] is False and r["stages"]["official_checker"]["process_created"] is True and r["stages"]["official_checker"]["status"] == "COLLECTED" and 0 <= r["stages"]["official_checker"]["elapsed_seconds"] <= 1200, "official_checker collected within limit")
    require(r["stages"]["official_checker"]["stderr"] == "", "official_checker empty stderr")
    require(type(r["stages"]["imported_axiom_audit"]["exit_code"]) is int and r["stages"]["imported_axiom_audit"]["exit_code"] == 0 and r["stages"]["imported_axiom_audit"]["wall_timeout"] is False and r["stages"]["imported_axiom_audit"]["process_created"] is True and r["stages"]["imported_axiom_audit"]["status"] == "COLLECTED" and 0 <= r["stages"]["imported_axiom_audit"]["elapsed_seconds"] <= 1200, "imported_axiom_audit collected within limit")
    require(r["stages"]["imported_axiom_audit"]["stderr"] == "", "imported_axiom_audit empty stderr")
    require(r["stages"]["compile"]["argv"][1:3] == ["-j1", "-o"] and r["stages"]["compile"]["argv"][-1] == p["module"].replace(".", "/") + ".lean", "original compiler exact module")
    require(r["stages"]["official_checker"]["argv"][1:] == ["-v", p["module"]] and r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n", "same object official checker")
    require(r["stages"]["imported_axiom_audit"]["argv"][1] == "-j1", "import audit same worker")
    require(r["object_versions"] == [{"stage":"compile", "identity":p["object"], "path":r["stages"]["compile"]["cwd"].rsplit("/",1)[0] + "/quarantine/" + p["source"]["git_blob"] + "/compile.olean"}] and r["compile_preserved_before_checker"] is True, "one unchanged compile object")
    require(r["inline_axiom_audit"] == r["imported_axiom_audit"] == {"passed":True, "reports":reports, "expected":names}, "both exact ordered seventeen reports")
    require(r["stages"]["compile"]["stdout"] == r["stages"]["imported_axiom_audit"]["stdout"] == expected_stdout, "both actual report streams")
    require(r["imported_audit_source_utf8"] == expected_probe and r["imported_api_type_checks"]["names"] == [] and r["imported_api_type_checks"]["command_template"] == "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS" and r["imported_api_type_checks"]["passed"] is True, "complete imported audit driver")
    require(len(original["bindings"]) == 3 and original["bindings"][0]["target_index"] == 1 and original["bindings"][0]["binding"] == b and original["bindings"][0]["path"] == original_path and original["bindings"][0]["content_identity"] == entry["binding_identity"], "exact independent original binding row")
    require(len(b) == 31 and b["schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2" and b["status"] == "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "original31 fresh schema")
    require(type(b["run_id"]) is str and b["run_id"] == "53246815478" and type(b["run_attempt"]) is int and b["run_attempt"] == 1 and b["head"] == "3fa127e42fb29965f5264de7ce8846713d6770dc" and type(b["job_id"]) is int and b["job_id"] == 164894691723, "original run numeric string and attempt")
    require(b["owner_anchor"] == 8297535583 and b["claim_marker"] == "ORIGINAL196_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_HOSTED_RESERVED" and b["workflow_id"] == 477426446 and b["workflow_path"] == ".github/workflows/original196-prebadge-fixed-correlation-three-source-current7-artifact-only.yml" and b["job_name"] == "Original196 prebadge fixed correlation three source current7 artifact-only", "historical owner and workflow do not use current globals")
    require(b["repository"] == "taco-jpg/p196-algorithm" and b["branch"] == "main" and b["module"] == p["module"] and b["source"] == p["source"] and b["ordered_audits"] == names and b["verification_scope"] == r["verification_scope"] and b["proof_claim"] == r["proof_claim"], "historical binding exact module source audits")
    require(b["provider_catalog"] == SUPPORT_EVIDENCE_PINS["original_provider_catalog"] and b["source_catalog"] == r["source_catalog"] and b["source_catalog"]["git_blob"] == "3b240a32765c160aa0df75672708bd0027394c8d" and b["manifest"] == r["input_manifest"] == original["frozen_manifest"] == a["frozen_manifest"] and b["controller"] == a["controller"] and b["controller"]["git_blob"] == "8cf523cdf9daf9f9b82c970cc92e1b3d28544e51" and r["source_commit"] == b["head"] == original["activation"], "historical manifest controller provider source catalogue")
    require(b["probe_artifact"] == 18445152009 and b["initial_context_artifact"] == 18445590423 and b["direct_project_dependency_plan"] == dependencies, "actual old artifacts and copied dependency plan")
    require(b["global_entry_path"] == original_path and b["max_original_compiler_entries"] == 1 and b["root_create_only_file_required"] is True and b["prior_http403_not_resolved_or_retried"] is True and b["fresh_dependency_policy"] == "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN", "original fresh authority gates")
    require(entry["binding_identity"]["git_blob"] == "4d2fcb5261bb148a06a946da37dfff40a42d1db5" and entry["commit"] == "0f3cdc9a154352cd7d8b5e44061f5c05e5c83c7d" and entry["binding_path"] == original_path, "exact original binding pin and commit")
    require(type(entry["source_invocations"]) is int and entry["source_invocations"] == 0 and entry["created_by_this_controller"] is False and entry["repository_write_by_runner"] is False and entry["readback_complete"] is True and entry["observed_ref"] == "main" and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN" and entry["once_only_claim_remains_held_on_any_failure"] is True, "zero before exclusive local entry")
    require(creation["source_git_blob"] == p["source"]["git_blob"] and creation["tool"] == "mcp__codex_apps__github_create_file" and creation["request"] == {"repository_full_name":"taco-jpg/p196-algorithm","branch":"main","path":original_path,"content_identity":entry["binding_identity"],"sha_argument_supplied":False} and creation["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED" and creation["response"] == {"commit_sha":entry["commit"]}, "exact original create-only connector request")
    require(entry["creation_authority"]["commit"] == entry["commit"] and entry["creation_authority"]["single_added_file_commit_verified"] is True and entry["creation_authority"]["creation_method_authority"] == "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE" and entry["creation_authority"]["HTTP_status_not_exposed_by_connector"] is True, "sole added original commit guard")
    require(original["admission"]["entries"][0] == creation and len(original["admission"]) == 7 and original["admission"]["schema"] == "FFBA_ROOT_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_ADMISSIONS_V1" and original["admission"]["run_id"] == b["run_id"] and original["admission"]["head"] == b["head"] and original["admission"]["manifest"] == b["manifest"] and len(original["admission"]["entries"]) == 3, "complete original admission independent create join")
    require(entry["resolved_project_providers_before_entry"] == [dict(x, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for x in dependencies], "both copied dependencies revalidated before original entry")
    require(r["root_original_binding_exists"] is True and r["source_entry_claim_created"] is True and r["source_entry_claim_created_by_runner"] is False and r["root_original_binding_validated"] is True and r["local_exclusive_intent_created"] is True and r["intended_source_entry_file"] == original_path and r["source_entry_claim_creation_authority"] == "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT", "actual root and local claim flags")
    require(a["schema"] == "ROOT361_PREBADGE_CAUSAL_SUPPORT_ORIGINAL_NATIVE_ADOPTION_V1" and a["status"] == "ONE_FULL_PASS_GEOMETRY_REJECTED_OBSERVATION_UNENTERED" and type(a["run"]) is int and str(a["run"]) == b["run_id"] and a["head"] == b["head"] and a["job"] == b["job_id"], "Root adoption exact one-pass disposition")
    require(accepted["module"] == p["module"] and accepted["source"] == p["source"] and accepted["object"] == p["object"] and accepted["receipt"] == SUPPORT_EVIDENCE_PINS["original_receipt"] and accepted["audits"] == 17 and accepted["imported_driver"] == r["imported_api_type_checks"]["source"], "Root accepted source object receipt driver")
    require(accepted["stage_seconds"] == {name:r["stages"][name]["elapsed_seconds"] for name in ("compile", "official_checker", "imported_axiom_audit")} and accepted["compile_carrier"] == r["compile_carrier"] and accepted["final_carrier"] == r["final_carrier"], "Root stage times and complete carriers")
    require(r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED", "original carrier preservation status")
    require(r["compile_carrier"]["run"] == b["run_id"] and r["compile_carrier"]["head"] == b["head"] and type(r["compile_carrier"]["artifact_id"]) is int and r["compile_carrier"]["immutable_overwrite"] is False and r["compile_carrier"]["transport"]["exit_code"] == 0 and r["compile_carrier"]["transport"]["wall_timeout"] is False and r["compile_carrier"]["transport"]["package"] == r["compile_carrier"]["package"], "compile_carrier immutable uploaded original")
    require(r["final_carrier"]["run"] == b["run_id"] and r["final_carrier"]["head"] == b["head"] and type(r["final_carrier"]["artifact_id"]) is int and r["final_carrier"]["immutable_overwrite"] is False and r["final_carrier"]["transport"]["exit_code"] == 0 and r["final_carrier"]["transport"]["wall_timeout"] is False and r["final_carrier"]["transport"]["package"] == r["final_carrier"]["package"], "final_carrier immutable uploaded original")
    require(r["compile_carrier"]["artifact_id"] == 18445181464 and r["compile_carrier"]["package"]["git_blob"] == "ecc4036afea92b48758d4580e2d3f5daf715dbbb" and r["compile_carrier"]["package_member"] == "target001-compile.tar.gz", "exact original compile artifact")
    require(r["final_carrier"]["artifact_id"] == 18445345928 and r["final_carrier"]["package"]["git_blob"] == "fafb2198fff83307f0b239a6b53a59e4f1a4707c" and r["final_carrier"]["package_member"] == "target001-result.tar.gz", "exact original result artifact")
    require([line.split()[1] for line in r["exact_source_utf8"].splitlines() if line.startswith("import ")] == p["imports"] and [line[len("#print axioms "):] for line in r["exact_source_utf8"].splitlines() if line.startswith("#print axioms ")] == ["scan_center_pair_length","finish_accepted_sound","finish_accepted_complete","stack_init_iff_vertical","invariant_no_finish","row_pair_prefix","finish_causal_possible","numeric_port_exact","numeric_port_bounds","semantic_pair_mem","numeric_row_complete","finish_numeric_causal_possible","numeric_causal_run_bound","two_delete_causal_lift","causal_dead_delete_closed","Fusion196.VerticalStack.numeric_causal_run_sound","Fusion196.VerticalStack.causal_trace_numeric_complete"], "literal source imports and public reports")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "CausalSupport original complete Lean source")
    checked(r["imported_audit_source_utf8"].encode("utf-8"), r["imported_api_type_checks"]["source"], "CausalSupport original imported audit")
    checked((json.dumps(b, indent=2, ensure_ascii=False) + "\n").encode("utf-8"), entry["binding_identity"], "CausalSupport complete31 original binding")
    checked(original["bindings"][0]["content_utf8"].encode("utf-8"), entry["binding_identity"], "Root complete original binding UTF8")
    for stage in r["stages"].values():
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "CausalSupport original process stdout")
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "CausalSupport original process stderr")
    return d

def validate_causal_support_physical_copy(original):
    """Join the completed bounded compressed transport to the same accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted CausalSupport physical copy: " + label)
    p = SUPPORT_PROVIDER_SPEC
    d = {name: pinned_json(pin, "CausalSupport original object physical " + name)[0]
         for name, pin in SUPPORT_PHYSICAL_PINS.items()}
    t, reconstruction, ph, descriptor = d["transport"], d["reconstruction"], d["physical_readback"], d["descriptor"]
    r, a = original["original_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    meta = t["artifact_metadata"]
    chunks = reconstruction["chunks"]
    response = ph["supported_full_base64_response"]
    payload = response["structuredContent"]
    require(PROVIDERS["accepted_support_physical_pins"] == SUPPORT_PHYSICAL_PINS and set(SUPPORT_PHYSICAL_PINS) == {"transport", "reconstruction", "physical_readback", "descriptor"} and p["qualification"]["physical_readback"] == SUPPORT_PHYSICAL_PINS["physical_readback"] and p["qualification"]["transport_receipt"] == SUPPORT_PHYSICAL_PINS["transport"] and p["qualification"]["root_reconstruction"] == SUPPORT_PHYSICAL_PINS["reconstruction"], "exact physical pins and original proof qualifier")
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1" and t["status"] == "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION" and t["repository"] == "taco-jpg/p196-algorithm" and t["source"] == p["source"] and t["object"] == p["object"] and t["Root_adoption"] == SUPPORT_EVIDENCE_PINS["Root_adoption"] and t["original_full_PASS_receipt"] == SUPPORT_EVIDENCE_PINS["original_receipt"] and type(t["original_run"]) is int and t["original_run"] == a["run"] and t["original_head"] == a["head"], "actual object-only compressed receipt")
    require(t["current_run"] == "53249243038" and t["current_attempt"] == 1 and t["current_head"] == "8e1161ab20bde69c04d690b84162a1b447a6544a" and t["controller"]["git_blob"] == "aa9a3474d13897066ef711c982bf1081c8cf875a" and t["manifest"]["git_blob"] == "9556a1ec619e17707a10b3a96e1f094b22bb7f1d", "actual separate transport execution")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"] and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"] and t["package_member"] == carrier["package_member"] and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean", "exact original donor carrier")
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"] and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"] and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"] and meta["workflow_run"]["id"] == t["original_run"] and meta["workflow_run"]["head_sha"] == t["original_head"], "complete actual artifact metadata")
    require(all(type(t[k]) is int and t[k] == 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries", "original_job_log_endpoint_reads", "repository_mutations", "request_retries", "archive_extractions_to_filesystem", "non_object_tar_file_contents_read")) and t["signed_redirect_authorization_forwarded"] is False, "zero transport proof endpoint and mutation counters")
    require([q["method"] for q in t["requests"]] == ["GET"] * 4 and [q["status"] for q in t["requests"]] == [200, 200, 302, 200] and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False] and [q["label"] for q in t["requests"]] == ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"], "exact four GET and redirect authorization")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,"http_requests":4,"http_seconds":20,"maximum_chunks":256,"members":16,"metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":16777216,"wall_seconds":180} and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 16777216 and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384 and t["chunk_count"] == 46, "unchanged bounded zlib transport limits")
    require(t["output_transport"] == {"algorithm":"zlib","kind":"BOUNDED_ZLIB_GIT","level":9,"maximum_decoded_bytes":p["object"]["bytes"] + 1,"maximum_payload_bytes":4194304,"wbits":15} and t["compressed_roundtrip_verified"] is True and t["compressed_payload"] == p["transport"]["payload"] and t["descriptor"] == SUPPORT_PHYSICAL_PINS["descriptor"], "exact compressed transport mode and roundtrip")
    require(descriptor["schema"] == "p196-exact-zlib-object-carrier-v1" and descriptor["algorithm"] == "zlib" and descriptor["byte_verification"] == "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED" and descriptor["object"] == p["object"] and descriptor["compressed"] == p["transport"]["payload"] and descriptor["original_full_PASS_receipt"] == SUPPORT_EVIDENCE_PINS["original_receipt"] and descriptor["Root_adoption"] == SUPPORT_EVIDENCE_PINS["Root_adoption"] and descriptor["original_path"] == t["extracted_member"] and descriptor["payload_path"] == "object/" + p["object"]["git_blob"] + ".olean.zlib", "descriptor exact raw and payload original provenance")
    require(reconstruction["schema"] == "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1" and reconstruction["mode"] == "BOUNDED_ZLIB_GIT" and reconstruction["run"] == 53249243038 and reconstruction["job"] == 164902428310 and reconstruction["head"] == t["current_head"] and reconstruction["object"] == p["object"] and reconstruction["compressed_payload"] == p["transport"]["payload"] and reconstruction["descriptor"] == SUPPORT_PHYSICAL_PINS["descriptor"] and reconstruction["receipt"] == SUPPORT_PHYSICAL_PINS["transport"] and reconstruction["manifest"] == t["manifest"] and reconstruction["original_receipt"] == SUPPORT_EVIDENCE_PINS["original_receipt"] and reconstruction["root_adoption"] == SUPPORT_EVIDENCE_PINS["Root_adoption"], "Root reconstructed exact original compressed transport")
    require(reconstruction["all_compressed_byte_hashes_exact"] is True and reconstruction["physical_readback_pending"] is True and reconstruction["raw_git_availability_asserted"] is False and reconstruction["no_new_mathematical_credit"] is True, "historical reconstruction availability qualification")
    require(len(chunks) == 46 and reconstruction["frames"] == 50 and all(q["index"] == i + 1 and q["offset"] == i * 16384 and q["bytes"] == min(16384, p["transport"]["payload"]["bytes"] - i * 16384) and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None for i, q in enumerate(chunks)) and sum(q["bytes"] for q in chunks) == p["transport"]["payload"]["bytes"], "all46 exact compressed chunk boundaries")
    require(ph["schema"] == "P196_EXACT_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1" and ph["repository"] == "taco-jpg/p196-algorithm" and ph["commit"] == "ab8bd0a6970add493452a4b3d2c18bc8ebaeb673" and ph["path"] == "research/checkpoints/original196-prebadge-causal-support-object-once-zlib-transport01/" + descriptor["payload_path"] and ph["mode"] == "BOUNDED_ZLIB_GIT" and ph["object"] == p["object"] and ph["physical_payload"] == p["transport"]["payload"] and ph["descriptor"] == SUPPORT_PHYSICAL_PINS["descriptor"], "later full supported compressed payload readback")
    require(ph["transport_receipt"] == SUPPORT_PHYSICAL_PINS["transport"] and ph["root_reconstruction"] == SUPPORT_PHYSICAL_PINS["reconstruction"] and ph["original_PASS_receipt"] == SUPPORT_EVIDENCE_PINS["original_receipt"] and ph["Root_adoption"] == SUPPORT_EVIDENCE_PINS["Root_adoption"] and ph["all_decoded_bytes_equal"] is True and ph["raw_git_availability_asserted"] is False and ph["proof_credit_added"] is False, "physical original receipts and no new proof credit")
    require(response["isError"] is False and payload["encoding"] == "base64" and payload["sha"] == p["transport"]["payload"]["git_blob"], "complete supported physical response wrapper")
    require(p["transport"] == {"kind":"BOUNDED_ZLIB_GIT","descriptor":SUPPORT_PHYSICAL_PINS["descriptor"],"payload":t["compressed_payload"],"maximum_decoded_bytes":p["object"]["bytes"] + 1}, "exact bounded copied route")
    compressed = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(compressed, p["transport"]["payload"], "CausalSupport full supported physical compressed readback")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(compressed, p["transport"]["maximum_decoded_bytes"])
    require(len(raw) == p["object"]["bytes"] and decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
            "bounded raw stream length/eof/trailing-data guard")
    checked(raw, p["object"], "CausalSupport full exact decompressed original object")
    return d

def validate_fixed_geometry_original_pass(available):
    """Validate only the pinned original Geometry PASS; installation remains separate."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted FixedGeometry original PASS: " + label)
    p = GEOMETRY_PROVIDER_SPEC
    require(set(PROVIDERS["accepted_geometry_evidence"]) == set(GEOMETRY_EVIDENCE_PINS)
            == {"original_receipt", "Root_adoption", "original_manifest",
                "original_provider_catalog", "original_source_catalog", "original_actual_authority"},
            "exact six complete evidence records differ")
    d = {}
    for name, pin in GEOMETRY_EVIDENCE_PINS.items():
        record = PROVIDERS["accepted_geometry_evidence"][name]
        require(set(record) == {"identity", "full_text"} and record["identity"] == pin,
                "complete evidence identity differs: " + name)
        checked(record["full_text"].encode("utf-8"), pin, "FixedGeometry original " + name)
        d[name] = json.loads(record["full_text"])
    r, a, old_m, old_p, old_s, original = (d["original_receipt"], d["Root_adoption"],
        d["original_manifest"], d["original_provider_catalog"],
        d["original_source_catalog"], d["original_actual_authority"])
    entry = r["original_entry"]
    b = entry["binding"]
    creation = entry["creation_authority"]["original_connector_record"]
    runtime = r["runtime_integrity_before"]
    names = json.loads(r'''["Fusion196.VerticalStack.PrebadgeMacroCorrelation.initialized_representative","Fusion196.VerticalStack.PrebadgeMacroCorrelation.dead_prefix_excludes","Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_no_depth_four","Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_first_scan","Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_second_scan","Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_target_depth_two","Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_depth_four","Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_input_depth_two","Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_has_no_same_macro","Fusion196.VerticalStack.PrebadgeMacroCorrelation.concrete_high_budget","Fusion196.VerticalStack.PrebadgeMacroCorrelation.low_suffix_digits"]''')
    reports = json.loads(r'''[{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.initialized_representative","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.dead_prefix_excludes","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_no_depth_four","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_first_scan","axioms":[]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_second_scan","axioms":[]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_target_depth_two","axioms":[]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_depth_four","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_input_depth_two","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_has_no_same_macro","axioms":["propext","Quot.sound"]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.concrete_high_budget","axioms":[]},{"name":"Fusion196.VerticalStack.PrebadgeMacroCorrelation.low_suffix_digits","axioms":[]}]''')
    expected_stdout = "".join("'" + q["name"] + ("' depends on axioms: [" + ", ".join(q["axioms"]) + "]\n" if q["axioms"] else "' does not depend on any axioms\n") for q in reports)
    expected_probe = "import " + p["module"] + "\n" + "".join("\n#print axioms " + name + "\n" for name in names)
    original_path = "research/checkpoints/ffba-left-tail-verified52/original_source_entries/" + p["source"]["git_blob"] + ".json"
    dependencies = [{"kind":"COPIED_EXACT_PROVIDER", "module":SUPPORT_PROVIDER_SPEC["module"],
                     "source":SUPPORT_PROVIDER_SPEC["source"], "object":SUPPORT_PROVIDER_SPEC["object"]}]
    require(PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
            and PROVIDERS["compiled_proof_providers"] == [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, p] + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS,
            "exact current nine-copy row order differs")
    require(available == set(q["module"] for q in PROVIDER_SPECS)
            | {CORE_PROVIDER_SPEC["module"], SUPPORT_PROVIDER_SPEC["module"]} and len(available) == 8,
            "exact original eight dependencies unavailable")
    require(old_p["count"] == old_p["required_union"] == 8 and old_p["unused_providers"] == 0
            and old_p["accepted_pairs"] == PROVIDER_SPECS
            and old_p["compiled_proof_providers"] == [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC]
            and old_p["topological_order"] == [q["module"] for q in PROVIDER_SPECS]
                + [CORE_PROVIDER_SPEC["module"], SUPPORT_PROVIDER_SPEC["module"]],
            "historical current8 catalogue changed")
    require(all(old_p[k] == PROVIDERS[k] for k in (
                "authorities", "runtime", "canonical_provider_records",
                "original_first_eight_qualified_receipts", "accepted_core_evidence",
                "accepted_core_evidence_pins", "accepted_core_physical_pins",
                "accepted_support_evidence", "accepted_support_evidence_pins",
                "accepted_support_physical_pins")),
            "historical copied qualification bytes changed")
    require(p["module"] == "P196.VerticalStack.PrebadgeFixedGeometry"
            and p["source"]["git_blob"] == "4cb534806f1a87b85b8fdaadb65d73cf547875f7"
            and p["object"]["git_blob"] == "5b78695071c8f72598f48129b5727e82a0891541"
            and p["imports"] == [SUPPORT_PROVIDER_SPEC["module"]],
            "exact Geometry tuple differs")
    q = p["qualification"]
    require(q["status"] == "EXACT_ORIGINAL_GEOMETRY_FULL_PASS_OBJECT_COPY"
            and q["original_receipt"] == GEOMETRY_EVIDENCE_PINS["original_receipt"]
            and q["Root_adoption"] == GEOMETRY_EVIDENCE_PINS["Root_adoption"]
            and q["original_actual_authority"] == GEOMETRY_EVIDENCE_PINS["original_actual_authority"]
            and type(q["original_native_invocations"]) is int and q["original_native_invocations"] == 1
            and type(q["current_source_compiler_invocations"]) is int and q["current_source_compiler_invocations"] == 0
            and type(q["current_checker_invocations"]) is int and q["current_checker_invocations"] == 0
            and q["no_compile"] is True and q["no_replay"] is True,
            "original qualification or no-replay boundary differs")
    require(r["schema"] == "FFBA_ROOT361_ORIGINAL_TARGET_V1"
            and r["module"] == p["module"] and r["source"] == r["source_after"] == p["source"]
            and r["object"] == p["object"] and r["imports"] == p["imports"],
            "original receipt source/object/imports differ")
    require(r["status"] == r["verification_status"] == "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
            and type(r["invocations"]) is int and r["invocations"] == 1
            and type(r["source_catalog_index"]) is int and r["source_catalog_index"] == 0
            and r["original_catalog_sequence"] is None and r["record_path"] == "targets/target001.json",
            "original full PASS and first target differ")
    require(r["expected_public_theorem_audits"] == r["expected_imported_axiom_reports"] == 11
            and r["expected_existing_api_type_checks"] == []
            and r["accepted_provider_compiles"] == r["accepted_provider_replays"] == 0
            and type(r["accepted_provider_compiles"]) is int and type(r["accepted_provider_replays"]) is int
            and r["provider_source_objects_unchanged"] is True,
            "eleven original audits or unchanged copies differ")
    require(r["runtime_integrity_before"] == r["runtime_integrity_after"]
            and runtime["status"] == "EXACT" and runtime["standard_object_count"] == 1471
            and runtime["standard_catalog"] == old_p["runtime"]["standard_object_catalog"]
            and runtime["lean_sha256"] == old_p["runtime"]["compiler_sha256"]
            and runtime["checker_identity"]["sha256"] == old_p["runtime"]["checker_sha256"]
            and old_p["runtime"] == COPY_RUNTIME
            and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
            and old_m["limits"] == PINNED_LIMITS,
            "same unchanged original runtime and limits differ")
    require(set(r["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
            "exact three process stages differ")
    for name in ("compile", "official_checker", "imported_axiom_audit"):
        stage = r["stages"][name]
        require(type(stage["exit_code"]) is int and stage["exit_code"] == 0
                and stage["wall_timeout"] is False and stage["process_created"] is True
                and stage["status"] == "COLLECTED" and 0 <= stage["elapsed_seconds"] <= 1200
                and stage["stderr"] == "", "actual successful original stage differs: " + name)
        checked(stage["stdout"].encode("utf-8"), stage["stdout_identity"], "Geometry " + name + " stdout")
        checked(stage["stderr"].encode("utf-8"), stage["stderr_identity"], "Geometry " + name + " stderr")
    require(r["stages"]["compile"]["argv"][1:3] == ["-j1", "-o"]
            and r["stages"]["compile"]["argv"][-1] == p["module"].replace(".", "/") + ".lean"
            and r["stages"]["official_checker"]["argv"][1:] == ["-v", p["module"]]
            and r["stages"]["official_checker"]["stdout"] == "replaying " + p["module"] + "\n"
            and r["stages"]["imported_axiom_audit"]["argv"][1] == "-j1",
            "original compiler/checker/imported commands differ")
    require(r["object_versions"] == [{"stage":"compile", "identity":p["object"],
                "path":r["stages"]["compile"]["cwd"].rsplit("/",1)[0] + "/quarantine/"
                    + p["source"]["git_blob"] + "/compile.olean"}]
            and r["compile_preserved_before_checker"] is True,
            "one preserved original object differs")
    require(r["inline_axiom_audit"] == r["imported_axiom_audit"]
            == {"passed":True, "reports":reports, "expected":names}
            and r["stages"]["compile"]["stdout"] == r["stages"]["imported_axiom_audit"]["stdout"] == expected_stdout,
            "both exact eleven-report streams differ")
    require(r["imported_audit_source_utf8"] == expected_probe
            and r["imported_api_type_checks"]["names"] == []
            and r["imported_api_type_checks"]["command_template"] == "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"
            and r["imported_api_type_checks"]["passed"] is True,
            "original complete imported audit differs")
    checked(r["exact_source_utf8"].encode("utf-8"), p["source"], "Geometry complete accepted source")
    checked(r["imported_audit_source_utf8"].encode("utf-8"),
            r["imported_api_type_checks"]["source"], "Geometry complete original imported audit")
    require([line.split()[1] for line in r["exact_source_utf8"].splitlines() if line.startswith("import ")] == p["imports"],
            "complete original source imports differ")
    require(set(b) == set(json.loads(r'''["schema","status","repository","branch","run_id","run_attempt","head","workflow_id","workflow_path","job_id","job_name","owner_anchor","claim_marker","manifest","controller","source_catalog","provider_catalog","module","source","ordered_audits","verification_scope","proof_claim","max_original_compiler_entries","probe_artifact","initial_context_artifact","direct_project_dependency_plan","fresh_dependency_policy","excluded_prior_sources","prior_http403_not_resolved_or_retried","root_create_only_file_required","global_entry_path"]''')) and len(b) == 31
            and b["schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            and b["status"] == "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "complete historical31 binding schema differs")
    require(type(b["run_id"]) is str and b["run_id"] == "53258409580"
            and type(b["run_attempt"]) is int and b["run_attempt"] == 1
            and b["head"] == "ba96a36ff36ec6172ab1db0a954eba2680c94753"
            and type(b["job_id"]) is int and b["job_id"] == 164931556571,
            "historical original run differs")
    require(b["owner_anchor"] == old_m["owner_anchor"] == 8297535583
            and b["claim_marker"] == old_m["claim_marker"]
            and b["workflow_path"] == old_m["workflow_path"]
            and b["job_name"] == old_m["workflow_job_name"] and b["workflow_id"] == 477500404,
            "historical owner/workflow differs")
    require(b["repository"] == old_m["repository"] == "taco-jpg/p196-algorithm"
            and b["branch"] == old_m["branch"] == "main"
            and b["module"] == r["module"] and b["source"] == r["source"]
            and b["ordered_audits"] == names and b["verification_scope"] == r["verification_scope"]
            and b["proof_claim"] == r["proof_claim"],
            "historical source binding differs")
    require(b["manifest"] == r["input_manifest"] == original["manifest"] == a["frozen_manifest"]
                == GEOMETRY_EVIDENCE_PINS["original_manifest"]
            and b["controller"] == original["controller"] == old_m["controller_identity"]
            and b["controller"]["git_blob"] == "a630febf020ce195152873143038ee231cc987ba"
            and b["source_catalog"] == r["source_catalog"] == original["catalog"]
                == old_m["source_catalog"] == GEOMETRY_EVIDENCE_PINS["original_source_catalog"]
            and b["provider_catalog"] == original["providers"] == old_m["provider_catalog"]
                == GEOMETRY_EVIDENCE_PINS["original_provider_catalog"]
            and r["source_commit"] == b["head"],
            "complete original frozen input joins differ")
    original_target = old_s["sources"][0]
    require(original_target["module"] == p["module"] and original_target["source_identity"] == p["source"]
            and original_target["imports"] == p["imports"] and original_target["exact_ordered_audit_names"] == names
            and original_target["full_source_utf8"] == r["exact_source_utf8"]
            and original_target["imported_audit_source_utf8"] == r["imported_audit_source_utf8"],
            "literal first original source-catalog row differs")
    require(b["probe_artifact"] == original["probe"]["id"] == 18449463958
            and b["initial_context_artifact"] == original["context"]["id"] == 18450041225
            and b["direct_project_dependency_plan"] == dependencies
            and b["excluded_prior_sources"] == old_m["excluded_prior_source_ids"],
            "historical artifacts/dependency/exclusion joins differ")
    require(b["global_entry_path"] == original_path and b["max_original_compiler_entries"] == 1
            and b["root_create_only_file_required"] is True
            and b["prior_http403_not_resolved_or_retried"] is True
            and b["fresh_dependency_policy"] == old_m["fresh_dependency_policy"]
                == "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "historical once-only original-entry gates differ")
    require(entry["binding_identity"]["git_blob"] == "d8b6db4dc6e0542b70492809d0c6d59700163c0d"
            and entry["commit"] == "13943c36a50d6a813c9d4eaa5ec52f55595eff79"
            and entry["binding_path"] == original_path and type(entry["source_invocations"]) is int
            and entry["source_invocations"] == 0 and entry["created_by_this_controller"] is False
            and entry["repository_write_by_runner"] is False and entry["readback_complete"] is True
            and entry["observed_ref"] == "main" and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            and entry["once_only_claim_remains_held_on_any_failure"] is True,
            "original exclusive entry custody differs")
    checked((json.dumps(b, indent=2, ensure_ascii=False) + "\n").encode("utf-8"),
            entry["binding_identity"], "Geometry complete original31 binding")
    row = original["rendered"]["files"][0]
    require(len(original["rendered"]["files"]) == 2 and row["target_index"] == 1
            and row["binding"] == b and row["path"] == original_path
            and row["content_identity"] == entry["binding_identity"],
            "independent original rendered binding differs")
    checked(row["content_utf8"].encode("utf-8"), entry["binding_identity"], "Geometry original rendered UTF8")
    require(creation == {"source_git_blob":p["source"]["git_blob"], "tool":"mcp__codex_apps__github_create_file",
                "request":{"repository_full_name":"taco-jpg/p196-algorithm", "branch":"main",
                    "path":original_path, "content_identity":entry["binding_identity"], "sha_argument_supplied":False},
                "response_disposition":"ORIGINAL_SUCCESS_RESULT_COLLECTED",
                "response":{"commit_sha":entry["commit"]}},
            "exact original create-only response differs")
    success = original["original_successes"][0]
    args = success["arguments"]
    response = success["original_response"]
    commit = success["full_creation_commit"]
    require(len(original["original_successes"]) == 2 and success["source_git_blob"] == p["source"]["git_blob"]
            and success["tool"] == creation["tool"]
            and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
            and args["repository_full_name"] == "taco-jpg/p196-algorithm" and args["branch"] == "main"
            and args["path"] == original_path and args["content"] == row["content_utf8"]
            and response["isError"] is False and response["structuredContent"]["commit_sha"] == entry["commit"],
            "actual original connector request/response differs")
    require(commit["sha"] == entry["commit"] and len(commit["files"]) == 1
            and commit["files"][0]["status"] == "added" and commit["files"][0]["filename"] == original_path
            and commit["files"][0]["sha"] == entry["binding_identity"]["git_blob"]
            and entry["creation_authority"]["commit"] == entry["commit"]
            and entry["creation_authority"]["single_added_file_commit_verified"] is True
            and entry["creation_authority"]["creation_method_authority"]
                == "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            and entry["creation_authority"]["HTTP_status_not_exposed_by_connector"] is True,
            "single added original binding commit differs")
    admission = original["rendered"]["admission"]
    require(len(admission) == 8 and admission["schema"] == "FFBA_ROOT_PREBADGE_GEOMETRY_OBSERVATION_CURRENT8_ADMISSIONS_V1"
            and admission["repository"] == b["repository"] and admission["run_id"] == b["run_id"]
            and admission["run_attempt"] == b["run_attempt"] and admission["head"] == b["head"]
            and admission["manifest"] == b["manifest"] and len(admission["entries"]) == 2
            and admission["entries"][0] == creation
            and admission["zero_entry_adoption"] == old_m["zero_entry_continuation_policy"]["pins"]["adoption"],
            "complete original mixed admission differs")
    require(original["schema"] == "P196_ROOT_CURRENT8_REPAIR_ACTUAL_AUTHORITY_V1"
            and original["run"]["id"] == a["run"] and original["run"]["head_sha"] == b["head"]
            and original["run"]["run_attempt"] == b["run_attempt"]
            and original["run"]["workflow_id"] == b["workflow_id"]
            and any(j["id"] == b["job_id"] and j["name"] == b["job_name"] for j in original["jobs"]["jobs"]),
            "actual original run/job authority differs")
    require(entry["resolved_project_providers_before_entry"]
                == [dict(x, resolution="EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED") for x in dependencies]
            and all(r[k] is True for k in ("root_original_binding_exists", "root_current_binding_exists",
                "source_entry_claim_created", "root_original_binding_validated", "local_exclusive_intent_created"))
            and r["source_entry_claim_created_by_runner"] is False and r["intended_source_entry_file"] == original_path
            and r["source_entry_claim_creation_authority"]
                == "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT",
            "actual direct-copy and original/local reservation joins differ")
    accepted = a["Geometry"]
    checks = accepted["Root_checks"]
    require(a["schema"] == "P196_ROOT_CURRENT8_ORIGINAL_GEOMETRY_PASS_OBSERVATION_OOM_V1"
            and type(a["run"]) is int and str(a["run"]) == b["run_id"]
            and a["head"] == b["head"] and a["job"] == b["job_id"]
            and a["actual_authority"] == GEOMETRY_EVIDENCE_PINS["original_actual_authority"]
            and accepted["status"] == "ORIGINAL_FULL_PASS"
            and accepted["receipt"] == GEOMETRY_EVIDENCE_PINS["original_receipt"]
            and checks["source"] == p["source"] and checks["module"] == p["module"]
            and checks["object"] == p["object"] and checks["inline_audits"] == checks["imported_audits"] == 11
            and checks["check_count"] == len(checks["checks"]) == 37
            and checks["stage_seconds"] == {name:r["stages"][name]["elapsed_seconds"] for name in r["stages"]}
            and a["accepted_provider_replays"] == 0,
            "Root exact original Geometry adoption differs")
    require(r["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
            "original compiler/result preservation differs")
    for key in ("compile_carrier", "final_carrier"):
        carrier = r[key]
        require(carrier["run"] == b["run_id"] and carrier["head"] == b["head"]
                and type(carrier["artifact_id"]) is int and carrier["immutable_overwrite"] is False
                and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
                and carrier["transport"]["package"] == carrier["package"],
                "actual original immutable carrier differs: " + key)
    require(r["compile_carrier"]["artifact_id"] == 18449418856
            and r["compile_carrier"]["package"]["git_blob"] == "27cf9bca838a52b64a18e55b950febdbfbf6f6ea"
            and r["compile_carrier"]["package_member"] == "target001-compile.tar.gz"
            and r["final_carrier"]["artifact_id"] == 18449597178,
            "exact original artifact identities differ")
    return d

def validate_fixed_geometry_physical_copy(original):
    """Join the completed object-only transport to the same originally accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted FixedGeometry physical copy: " + label)
    p = GEOMETRY_PROVIDER_SPEC
    require(PROVIDERS["accepted_geometry_physical_pins"] == GEOMETRY_PHYSICAL_PINS
            and set(GEOMETRY_PHYSICAL_PINS) == {"transport", "reconstruction", "physical_readback"}
            and p["qualification"]["physical_readback"] == GEOMETRY_PHYSICAL_PINS["physical_readback"]
            and p["qualification"]["transport_receipt"] == GEOMETRY_PHYSICAL_PINS["transport"]
            and p["qualification"]["root_reconstruction"] == GEOMETRY_PHYSICAL_PINS["reconstruction"],
            "exact completed physical evidence pins differ")
    d = {name: pinned_json(pin, "FixedGeometry original object physical " + name)[0]
         for name, pin in GEOMETRY_PHYSICAL_PINS.items()}
    t, reconstruction, ph = d["transport"], d["reconstruction"], d["physical_readback"]
    r, a = original["original_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == "taco-jpg/p196-algorithm"
            and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == GEOMETRY_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == GEOMETRY_EVIDENCE_PINS["original_receipt"]
            and type(t["original_run"]) is int and t["original_run"] == a["run"]
            and t["original_head"] == a["head"],
            "original accepted object/source/native-run join differs")
    require(t["current_run"] == "53262216098" and t["current_attempt"] == 1
            and t["current_head"] == "8f6446c571d21fa6d4fd33002bb0eefd9cd7f953"
            and t["controller"]["git_blob"] == "07efad46c42a3305408683dd0829856622682b89"
            and t["manifest"]["git_blob"] == "8d03a11d2a2699f4f7c3e59a33cf326e66573c20",
            "exact separate transport original execution differs")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"]
            and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"]
            and t["package_member"] == carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
            "exact original archive/package/object carrier differs")
    meta = t["artifact_metadata"]
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"]
            and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"]
            and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"]
            and meta["workflow_run"]["id"] == t["original_run"]
            and meta["workflow_run"]["head_sha"] == t["original_head"],
            "actual artifact metadata differs")
    require(all(type(t[k]) is int and t[k] == 0 for k in (
                "compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "request_retries",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False
            and [q["method"] for q in t["requests"]] == ["GET"] * 4
            and [q["status"] for q in t["requests"]] == [200, 200, 302, 200]
            and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False],
            "object-only once transport and redirect authority differs")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,
                "http_requests":4,"http_seconds":20,"maximum_chunks":64,"members":16,
                "metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":4194304,"wall_seconds":180}
            and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 4194304
            and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384
            and t["chunk_count"] == 46,
            "bounded original transport limits differ")
    require(reconstruction["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "RAW_GIT"
            and reconstruction["run"] == 53262216098 and reconstruction["job"] == 164943609725
            and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"]
            and reconstruction["receipt"] == GEOMETRY_PHYSICAL_PINS["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == GEOMETRY_EVIDENCE_PINS["original_receipt"]
            and reconstruction["root_adoption"] == GEOMETRY_EVIDENCE_PINS["Root_adoption"]
            and reconstruction["all_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["no_new_mathematical_credit"] is True,
            "Root historical reconstruction and later physical-readback boundary differ")
    chunks = reconstruction["chunks"]
    require(len(chunks) == 46 and reconstruction["frames"] == 49
            and all(q["index"] == i + 1 and q["offset"] == i * 16384
                    and q["bytes"] == min(16384, p["object"]["bytes"] - i * 16384)
                    and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None
                    for i, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["object"]["bytes"],
            "all exact ordered chunk boundaries differ")
    require(ph["schema"] == "P196_EXACT_OBJECT_SUPPORTED_PHYSICAL_READBACK_V1"
            and ph["repository"] == "taco-jpg/p196-algorithm"
            and ph["commit"] == "9479db578cc3a863da3d1a6319b4ef53aac09daa"
            and ph["path"] == "research/checkpoints/original196-prebadge-fixed-geometry-object-once-transport01/object/"
                              + p["module"].replace(".", "/") + ".olean"
            and ph["mode"] == "RAW_GIT" and ph["object"] == p["object"]
            and ph["transport_receipt"] == GEOMETRY_PHYSICAL_PINS["transport"]
            and ph["root_reconstruction"] == GEOMETRY_PHYSICAL_PINS["reconstruction"]
            and ph["original_PASS_receipt"] == GEOMETRY_EVIDENCE_PINS["original_receipt"]
            and ph["Root_adoption"] == GEOMETRY_EVIDENCE_PINS["Root_adoption"]
            and ph["all_decoded_bytes_equal"] is True and ph["proof_credit_added"] is False
            and ph["physical_payload"] == p["object"] and ph["descriptor"] is None
            and ph["raw_git_availability_asserted"] is True,
            "later complete supported physical readback differs")
    response = ph["supported_full_base64_response"]
    payload = response["structuredContent"]
    require(response["isError"] is False and payload["encoding"] == "base64"
            and payload["sha"] == p["object"]["git_blob"],
            "complete supported Git payload response differs")
    raw = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(raw, p["object"], "FixedGeometry full supported physical object readback")
    require(p["transport"] == {"kind":"RAW_GIT","payload":p["object"]},
            "current exact retained RAW_GIT route differs")
    return d

SOURCE_REVIEW = json.loads("{\"status\":\"CLOSED_DISTINCT_SOURCE_REVIEWS_NATIVE_PENDING\",\"selected_source_ids\":[\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\",\"ca5a0c76d6a04471f182657c7c69394b79609458\",\"207e263b691dbcfb00fc7d6e1be89e76fd9fb27d\",\"97929bfcc063a1de5e317a6a7d4f9af372fdd22a\",\"fa5a0281118cd7ccbbcf03a4e4481e144da0e73f\",\"1550b8023a09f7e263d906aa4a955ab6b0ed8a6c\"],\"fresh_repair\":{\"status\":\"CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING\",\"author\":{\"bytes\":7833,\"sha256\":\"f530e7a742497cbbf57718f0bff147a90aa880331d9bb4b9378f8ef8d75a4c33\",\"git_blob\":\"9ac067fb05579ca793d2ec0d4086dd32a6449026\"},\"INDEX\":{\"bytes\":3111,\"sha256\":\"d7f607e6b0cf7f5b3abc60952e6c3e945df0a2fe413f80eccd8fe87449a66864\",\"git_blob\":\"7accb17890359183497c2b62e2e66dab5ba00591\"},\"mandatory_route\":{\"bytes\":3886,\"sha256\":\"8f55a2d6cabbd710a9f2f673ceb492f5e6ae3ba1ade8307a79fb9837c591afbe\",\"git_blob\":\"112e23f5e733f4989d48fea378d5910d05e903d0\"},\"prior_closed_basis\":{\"status\":\"CLOSED_NATIVE_PENDING\",\"basis\":\"CLOSED_PHASE_CACHED_MEMORY_REPAIR\",\"complete_API\":{\"bytes\":1326950,\"sha256\":\"0a2315317371e5a033ba20ec605a68d6c8fb63627d152cf69f5d4dbb8fbc624f\",\"git_blob\":\"5d305ae0e4016ffd4bdc285d6d3ff12616e807c3\"}},\"Root_peer\":{\"bytes\":2646,\"sha256\":\"1a1cc3dc1dd8b2982a26a9296b016fa6306b1720f3d0ceee06c6056bbea08503\",\"git_blob\":\"bdaeef133fb64c030abb3ccb1a5351394de242da\"},\"exact_delta\":{\"bytes\":66051,\"sha256\":\"5973cccf8764bcfadaab384c0a434b713366e33f9da6f0f28a066e89edb932c0\",\"git_blob\":\"ca10a2a7b5fcd8f26c22e2951f3ce183000c07f4\"},\"source\":{\"bytes\":188073,\"sha256\":\"113356b5cecc90ece593615b0125416f52d72bd5a9b947369c80782bcc74ccd1\",\"git_blob\":\"f8291b057e50653d58ac3fdbe341bbf3b78de4cc\"}},\"unchanged_five\":{\"source_packet\":{\"AUTHOR\":{\"bytes\":15496,\"sha256\":\"d2f9c1e8fdd91097b96b765492409113b43ee8c1fd02a84b6f78c178fd57dbfb\",\"git_blob\":\"76ccf37b12644b49f1f7ec51b2484311fb732a36\"},\"complete_API\":{\"bytes\":1977356,\"sha256\":\"e8ac14a60791a6b00ef81599bd9b0c770c66440fd78d2757c4bd2422df7a47e0\",\"git_blob\":\"9a4deeb2ee9f7851ed1b8065ee83d71acc5472a9\"},\"mandatory_route\":{\"bytes\":3436,\"sha256\":\"b6a8eb95bb597c4da65f62b2d95a906db6c5bb68a4ba5e1e63a7c1bf5ae83873\",\"git_blob\":\"a1f1d6f3c1c14f39a2546570088ccd1c018bb157\"},\"INDEX\":{\"bytes\":28030,\"sha256\":\"63dd2666ab173f7d407c4312824236a2bc3f371460d700e57cffa6472caae8bf\",\"git_blob\":\"cece4a1e09e75347cc6aad781e0554853e90cfba\"}},\"Root_peer\":{\"bytes\":19613,\"sha256\":\"3b9f5fbf7d065f54a8e59cf56f6f97e56428314be34155cd89bd84baca180757\",\"git_blob\":\"fca9e4f59953d84d35242bf67305129358432762\"},\"Environment_peer\":{\"status\":\"CLOSED_UNCHANGED_NATIVE_PENDING\",\"peer\":{\"bytes\":13495,\"sha256\":\"342ffb4f8b63fa0ef17f093735b18b714781e54428d28c5cb0fc39736df47b2f\",\"git_blob\":\"f73994fd15043a2663266f54418be7f4d945a5c5\"},\"complete_API\":{\"bytes\":765231,\"sha256\":\"ca8473d6ab7954c349529d2e8959acc47b695bf5d6349e1102dafac4e96c622e\",\"git_blob\":\"a559ef11785455b589d16f09a49e8b6c2d979645\"},\"INDEX\":{\"bytes\":6011,\"sha256\":\"e1366e224920a8ca368350aa0e16fcff313231e440462f2dfa6a4568381a7b34\",\"git_blob\":\"ccce6c97e2c7a0f85fa276eaf67a0fa07da3a7fd\"}}},\"no_new_mathematical_source_bytes\":true}")

IMPORTED_DRIVERS = json.loads("{\"P196.VerticalStack.PrebadgeFixedObservationPart03\":{\"identity\":{\"bytes\":548,\"sha256\":\"8055328285c4f1c9fba7eb5e75792ea0fcecb8af65c8e2159f76955a1036093f\",\"git_blob\":\"daea53cac2fa019f90e3fadf306e3719b45cdc44\"},\"text\":\"import P196.VerticalStack.PrebadgeFixedObservationPart03\\n\\nnamespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart03Audit\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\n\\nset_option maxHeartbeats 8000000\\nset_option maxRecDepth 20000\\n\\nexample :\\n    (boundedViews 2).all (prefixCovered prefixGroups_2 2) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.prefix_coverage_2\\nend Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart03Audit\\n\"},\"P196.VerticalStack.PrebadgeFixedObservationPart04\":{\"identity\":{\"bytes\":962,\"sha256\":\"0229a9cef54dc0f20ed9213402365fe34c4c98470c2d1661ea815ce95e6d98b8\",\"git_blob\":\"2bb932d65d93910ef876d70a8dc57346eab1c194\"},\"text\":\"import P196.VerticalStack.PrebadgeFixedObservationPart04\\n\\nnamespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart04Audit\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\n\\nset_option maxHeartbeats 8000000\\nset_option maxRecDepth 20000\\n\\nexample :\\n    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_0\\n\\nexample :\\n    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_0\\n\\nexample :\\n    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_0_1\\n\\nexample :\\n    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_0_1\\n\\nend Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart04Audit\\n\"},\"P196.VerticalStack.PrebadgeFixedObservationPart05\":{\"identity\":{\"bytes\":962,\"sha256\":\"a2d637351805a96559f5c733afe7db438d1ab8f5993bdef4d1fc052b857ee47a\",\"git_blob\":\"b2a02711d2934b087fa04c2499103f66e84ff89f\"},\"text\":\"import P196.VerticalStack.PrebadgeFixedObservationPart05\\n\\nnamespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart05Audit\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\n\\nset_option maxHeartbeats 8000000\\nset_option maxRecDepth 20000\\n\\nexample :\\n    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_0\\n\\nexample :\\n    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_0\\n\\nexample :\\n    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_1_1\\n\\nexample :\\n    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_1_1\\n\\nend Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart05Audit\\n\"},\"P196.VerticalStack.PrebadgeFixedObservationPart06\":{\"identity\":{\"bytes\":962,\"sha256\":\"820a1d7ca59c353fd95c56c84cf409edef99c59ae2211803079ed78224b42590\",\"git_blob\":\"eadcf12473e266846d7a7c7d0f5ff4dc6320d10c\"},\"text\":\"import P196.VerticalStack.PrebadgeFixedObservationPart06\\n\\nnamespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart06Audit\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\n\\nset_option maxHeartbeats 8000000\\nset_option maxRecDepth 20000\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_0\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_0\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_1\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_1\\n\\nend Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart06Audit\\n\"},\"P196.VerticalStack.PrebadgeFixedObservationPart07\":{\"identity\":{\"bytes\":962,\"sha256\":\"3d55763a3d765c352593afa039b40ae69cfa2f2f76865e6bea8e3bf91dd463d6\",\"git_blob\":\"0a7fc27ea47e08480ff2f86e0b4fa1df8422deb3\"},\"text\":\"import P196.VerticalStack.PrebadgeFixedObservationPart07\\n\\nnamespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart07Audit\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\n\\nset_option maxHeartbeats 8000000\\nset_option maxRecDepth 20000\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_2\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_2\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_left_2_3\\n\\nexample :\\n    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_right_2_3\\n\\nend Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart07Audit\\n\"},\"P196.VerticalStack.PrebadgeFixedObservation\":{\"identity\":{\"bytes\":4270,\"sha256\":\"bd25c09d8adbc005037b5a4f1bff6e5b02f0218abc2846ee52dae2e557cdf855\",\"git_blob\":\"2c2e22a666a7f171f9836942130ee41c6dc79147\"},\"text\":\"import P196.VerticalStack.PrebadgeFixedObservation\\n\\nnamespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart08Audit\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\n\\nset_option maxHeartbeats 8000000\\nset_option maxRecDepth 20000\\n\\nexample : prefixGroups_0.all (suffixAgrees 0) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_0\\n\\nexample : prefixGroups_1.all (suffixAgrees 1) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_1\\n\\nexample : prefixGroups_2.all (suffixAgrees 2) = true :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.suffix_agreement_2\\n\\nexample (k : Nat) (hk : k ≤ 2)\\n    (v : CausalView) (hv : CausalViewBound k v) (z : CausalView) :\\n    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal k hk v hv z\\n\\nexample : Array (Array Nat) :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableD\\n\\nexample : Array (Array Nat) :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawTableH\\n\\nexample (table : Array (Array Nat)) (q a : Nat) : Nat :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawStep table q a\\n\\nexample (table : Array (Array Nat)) : Nat → List Nat → Nat :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawRun table\\n\\nexample (table : Array (Array Nat)) (xs : List Nat) : List Nat :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.rawMap table xs\\n\\nexample : rawMap rawTableD leftCodes = rawMap rawTableD rightCodes :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\\n\\nexample : rawMap rawTableH leftCodes = rawMap rawTableH rightCodes :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\\n\\nexample :\\n    rawRun rawTableD 1 (leftCodes ++ [44]) = 23 ∧\\n    rawRun rawTableD 1 (rightCodes ++ [44]) = 23 ∧\\n    rawRun rawTableH 1 (leftCodes ++ [44]) = 4 ∧\\n    rawRun rawTableH 1 (rightCodes ++ [44]) = 4 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\\n\\nexample (xs ys : List Nat) (badgeX badgeY : Nat) : Prop :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.CurrentObserverEquivalent xs ys badgeX badgeY\\n\\nexample :\\n    CurrentObserverEquivalent leftCodes rightCodes 44 44 :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\\n\\nexample :\\n    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\\n\\nexample (ps : List State) : Prop :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.HasSameTwoLowScans ps\\n\\nexample : HasSameTwoLowScans rightPorts :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\\n\\nexample : ¬ HasSameTwoLowScans leftPorts :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\\n\\nexample :\\n    CurrentObserverEquivalent leftCodes rightCodes 44 44 ∧\\n    (∃ ini ps, initStack ini ∧ Column ini 7 ps 9 ∧\\n      Scan (.center (some 18)) ps (.pair 2) leftPorts) ∧\\n    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) ∧\\n    CausalTrace 2 rightPorts (.full [] none) (.truncated [9,5]) ∧\\n    ¬ HasSameTwoLowScans leftPorts ∧ HasSameTwoLowScans rightPorts :=\\n  @Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\\n\\nend Fusion196.VerticalStack.PrebadgeMacroCorrelation.SplitPart08Audit\\n\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.complete_causal_relations_equal\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_D_transform_equal\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.raw_H_transform_equal\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.proper_terminal_badge\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_equal\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_input_depth_two\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.right_has_same_two_low_scans\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.left_lacks_same_two_low_scans\\n\\n#print axioms Fusion196.VerticalStack.PrebadgeMacroCorrelation.current_observer_loses_same_successor_correlation\\n\"}}")

OBSERVATION_PROVIDER_SPECS = json.loads(r'''[
  {
    "module": "P196.VerticalStack.PrebadgeFixedObservationPart01",
    "source": {
      "bytes": 21548,
      "sha256": "36c1f06f3af01da81e7f00bdd8108aa8c461ed5688921a23282c5314e8d0ea02",
      "git_blob": "6d13a73be614cf3edd6ef862d1c8379c0527b54a"
    },
    "object": {
      "bytes": 997456,
      "sha256": "18befad15c4cd3debb0b2848eca12787a804250278498c99baf05e9f8706ecf1",
      "git_blob": "e1327637d93e02ffffed8ff9ac921ae7889611f8"
    },
    "imports": [
      "P196.VerticalStack.PrebadgeFixedGeometry"
    ],
    "qualification": {
      "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
      "original_receipt": {
        "bytes": 68164,
        "sha256": "5f4b18b4f5ad8157b531d959c3139974182fba3ef8d1f982976451acdcf71e10",
        "git_blob": "8728a34c305791fbb93821b834c6b517b60b1ff8"
      },
      "Root_adoption": {
        "bytes": 17141,
        "sha256": "1859623343c775834f396a7b0a1eca5cb7d3df6340a4da90ceda5e0bb422c5b1",
        "git_blob": "302cfc58fa4726d5ad736accba9bec86efd093a5"
      },
      "original_actual_authority": {
        "bytes": 238749,
        "sha256": "78815ba94e259fd329ddf524223adf3100d4fd4580dab51126487ee55624904a",
        "git_blob": "6a5fa75ff05e7218290e1b3347c389609f06ebe7"
      },
      "original_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
      "full_imported_type_count": 44,
      "inline_axiom_report_count": 0,
      "imported_axiom_report_count": 0,
      "compiler_invocations_in_current_context": 0,
      "checker_replays_in_current_context": 0,
      "transport_receipt": {
        "bytes": 4876,
        "sha256": "d1b20f7f14dc81246fac32e8b48ff81106d69ee1c1c8ebc34fbddb7005978212",
        "git_blob": "bcc527c44e2af4b5b5e5c05f1d7633107009dba1"
      },
      "root_reconstruction": {
        "bytes": 11045,
        "sha256": "3b4b7a41702be5c4d0e34d9d13560a120500d27b8df4fcffc0752da08d80fb73",
        "git_blob": "2e122d95d9abbd9b1c524d29cf7138b2501a0d3e"
      },
      "physical_readback": {
        "bytes": 1377743,
        "sha256": "a698c949f12e65bc7df86e3b0cb10f014c2957226c8ba292ba5a14b19d45ccb7",
        "git_blob": "546e29f348487d4851ecb3920b72f9917fa1ee40"
      }
    },
    "transport": {
      "kind": "RAW_GIT",
      "payload": {
        "bytes": 997456,
        "sha256": "18befad15c4cd3debb0b2848eca12787a804250278498c99baf05e9f8706ecf1",
        "git_blob": "e1327637d93e02ffffed8ff9ac921ae7889611f8"
      }
    }
  },
  {
    "module": "P196.VerticalStack.PrebadgeFixedObservationPart02",
    "source": {
      "bytes": 60621,
      "sha256": "29f3b75990b1b673b9e0589b9c258e3cd1981ab4674131622ff9a8ba79ba71a3",
      "git_blob": "32b4f270552a366c57055b65675080e4ad76c0b0"
    },
    "object": {
      "bytes": 3349520,
      "sha256": "a6533fa80cb11784e8d8b3d6ea6f745c72d250d4e2bf380b7eb3a04fc01a9cbd",
      "git_blob": "b030d8c1946486c7cf8607ef2b19221073f6c8ab"
    },
    "imports": [
      "P196.VerticalStack.PrebadgeFixedObservationPart01"
    ],
    "qualification": {
      "kind": "ORIGINAL_FULL_PASS_EXACT_COPY",
      "original_receipt": {
        "bytes": 175273,
        "sha256": "a23cb92c814e86c511a36feefd63c3fb3baf058e0ee7089769c14df781cecb47",
        "git_blob": "2ae9fced2ce164fb0d03bed250c75e6c9ad5c409"
      },
      "Root_adoption": {
        "bytes": 17141,
        "sha256": "1859623343c775834f396a7b0a1eca5cb7d3df6340a4da90ceda5e0bb422c5b1",
        "git_blob": "302cfc58fa4726d5ad736accba9bec86efd093a5"
      },
      "original_actual_authority": {
        "bytes": 238749,
        "sha256": "78815ba94e259fd329ddf524223adf3100d4fd4580dab51126487ee55624904a",
        "git_blob": "6a5fa75ff05e7218290e1b3347c389609f06ebe7"
      },
      "original_entry_kind": "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION",
      "full_imported_type_count": 72,
      "inline_axiom_report_count": 0,
      "imported_axiom_report_count": 0,
      "compiler_invocations_in_current_context": 0,
      "checker_replays_in_current_context": 0,
      "transport_receipt": {
        "bytes": 5499,
        "sha256": "543a44159b19aee39e2770920d9ca95e2d9e9a42d32b5bb84538601141d56a68",
        "git_blob": "8d15e73b9961686bb208afffcd7050a0ae289249"
      },
      "root_reconstruction": {
        "bytes": 10016,
        "sha256": "5078d907d65f5645badc27d4d599c8696c8455ed986be8d9c74487d77c8f9bb7",
        "git_blob": "7d52441f9a1516e260e1185da96ed2f5d8aa7d70"
      },
      "physical_readback": {
        "bytes": 1150379,
        "sha256": "83ebf0a4eb3e385fea39c73c28f1c7a556614988a636a55022e5086aded7cfe8",
        "git_blob": "20eeef04e9308b07439e7de0e528ccadbf876031"
      }
    },
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "descriptor": {
        "bytes": 1065,
        "sha256": "943439252bf01318c238a29a9bacb9e6c5e550ef88a616165fb74a74fd89a4cf",
        "git_blob": "ca261eb71587ce18084e61d4c754d85d7ec9b28e"
      },
      "payload": {
        "bytes": 831906,
        "git_blob": "eaa3a76b18537fcbeafc08d00471f3c99ca3962a",
        "sha256": "cf1f2964900e82658d96225f70a03211e0e66f2ac54ba5bc2bb10973e5ec8ace"
      },
      "maximum_decoded_bytes": 3349521
    }
  }
]''')

OBSERVATION_EVIDENCE_PINS = json.loads(r'''{
  "part01_receipt": {
    "bytes": 68164,
    "sha256": "5f4b18b4f5ad8157b531d959c3139974182fba3ef8d1f982976451acdcf71e10",
    "git_blob": "8728a34c305791fbb93821b834c6b517b60b1ff8"
  },
  "part02_receipt": {
    "bytes": 175273,
    "sha256": "a23cb92c814e86c511a36feefd63c3fb3baf058e0ee7089769c14df781cecb47",
    "git_blob": "2ae9fced2ce164fb0d03bed250c75e6c9ad5c409"
  },
  "Root_adoption": {
    "bytes": 17141,
    "sha256": "1859623343c775834f396a7b0a1eca5cb7d3df6340a4da90ceda5e0bb422c5b1",
    "git_blob": "302cfc58fa4726d5ad736accba9bec86efd093a5"
  },
  "original_manifest": {
    "bytes": 103357,
    "sha256": "2c7f73448cd68de96c4f68000fb72c8c23cd9e599a2c9495291514f2bb42ae8f",
    "git_blob": "38e963a9ba98271a3b1b844b85ca792a1941a6d1"
  },
  "original_source_catalog": {
    "bytes": 246734,
    "sha256": "686210d436e119c390948bee632c4d02734ccf42cbf0d2d0373162657bf107f2",
    "git_blob": "bd9c70a150ec680c18091b5f492e4b3458cc75b9"
  },
  "original_provider_catalog": {
    "bytes": 3372075,
    "sha256": "2f22af2dc936db955a4d4e325097bdf7be1a847a73df9d2674a4a25fbe1a547a",
    "git_blob": "774c91b8bf6a5e7db6c75de95bc60833224ae321"
  },
  "original_actual_authority": {
    "bytes": 238749,
    "sha256": "78815ba94e259fd329ddf524223adf3100d4fd4580dab51126487ee55624904a",
    "git_blob": "6a5fa75ff05e7218290e1b3347c389609f06ebe7"
  },
  "original_summary": {
    "bytes": 184247,
    "sha256": "3ff81fd5ac95ea77674e4690717ab4e73afbe1c7c7186f8148a73ac1c1f774af",
    "git_blob": "a848de23c42ced2e655364be695f8f62da10651d"
  },
  "prior_manifest": {
    "bytes": 54842,
    "sha256": "c7723e6be7e2cd559bec6d0cd5d2b086d42b977fce538d3ccf6662277262a01d",
    "git_blob": "c7378919c46fcfc77e99f9de91ca6f8b74508768"
  },
  "prior_summary": {
    "bytes": 43612,
    "sha256": "c0a742f881fc02ac9910a18d03303780723432a0f35df8d9c0c31a764730dbf8",
    "git_blob": "d39bbf1ebb32b2eaf9b07136d0d00e264492682a"
  },
  "prior_adoption": {
    "bytes": 3147,
    "sha256": "5f3a97fc16b7170ce235dc335c45efb167fe37e91aaa81a00c3e951cc156878a",
    "git_blob": "64b3e271b31887451b0800fc04d4ffe6e1e12564"
  },
  "prior_binding02": {
    "bytes": 10942,
    "sha256": "9308a54ba3d859858aeb2384b65d872fb5f683e40e4e42076092d9fdd8d368a2",
    "git_blob": "9be3824c84bebd0039f89e0ffc515ea41535226e"
  }
}''')

OBSERVATION_PHYSICAL_PINS = json.loads(r'''[
  {
    "transport": {
      "bytes": 4876,
      "sha256": "d1b20f7f14dc81246fac32e8b48ff81106d69ee1c1c8ebc34fbddb7005978212",
      "git_blob": "bcc527c44e2af4b5b5e5c05f1d7633107009dba1"
    },
    "reconstruction": {
      "bytes": 11045,
      "sha256": "3b4b7a41702be5c4d0e34d9d13560a120500d27b8df4fcffc0752da08d80fb73",
      "git_blob": "2e122d95d9abbd9b1c524d29cf7138b2501a0d3e"
    },
    "physical_readback": {
      "bytes": 1377743,
      "sha256": "a698c949f12e65bc7df86e3b0cb10f014c2957226c8ba292ba5a14b19d45ccb7",
      "git_blob": "546e29f348487d4851ecb3920b72f9917fa1ee40"
    }
  },
  {
    "transport": {
      "bytes": 5499,
      "sha256": "543a44159b19aee39e2770920d9ca95e2d9e9a42d32b5bb84538601141d56a68",
      "git_blob": "8d15e73b9961686bb208afffcd7050a0ae289249"
    },
    "reconstruction": {
      "bytes": 10016,
      "sha256": "5078d907d65f5645badc27d4d599c8696c8455ed986be8d9c74487d77c8f9bb7",
      "git_blob": "7d52441f9a1516e260e1185da96ed2f5d8aa7d70"
    },
    "physical_readback": {
      "bytes": 1150379,
      "sha256": "83ebf0a4eb3e385fea39c73c28f1c7a556614988a636a55022e5086aded7cfe8",
      "git_blob": "20eeef04e9308b07439e7de0e528ccadbf876031"
    },
    "descriptor": {
      "bytes": 1065,
      "sha256": "943439252bf01318c238a29a9bacb9e6c5e550ef88a616165fb74a74fd89a4cf",
      "git_blob": "ca261eb71587ce18084e61d4c754d85d7ec9b28e"
    },
    "descriptor_physical": {
      "bytes": 2199,
      "sha256": "7e520aeebf98b28eb038d7af30b38b5e9a3fa8d420e30acff23852085c6bd073",
      "git_blob": "153cd441070df73380097fdf9815c49df753ac84"
    }
  }
]''')

OBSERVATION_TRANSPORT_EXECUTIONS = json.loads(r'''[
  {
    "run": 53285697965,
    "job": 165018499145,
    "head": "c74230487612fe5f9b3d6270fbeea1e909b739b1",
    "controller": {
      "bytes": 18589,
      "git_blob": "5d9d6bafa874eee36b006dda5e554541850b8cfe",
      "sha256": "f967ea2e89cc81b9b4b879580c31940b73a4865371b60b5ae8f09d1e6657664f"
    },
    "manifest": {
      "bytes": 2955,
      "git_blob": "aaef9b79f0a52edf2ba244d7c9ef40f867dbd1e3",
      "sha256": "b5d0781f4b197f23f134bd62c41f49dbba660c4ab6f95c314a5c9e5abf5958fb"
    },
    "chunk_count": 61,
    "frames": 64,
    "payload_commit": "0bd9ebb557dfd7dc5ec0ab7dc6edac0c9364023f",
    "payload_path": "research/checkpoints/original196-prebadge-observation-part01-object-once-transport01/object/P196/VerticalStack/PrebadgeFixedObservationPart01.olean"
  },
  {
    "run": 53285760000,
    "job": 165018710141,
    "head": "92d62931d66e95bc6b034645ed1a3ecc07b36c8b",
    "controller": {
      "bytes": 20832,
      "git_blob": "f2da74f488b47e7a445ac3e43058a3e14379e122",
      "sha256": "43115ce571f9b7af730bad35fc0031f9a431c7068d48a434f6a56ffd2227f3da"
    },
    "manifest": {
      "bytes": 3168,
      "git_blob": "ef61174c7552acb1550507294aefc804ec86dd13",
      "sha256": "e83a04da46133e2b8a06a91b9f93026dbd8fe96992175ee6f9617929775a9feb"
    },
    "chunk_count": 51,
    "frames": 55,
    "payload_commit": "0bd9ebb557dfd7dc5ec0ab7dc6edac0c9364023f",
    "payload_path": "research/checkpoints/original196-prebadge-observation-part02-object-once-zlib-transport01/object/b030d8c1946486c7cf8607ef2b19221073f6c8ab.olean.zlib",
    "descriptor_path": "research/checkpoints/original196-prebadge-observation-part02-object-once-zlib-transport01/object/PrebadgeFixedObservationPart02.carrier.json"
  }
]''')

OBSERVATION_COPY_VALIDATED = False

def validate_observation_original_pass(available):
    global OBSERVATION_COPY_VALIDATED
    OBSERVATION_COPY_VALIDATED = False
    def require(ok, why):
        if not ok:
            raise RuntimeError("Accepted Observation original copies: " + why)
    evidence = {}
    for name, pin in OBSERVATION_EVIDENCE_PINS.items():
        evidence[name], _ = pinned_json(pin, "Accepted Observation original " + name)
    r1, r2 = evidence["part01_receipt"], evidence["part02_receipt"]
    old_m, old_c, old_p = (evidence["original_manifest"], evidence["original_source_catalog"],
                           evidence["original_provider_catalog"])
    actual, summary, adoption = (evidence["original_actual_authority"], evidence["original_summary"],
                                 evidence["Root_adoption"])
    p1, p2 = OBSERVATION_PROVIDER_SPECS
    legacy = [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC]
    require(PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
            and PROVIDERS["compiled_proof_providers"] == legacy + [p1, p2] + CACHE_PROVIDER_SPECS,
            "exact current fourteen copied rows")
    require(available == set(p["module"] for p in PROVIDER_SPECS + legacy) and len(available) == 9,
            "exact nine prior copied providers")
    require(PROVIDERS["accepted_observation_evidence_pins"] == OBSERVATION_EVIDENCE_PINS,
            "complete original evidence pins")
    require(old_p["accepted_pairs"] == PROVIDER_SPECS and old_p["compiled_proof_providers"] == legacy
            and old_p["count"] == old_p["required_union"] == 9 and old_p["unused_providers"] == 0
            and old_p["topological_order"] == [p["module"] for p in PROVIDER_SPECS + legacy],
            "original nine copied context")
    for key in ("authorities", "runtime", "canonical_provider_records", "original_first_eight_qualified_receipts",
                "native_inline_providers", "donors", "accepted_core_evidence", "accepted_core_evidence_pins",
                "accepted_core_physical_pins", "accepted_support_evidence", "accepted_support_evidence_pins",
                "accepted_support_physical_pins", "accepted_geometry_evidence", "accepted_geometry_evidence_pins",
                "accepted_geometry_physical_pins"):
        require(old_p[key] == PROVIDERS[key], "literal inherited qualification " + key)
    require(old_m["provider_catalog"] == OBSERVATION_EVIDENCE_PINS["original_provider_catalog"]
            and old_m["source_catalog"] == OBSERVATION_EVIDENCE_PINS["original_source_catalog"]
            and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
            and old_m["limits"] == PINNED_LIMITS
            and old_m["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
            "original manifest runtime and catalogues")
    require(actual["schema"] == "ROOT361_OBSERVATION_CURRENT9_ACTUAL_CREATION_AND_ADMISSION_V1"
            and actual["frozen_manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
            and actual["controller"] == old_m["controller_identity"]
            and actual["source_catalog"] == old_m["source_catalog"]
            and actual["provider_catalog"] == old_m["provider_catalog"],
            "independent complete original authority")
    run = actual["run"]
    jobs = [j for j in actual["jobs"]["jobs"] if j["id"] == 164983455415]
    require(run["id"] == 53274748524 and run["run_attempt"] == 1
            and run["head_sha"] == "47e569a2d5500872e5ee693818d4e8c5ae55a970"
            and run["event"] == "push" and run["head_branch"] == "main"
            and len(jobs) == 1 and jobs[0]["run_id"] == run["id"]
            and jobs[0]["head_sha"] == run["head_sha"] and jobs[0]["name"] == old_m["workflow_job_name"],
            "actual original run and job")
    require(adoption["schema"] == "ROOT361_OBSERVATION_REPAIRED_PART01_ORIGINAL_CONTINUATIONS_NATIVE_OUTCOME_V1"
            and adoption["status"] == "TWO_FULL_NATIVE_PASS_ONE_MEASURED_MEMORY_REJECTION"
            and adoption["run"] == run["id"] and adoption["job"] == jobs[0]["id"]
            and adoption["head"] == run["head_sha"]
            and adoption["frozen_manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
            and adoption["controller"] == old_m["controller_identity"]
            and adoption["original_summary"] == OBSERVATION_EVIDENCE_PINS["original_summary"],
            "Root actual original adoption and separate summary")
    require(summary["run_id"] == str(run["id"]) and summary["head"] == run["head_sha"]
            and len(summary["targets"]) == len(old_c["sources"]) == len(actual["rendered"]["files"]) == 3
            and len(actual["original_successes"]) == 3
            and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0,
            "complete three-target original outcome context")
    admission = actual["rendered"]["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest",
                               "zero_entry_adoption", "entries"}
            and admission["schema"] == "FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1"
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == str(run["id"]) and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == run["head_sha"]
            and admission["manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
            and len(admission["entries"]) == 3
            and actual["rendered"]["repository_mutations_performed"] == 0
            and actual["rendered"]["native_processes_performed"] == 0,
            "exact original typed eight-field admission")
    begin = "<!-- FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1 -->"
    raw_admission = actual["rendered"]["raw_admission"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end)
            and json.loads(raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()) == admission,
            "complete original delimiter-bearing admission")
    for i, (provider, receipt) in enumerate(((p1, r1), (p2, r2))):
        name = "part01_receipt" if i == 0 else "part02_receipt"
        target = old_c["sources"][i]
        entry, binding = receipt["original_entry"], receipt["original_entry"]["binding"]
        row, success = actual["rendered"]["files"][i], actual["original_successes"][i]
        accepted = adoption["accepted"][i]
        expected_types = [44, 72][i]
        require(provider["source"] == target["source_identity"] == receipt["source"] == receipt["source_after"]
                and provider["module"] == target["module"] == receipt["module"]
                and provider["imports"] == target["imports"] == receipt["imports"]
                and receipt["exact_source_utf8"] == target["full_source_utf8"]
                and provider["object"] == receipt["object"],
                "exact accepted source object imports " + str(i))
        checked(receipt["exact_source_utf8"].encode(), provider["source"], "Accepted Observation source")
        q = provider["qualification"]
        require(q["kind"] == "ORIGINAL_FULL_PASS_EXACT_COPY"
                and q["original_receipt"] == OBSERVATION_EVIDENCE_PINS[name]
                and q["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
                and q["original_actual_authority"] == OBSERVATION_EVIDENCE_PINS["original_actual_authority"]
                and q["original_entry_kind"] == receipt["entry_kind"]
                and q["full_imported_type_count"] == expected_types
                and q["inline_axiom_report_count"] == q["imported_axiom_report_count"] == 0
                and q["compiler_invocations_in_current_context"] == q["checker_replays_in_current_context"] == 0,
                "literal original qualification and no current replay " + str(i))
        require(receipt["status"] == receipt["verification_status"] == PASS
                and receipt["invocations"] == 1 and receipt["accepted_provider_compiles"] == 0
                and receipt["accepted_provider_replays"] == 0
                and receipt["source_entry_claim_created"] is True
                and receipt["source_entry_claim_created_by_runner"] is False
                and receipt["root_original_binding_validated"] is True
                and receipt["local_exclusive_intent_created"] is True
                and receipt["provider_source_objects_unchanged"] is True
                and receipt["compile_preserved_before_checker"] is True
                and receipt["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
                "actual three-gate PASS and once-only entry " + str(i))
        require(receipt["input_manifest"] == OBSERVATION_EVIDENCE_PINS["original_manifest"]
                and receipt["source_catalog"] == OBSERVATION_EVIDENCE_PINS["original_source_catalog"]
                and receipt["source_catalog_index"] == i and receipt["source_commit"] == run["head_sha"]
                and receipt["verification_scope"] == target["verification_scope"]
                and receipt["proof_claim"] == target["proof_claim"],
                "original exact scope and current-run identities " + str(i))
        require(set(receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
                "all three original stage records " + str(i))
        for stage_name, stage in receipt["stages"].items():
            require(stage["status"] == "COLLECTED" and stage["process_created"] is True
                    and stage["exit_code"] == 0 and stage["wall_timeout"] is False
                    and 0 <= stage["elapsed_seconds"] <= 1200,
                    "successful original stage " + str(i) + "/" + stage_name)
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"], "Original Observation stage stream")
        require("replaying " + provider["module"] in receipt["stages"]["official_checker"]["stdout"],
                "same-module official checker " + str(i))
        require(receipt["runtime_integrity_before"]["status"] == "EXACT"
                and receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"]
                and receipt["runtime_integrity_before"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
                and receipt["runtime_integrity_before"]["standard_object_count"] == 1471
                and receipt["runtime_integrity_before"]["standard_catalog"] == old_m["standard_object_catalog"],
                "same exact original runtime " + str(i))
        require(receipt["expected_public_theorem_audits"] == receipt["expected_imported_axiom_reports"] == 0
                and receipt["inline_axiom_audit"] == audit_output(receipt["stages"]["compile"], [])
                and receipt["imported_axiom_audit"] == audit_output(receipt["stages"]["imported_axiom_audit"], [])
                and receipt["inline_axiom_audit"] == receipt["imported_axiom_audit"]
                == {"passed": True, "reports": [], "expected": []},
                "literal zero-axiom prefix qualification " + str(i))
        types = target["imported_type_check_names"]
        require(len(types) == expected_types and receipt["expected_existing_api_type_checks"] == types
                and receipt["imported_api_type_checks"] == {
                    "names": types, "command_template": "LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_ZERO_AXIOM_REPORTS",
                    "passed": True, "source": target["imported_audit_source_identity"]}
                and receipt["imported_audit_source_utf8"] == target["imported_audit_source_utf8"],
                "complete original imported type driver " + str(i))
        checked(receipt["imported_audit_source_utf8"].encode(), target["imported_audit_source_identity"],
                "Original full Observation type driver")
        require(len(receipt["object_versions"]) == 1
                and receipt["object_versions"][0]["stage"] == "compile"
                and receipt["object_versions"][0]["identity"] == provider["object"],
                "one preserved original object " + str(i))
        require(row["target_index"] == i + 1 and row["binding"] == binding
                and row["content_identity"] == entry["binding_identity"]
                and row["path"] == entry["binding_path"]
                and json.loads(row["content_utf8"]) == binding,
                "complete independently generated original binding " + str(i))
        checked(row["content_utf8"].encode(), row["content_identity"], "Original Observation binding bytes")
        creation = entry["creation_authority"]
        admitted = admission["entries"][i]
        require(success["tool"] == "mcp__codex_apps__github_create_file"
                and success["source_git_blob"] == provider["source"]["git_blob"]
                and success["arguments"]["repository_full_name"] == REPO
                and success["arguments"]["branch"] == "main"
                and success["arguments"]["path"] == row["path"]
                and success["arguments"]["content"] == row["content_utf8"]
                and "sha" not in success["arguments"]
                and success["original_response"].get("isError") is False
                and success["original_response"]["structuredContent"] == {"commit_sha": entry["commit"]},
                "original supported create-only request and response " + str(i))
        commit = success["full_creation_commit"]
        require(commit["sha"] == entry["commit"] and len(commit["parents"]) == 1
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == row["path"]
                and commit["files"][0]["status"] == "added"
                and commit["files"][0]["sha"] == row["content_identity"]["git_blob"]
                and admitted == creation["original_connector_record"]
                and admitted["request"] == {"repository_full_name": REPO, "branch": "main", "path": row["path"],
                    "content_identity": row["content_identity"], "sha_argument_supplied": False}
                and admitted["response"] == {"commit_sha": entry["commit"]}
                and admitted["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
                and creation["single_added_file_commit_verified"] is True
                and creation["commit"] == entry["commit"],
                "exact sole-added creation and admission " + str(i))
        dependency = ([{"kind": "COPIED_EXACT_PROVIDER", "module": GEOMETRY_PROVIDER_SPEC["module"],
                        "source": GEOMETRY_PROVIDER_SPEC["source"], "object": GEOMETRY_PROVIDER_SPEC["object"]}]
                      if i == 0 else [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": p1["module"],
                        "source": p1["source"], "target_index": 1, "ordered_audits": [],
                        "verification_scope": old_c["sources"][0]["verification_scope"],
                        "required_status": "REQUIRE_FULL_PASS",
                        "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}])
        path = (old_m["global_source_entry_prefix"] if i == 0 else old_m["global_continuation_entry_prefix"])
        path += "/" + provider["source"]["git_blob"] + ".json"
        expected = {"schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
            "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "repository": REPO, "branch": "main",
            "run_id": str(run["id"]), "run_attempt": 1, "head": run["head_sha"],
            "workflow_id": run["workflow_id"], "workflow_path": old_m["workflow_path"],
            "job_id": jobs[0]["id"], "job_name": old_m["workflow_job_name"],
            "owner_anchor": old_m["owner_anchor"], "claim_marker": old_m["claim_marker"],
            "manifest": OBSERVATION_EVIDENCE_PINS["original_manifest"], "controller": old_m["controller_identity"],
            "source_catalog": old_m["source_catalog"], "provider_catalog": old_m["provider_catalog"],
            "module": provider["module"], "source": provider["source"], "ordered_audits": [],
            "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": actual["probe"]["id"],
            "initial_context_artifact": actual["context"]["id"], "direct_project_dependency_plan": dependency,
            "fresh_dependency_policy": old_m["fresh_dependency_policy"], "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path}
        if i == 1:
            preserved = entry["original_run_authority"]
            compact = {"run_id": preserved["original_run_id"], "run_attempt": 1,
                "head": preserved["original_head"], "job_id": preserved["original_job_id"],
                "binding_path": preserved["original_binding_path"], "binding_identity": preserved["original_binding_identity"],
                "binding_commit": preserved["original_binding_commit"],
                "binding_schema": preserved["original_binding"]["schema"],
                "summary_record": preserved["original_summary_record"], "evidence": preserved["zero_entry_evidence"],
                "original_native_entries": 0, "status": "UNENTERED_BLOCKED"}
            expected.update(schema=old_m["zero_entry_continuation_policy"]["current_binding_schema"],
                status="ROOT_CREATE_ONLY_ZERO_ENTRY_CONTINUATION_RESERVED_FOR_THIS_RUN_ATTEMPT",
                maximum_total_selected_source_native_entries=1, original_run_authority=compact,
                recursive_continuation=False, original_global_entry_path=preserved["original_binding_path"],
                continuation_entry_path=path)
        require(binding == expected and len(binding) == [31, 36][i]
                and entry["binding_path"] == path
                and receipt["intended_source_entry_file"] == old_m["global_source_entry_prefix"] + "/" + provider["source"]["git_blob"] + ".json"
                and (i == 0 or receipt["intended_continuation_file"] == path),
                "complete original 31/36-field binding " + str(i))
        require(entry["created_by_this_controller"] is False and entry["readback_complete"] is True
                and entry["source_invocations"] == 0 and entry["repository_write_by_runner"] is False
                and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
                and entry["once_only_claim_remains_held_on_any_failure"] is True
                and summary["root_bindings"][provider["source"]["git_blob"]] == entry["commit"],
                "original before-process once-only custody " + str(i))
        require(summary["targets"][i]["source"] == provider["source"]
                and summary["targets"][i]["status"] == summary["targets"][i]["verification_status"] == PASS
                and summary["targets"][i]["invocations"] == 1
                and summary["targets"][i]["original_entry"] == entry,
                "complete original terminal summary row " + str(i))
        require(accepted["module"] == provider["module"] and accepted["source"] == provider["source"]
                and accepted["object"] == provider["object"] and accepted["receipt"] == OBSERVATION_EVIDENCE_PINS[name]
                and accepted["status"] == PASS and accepted["full_type_count"] == expected_types
                and accepted["inline_axiom_reports"] == accepted["imported_axiom_reports"] == 0
                and accepted["compile_carrier"] == receipt["compile_carrier"]
                and accepted["final_carrier"] == receipt["final_carrier"]
                and accepted["original_binding_identity"] == entry["binding_identity"]
                and accepted["original_binding_commit"] == entry["commit"],
                "Root exact accepted receipt and object join " + str(i))
        for carrier_name in ("compile_carrier", "final_carrier"):
            carrier = receipt[carrier_name]
            require(carrier["run"] == str(run["id"]) and carrier["head"] == run["head_sha"]
                    and carrier["immutable_overwrite"] is False
                    and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False
                    and carrier["transport"]["package"] == carrier["package"],
                    "both original immutable artifact carriers " + str(i) + "/" + carrier_name)
    require(r1["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
            and r2["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION",
            "actual fresh parent and sole continuation child")
    u = r2["original_entry"]["original_run_authority"]
    prior_b, prior_m, prior_s = (evidence["prior_binding02"], evidence["prior_manifest"], evidence["prior_summary"])
    require(len(u) == 25 and u["schema"] == "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1"
            and u["original_binding"] == prior_b and len(prior_b) == 31
            and u["source"] == p2["source"] and u["module"] == p2["module"] and u["ordered_audits"] == []
            and u["original_summary_row"] == prior_s["targets"][1]
            and u["original_summary_row"]["status"] == "UNENTERED_BLOCKED"
            and u["original_summary_row"]["invocations"] == 0
            and u["original_summary_row"]["original_entry"] is None
            and u["original_native_entries"] == 0 and u["recursive_continuation"] is False,
            "literal complete25 authority with original zero/null")
    require(prior_b["owner_anchor"] == prior_m["owner_anchor"] == 8297535583
            and prior_b["manifest"] == OBSERVATION_EVIDENCE_PINS["prior_manifest"]
            and prior_b["source"] == p2["source"] and prior_b["module"] == p2["module"]
            and prior_b["head"] == u["original_head"] == "b0336131d6107faf94638b482099ff9784083cdf"
            and prior_b["run_id"] == u["original_run_id"] == "53267008355"
            and u["zero_entry_evidence"]["original_manifest"] == OBSERVATION_EVIDENCE_PINS["prior_manifest"]
            and u["zero_entry_evidence"]["terminal_summary"] == OBSERVATION_EVIDENCE_PINS["prior_summary"]
            and u["zero_entry_evidence"]["adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"]
            and u["original_binding_identity"] == OBSERVATION_EVIDENCE_PINS["prior_binding02"],
            "historical owner and immutable zero-entry evidence")
    require(r2["original_zero_entry_adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"]
            and r2["original_run_id"] == "53267008355" and r2["original_run_source_native_entries"] == 0
            and r2["maximum_total_selected_source_native_entries"] == 1 and r2["recursive_continuation"] is False
            and admission["zero_entry_adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"],
            "historical zero then one actual entry without recursion")
    require(set(r2["continuation_authority_revalidations"]) == {"compile", "official_checker", "imported_audit"},
            "all three original continuation process guards")
    for stage, guard in r2["continuation_authority_revalidations"].items():
        require(guard["source"] == p2["source"] and guard["original_binding"] == u["original_binding_identity"]
                and guard["original_binding_commit"] == u["original_binding_commit"]
                and guard["zero_entry_adoption"] == OBSERVATION_EVIDENCE_PINS["prior_adoption"]
                and guard["continuation_binding"] == r2["original_entry"]["binding_identity"]
                and guard["continuation_commit"] == r2["original_entry"]["commit"]
                and guard["runtime"] == r2["runtime_integrity_before"]
                and guard["providers_unchanged"] is True and guard["local_exclusive_intent_unchanged"] is True
                and guard["current_run_id"] == str(run["id"]) and guard["current_head"] == run["head_sha"]
                and guard["process_not_created_before_this_guard"] is True,
                "exact original per-process continuation revalidation " + stage)
    resolved = r2["original_entry"]["resolved_project_providers_before_entry"]
    require(len(resolved) == 1 and resolved[0]["module"] == p1["module"]
            and resolved[0]["source"] == p1["source"] and resolved[0]["object"] == p1["object"]
            and resolved[0]["resolution"] == "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"
            and resolved[0]["original_binding_commit"] == r1["original_entry"]["commit"]
            and resolved[0]["final_local_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and resolved[0]["compile_carrier"] == r1["compile_carrier"]
            and resolved[0]["final_carrier"] == r1["final_carrier"],
            "same-run accepted Part01 dependency of original Part02")
    OBSERVATION_COPY_VALIDATED = True
    return evidence



def validate_observation_part01_physical_copy(original):
    """Join the completed object-only transport to the same originally accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted ObservationPart01 physical copy: " + label)
    require(OBSERVATION_COPY_VALIDATED is True, "original mathematical qualification precedes physical validation")
    p = OBSERVATION_PROVIDER_SPECS[0]
    execution = OBSERVATION_TRANSPORT_EXECUTIONS[0]
    require(PROVIDERS["accepted_observation_physical_pins"][0] == OBSERVATION_PHYSICAL_PINS[0]
            and set(OBSERVATION_PHYSICAL_PINS[0]) == {"transport", "reconstruction", "physical_readback"}
            and p["qualification"]["physical_readback"] == OBSERVATION_PHYSICAL_PINS[0]["physical_readback"]
            and p["qualification"]["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[0]["transport"]
            and p["qualification"]["root_reconstruction"] == OBSERVATION_PHYSICAL_PINS[0]["reconstruction"],
            "exact completed physical evidence pins differ")
    d = {name: pinned_json(pin, "ObservationPart01 original object physical " + name)[0]
         for name, pin in OBSERVATION_PHYSICAL_PINS[0].items()}
    t, reconstruction, ph = d["transport"], d["reconstruction"], d["physical_readback"]
    r, a = original["part01_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_RECOVERED_NO_PROOF_EXECUTION"
            and t["repository"] == "taco-jpg/p196-algorithm"
            and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and type(t["original_run"]) is int and t["original_run"] == a["run"]
            and t["original_head"] == a["head"],
            "original accepted object/source/native-run join differs")
    require(t["current_run"] == str(execution["run"]) and t["current_attempt"] == 1
            and t["current_head"] == execution["head"]
            and t["controller"]["git_blob"] == execution["controller"]["git_blob"]
            and t["manifest"]["git_blob"] == execution["manifest"]["git_blob"],
            "exact separate transport original execution differs")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"]
            and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"]
            and t["package_member"] == carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
            "exact original archive/package/object carrier differs")
    meta = t["artifact_metadata"]
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"]
            and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"]
            and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"]
            and meta["workflow_run"]["id"] == t["original_run"]
            and meta["workflow_run"]["head_sha"] == t["original_head"],
            "actual artifact metadata differs")
    require(all(type(t[k]) is int and t[k] == 0 for k in (
                "compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries",
                "original_job_log_endpoint_reads", "repository_mutations", "request_retries",
                "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False
            and [q["method"] for q in t["requests"]] == ["GET"] * 4
            and [q["status"] for q in t["requests"]] == [200, 200, 302, 200]
            and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False],
            "object-only once transport and redirect authority differs")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,
                "http_requests":4,"http_seconds":20,"maximum_chunks":64,"members":16,
                "metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":4194304,"wall_seconds":180}
            and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 4194304
            and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384
            and t["chunk_count"] == execution["chunk_count"],
            "bounded original transport limits differ")
    require(reconstruction["schema"] == "P196_EXACT_RAW_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "RAW_GIT"
            and reconstruction["run"] == execution["run"] and reconstruction["job"] == execution["job"]
            and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"]
            and reconstruction["receipt"] == OBSERVATION_PHYSICAL_PINS[0]["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and reconstruction["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and reconstruction["all_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["no_new_mathematical_credit"] is True,
            "Root historical reconstruction and later physical-readback boundary differ")
    chunks = reconstruction["chunks"]
    require(len(chunks) == execution["chunk_count"] and reconstruction["frames"] == execution["frames"]
            and all(q["index"] == i + 1 and q["offset"] == i * 16384
                    and q["bytes"] == min(16384, p["object"]["bytes"] - i * 16384)
                    and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None
                    for i, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["object"]["bytes"],
            "all exact ordered chunk boundaries differ")
    require(ph["schema"] == "ROOT361_EXACT_ORIGINAL_OBJECT_RAW_GIT_PHYSICAL_CUSTODY_V1"
            and ph["status"] == "FULL_PHYSICAL_READBACK_VERIFIED" and ph["repository"] == REPO
            and ph["mode"] == "RAW_GIT" and ph["source"] == p["source"] and ph["object"] == p["object"]
            and ph["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part01_receipt"]
            and ph["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and ph["transport_manifest"] == t["manifest"]
            and ph["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[0]["transport"]
            and ph["reconstruction"] == OBSERVATION_PHYSICAL_PINS[0]["reconstruction"]
            and ph["transport_run"] == execution["run"] and ph["transport_job"] == execution["job"]
            and ph["transport_head"] == execution["head"]
            and ph["physical_commit"] == execution["payload_commit"]
            and ph["physical_path"] == execution["payload_path"]
            and ph["full_base64_decoded_payload_identity"] == p["object"]
            and ph["full_decoded_identity"] == p["object"]
            and ph["all_payload_bytes_exact"] is True and ph["all_bytes_exact"] is True
            and ph["reconstruction_historical_pending_flag_preserved"] is True
            and ph["new_proof_execution"] is False and ph["original_endpoint_calls"] == 1
            and ph["binary_create_response"]["isError"] is False
            and ph["binary_create_response"]["structuredContent"] == {"sha": p["object"]["git_blob"]},
            "complete supported RAW physical custody and separate transport-log count differ")
    response = ph["full_file_readback"]
    payload = response["structuredContent"]
    require(response["isError"] is False and payload["encoding"] == "base64"
            and payload["sha"] == p["object"]["git_blob"],
            "complete supported Git payload response differs")
    raw = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(raw, p["object"], "ObservationPart01 full supported physical object readback")
    require(p["transport"] == {"kind":"RAW_GIT","payload":p["object"]},
            "current exact retained RAW_GIT route differs")
    return d


def validate_observation_part02_physical_copy(original):
    """Join the completed bounded compressed transport to the same accepted object."""
    def require(ok, label):
        if not ok:
            raise RuntimeError("Accepted ObservationPart02 physical copy: " + label)
    require(OBSERVATION_COPY_VALIDATED is True, "original mathematical qualification precedes physical validation")
    p = OBSERVATION_PROVIDER_SPECS[1]
    execution = OBSERVATION_TRANSPORT_EXECUTIONS[1]
    d = {name: pinned_json(pin, "ObservationPart02 original object physical " + name)[0]
         for name, pin in OBSERVATION_PHYSICAL_PINS[1].items()}
    t, reconstruction, ph, descriptor = d["transport"], d["reconstruction"], d["physical_readback"], d["descriptor"]
    r, a = original["part02_receipt"], original["Root_adoption"]
    carrier = r["compile_carrier"]
    meta = t["artifact_metadata"]
    chunks = reconstruction["chunks"]
    response = ph["full_file_readback"]
    payload = response["structuredContent"]
    require(PROVIDERS["accepted_observation_physical_pins"][1] == OBSERVATION_PHYSICAL_PINS[1] and set(OBSERVATION_PHYSICAL_PINS[1]) == {"transport", "reconstruction", "physical_readback", "descriptor", "descriptor_physical"} and p["qualification"]["physical_readback"] == OBSERVATION_PHYSICAL_PINS[1]["physical_readback"] and p["qualification"]["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[1]["transport"] and p["qualification"]["root_reconstruction"] == OBSERVATION_PHYSICAL_PINS[1]["reconstruction"], "exact physical pins and original proof qualifier")
    require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1" and t["status"] == "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION" and t["repository"] == "taco-jpg/p196-algorithm" and t["source"] == p["source"] and t["object"] == p["object"] and t["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"] and t["original_full_PASS_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"] and type(t["original_run"]) is int and t["original_run"] == a["run"] and t["original_head"] == a["head"], "actual object-only compressed receipt")
    require(t["current_run"] == str(execution["run"]) and t["current_attempt"] == 1 and t["current_head"] == execution["head"] and t["controller"]["git_blob"] == execution["controller"]["git_blob"] and t["manifest"]["git_blob"] == execution["manifest"]["git_blob"], "actual separate transport execution")
    require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"] and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"] and t["package_member"] == carrier["package_member"] and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean", "exact original donor carrier")
    require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"] and meta["expired"] is False and meta["size_in_bytes"] == t["outer_archive"]["bytes"] and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"] and meta["workflow_run"]["id"] == t["original_run"] and meta["workflow_run"]["head_sha"] == t["original_head"], "complete actual artifact metadata")
    require(all(type(t[k]) is int and t[k] == 0 for k in ("compiler_invocations", "checker_invocations", "provider_rebuilds", "source_entries", "original_job_log_endpoint_reads", "repository_mutations", "request_retries", "archive_extractions_to_filesystem", "non_object_tar_file_contents_read")) and t["signed_redirect_authorization_forwarded"] is False, "zero transport proof endpoint and mutation counters")
    require([q["method"] for q in t["requests"]] == ["GET"] * 4 and [q["status"] for q in t["requests"]] == [200, 200, 302, 200] and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False] and [q["label"] for q in t["requests"]] == ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"], "exact four GET and redirect authorization")
    require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,"http_requests":4,"http_seconds":20,"maximum_chunks":256,"members":16,"metadata_bytes":1048576,"signed_redirects":1,"tar_bytes":16777216,"wall_seconds":180} and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 16777216 and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384 and t["chunk_count"] == execution["chunk_count"], "unchanged bounded zlib transport limits")
    require(t["output_transport"] == {"algorithm":"zlib","kind":"BOUNDED_ZLIB_GIT","level":9,"maximum_decoded_bytes":p["object"]["bytes"] + 1,"maximum_payload_bytes":4194304,"wbits":15} and t["compressed_roundtrip_verified"] is True and t["compressed_payload"] == p["transport"]["payload"] and t["descriptor"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"], "exact compressed transport mode and roundtrip")
    require(descriptor["schema"] == "p196-exact-zlib-object-carrier-v1" and descriptor["algorithm"] == "zlib" and descriptor["byte_verification"] == "ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED" and descriptor["object"] == p["object"] and descriptor["compressed"] == p["transport"]["payload"] and descriptor["original_full_PASS_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"] and descriptor["Root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"] and descriptor["original_path"] == t["extracted_member"] and descriptor["payload_path"] == "object/" + p["object"]["git_blob"] + ".olean.zlib", "descriptor exact raw and payload original provenance")
    require(reconstruction["schema"] == "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1" and reconstruction["mode"] == "BOUNDED_ZLIB_GIT" and reconstruction["run"] == execution["run"] and reconstruction["job"] == execution["job"] and reconstruction["head"] == t["current_head"] and reconstruction["object"] == p["object"] and reconstruction["compressed_payload"] == p["transport"]["payload"] and reconstruction["descriptor"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"] and reconstruction["receipt"] == OBSERVATION_PHYSICAL_PINS[1]["transport"] and reconstruction["manifest"] == t["manifest"] and reconstruction["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"] and reconstruction["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"], "Root reconstructed exact original compressed transport")
    require(reconstruction["all_compressed_byte_hashes_exact"] is True and reconstruction["physical_readback_pending"] is True and reconstruction["raw_git_availability_asserted"] is False and reconstruction["no_new_mathematical_credit"] is True, "historical reconstruction availability qualification")
    require(len(chunks) == execution["chunk_count"] and reconstruction["frames"] == execution["frames"] and all(q["index"] == i + 1 and q["offset"] == i * 16384 and q["bytes"] == min(16384, p["transport"]["payload"]["bytes"] - i * 16384) and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None for i, q in enumerate(chunks)) and sum(q["bytes"] for q in chunks) == p["transport"]["payload"]["bytes"], "all46 exact compressed chunk boundaries")
    require(ph["schema"] == "ROOT361_EXACT_ORIGINAL_OBJECT_ZLIB_GIT_PHYSICAL_CUSTODY_V1"
            and ph["status"] == "FULL_PHYSICAL_READBACK_VERIFIED" and ph["repository"] == REPO
            and ph["mode"] == "BOUNDED_ZLIB_GIT" and ph["source"] == p["source"] and ph["object"] == p["object"]
            and ph["original_receipt"] == OBSERVATION_EVIDENCE_PINS["part02_receipt"]
            and ph["root_adoption"] == OBSERVATION_EVIDENCE_PINS["Root_adoption"]
            and ph["transport_manifest"] == t["manifest"]
            and ph["transport_receipt"] == OBSERVATION_PHYSICAL_PINS[1]["transport"]
            and ph["reconstruction"] == OBSERVATION_PHYSICAL_PINS[1]["reconstruction"]
            and ph["transport_run"] == execution["run"] and ph["transport_job"] == execution["job"]
            and ph["transport_head"] == execution["head"]
            and ph["physical_commit"] == execution["payload_commit"]
            and ph["physical_path"] == execution["payload_path"]
            and ph["full_base64_decoded_payload_identity"] == p["transport"]["payload"]
            and ph["compressed_payload"] == p["transport"]["payload"]
            and ph["descriptor"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"]
            and ph["descriptor_path"] == execution["descriptor_path"]
            and ph["original_uncompressed_object"] == p["object"]
            and ph["all_payload_bytes_exact"] is True
            and ph["reconstruction_historical_pending_flag_preserved"] is True
            and ph["new_proof_execution"] is False and ph["original_endpoint_calls"] == 1
            and ph["original_transport_bounded_decompression_roundtrip_verified"] is True
            and ph["raw_git_availability_asserted"] is False
            and ph["future_provider_gate_must_repeat_bounded_decompression"] is True
            and ph["binary_create_response"]["isError"] is False
            and ph["binary_create_response"]["structuredContent"] == {"sha": p["transport"]["payload"]["git_blob"]},
            "complete supported zlib physical custody and separate transport-log count differ")
    dp = d["descriptor_physical"]
    dr = dp["full_response"]
    require(dp["physical_commit"] == execution["payload_commit"]
            and dp["path"] == execution["descriptor_path"]
            and dp["expected"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"]
            and dp["all_bytes_exact"] is True and dr["isError"] is False
            and dr["structuredContent"]["encoding"] == "utf-8"
            and dr["structuredContent"]["sha"] == OBSERVATION_PHYSICAL_PINS[1]["descriptor"]["git_blob"]
            and json.loads(dr["structuredContent"]["content"]) == descriptor,
            "complete descriptor physical readback differs")
    checked(dr["structuredContent"]["content"].encode(), OBSERVATION_PHYSICAL_PINS[1]["descriptor"],
            "ObservationPart02 exact physical descriptor text")
    require(response["isError"] is False and payload["encoding"] == "base64" and payload["sha"] == p["transport"]["payload"]["git_blob"], "complete supported physical response wrapper")
    require(p["transport"] == {"kind":"BOUNDED_ZLIB_GIT","descriptor":OBSERVATION_PHYSICAL_PINS[1]["descriptor"],"payload":t["compressed_payload"],"maximum_decoded_bytes":p["object"]["bytes"] + 1}, "exact bounded copied route")
    compressed = base64.b64decode("".join(payload["content"].split()), validate=True)
    checked(compressed, p["transport"]["payload"], "ObservationPart02 full supported physical compressed readback")
    decoder = zlib.decompressobj()
    raw = decoder.decompress(compressed, p["transport"]["maximum_decoded_bytes"])
    require(len(raw) == p["object"]["bytes"] and decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
            "bounded raw stream length/eof/trailing-data guard")
    checked(raw, p["object"], "ObservationPart02 full exact decompressed original object")
    return d


def validate_observation_cache_original_pass(available):
    global CACHE_COPY_VALIDATED
    CACHE_COPY_VALIDATED = False
    def require(ok, why):
        if not ok:
            raise RuntimeError("Accepted Observation cache originals: " + why)
    values = {}
    for name, pin in CACHE_EVIDENCE_PINS.items():
        values[name], _ = pinned_json(pin, "Original cache " + name)
    old_m, old_c, old_p = (values["original_manifest"], values["original_source_catalog"],
                           values["original_provider_catalog"])
    actual, summary, adoption, terminal = (values["original_actual_authority"], values["original_summary"],
                                           values["Root_adoption"], values["terminal_metadata"])
    legacy = [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS
    require(OBSERVATION_COPY_VALIDATED is True
        and PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
        and PROVIDERS["compiled_proof_providers"] == legacy + CACHE_PROVIDER_SPECS
        and len(CACHE_PROVIDER_SPECS) == 3
        and available == set(p["module"] for p in PROVIDER_SPECS + legacy) and len(available) == 11
        and PROVIDERS["accepted_cache_evidence_pins"] == CACHE_EVIDENCE_PINS,
        "exact eleven qualified prior rows and three appended cache rows")
    require(old_p["accepted_pairs"] == PROVIDER_SPECS and old_p["compiled_proof_providers"] == legacy
        and old_p["count"] == old_p["required_union"] == 11 and old_p["unused_providers"] == 0
        and old_p["topological_order"] == [p["module"] for p in PROVIDER_SPECS + legacy],
        "complete original eleven-copy context")
    for key in ("authorities", "runtime", "canonical_provider_records", "original_first_eight_qualified_receipts",
                "native_inline_providers", "donors", "accepted_core_evidence", "accepted_core_evidence_pins",
                "accepted_core_physical_pins", "accepted_support_evidence", "accepted_support_evidence_pins",
                "accepted_support_physical_pins", "accepted_geometry_evidence", "accepted_geometry_evidence_pins",
                "accepted_geometry_physical_pins", "accepted_observation_evidence_pins",
                "accepted_observation_physical_pins"):
        require(old_p[key] == PROVIDERS[key], "literal historical qualification " + key)
    require(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and old_m["provider_catalog"] == CACHE_EVIDENCE_PINS["original_provider_catalog"]
        and old_m["source_catalog"] == CACHE_EVIDENCE_PINS["original_source_catalog"]
        and old_m["runtime"] == PINNED_RUNTIME and old_m["checker"] == PINNED_CHECKER
        and old_m["limits"] == PINNED_LIMITS
        and old_m["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
        "original frozen runtime and catalogues")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    require(run["id"] == 53289231420 and run["run_attempt"] == 1
        and run["head_sha"] == "c43b092c34bf1503655bd602b5e5d11b527b65b3"
        and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["path"] == old_m["workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1,
        "completed original nine-source run")
    job = jobs["jobs"][0]
    require(job["id"] == 165029610100 and job["run_id"] == run["id"] and job["head_sha"] == run["head_sha"]
        and job["name"] == old_m["workflow_job_name"] and job["status"] == "completed"
        and job["conclusion"] == "failure" and artifacts["total_count"] == len(artifacts["artifacts"]),
        "completed original job and complete artifact metadata")
    require(actual["schema"] == "ROOT361_OBSERVATION9_ACTUAL_CREATION_AND_ADMISSION_V1"
        and actual["frozen_manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
        and actual["controller"] == old_m["controller_identity"]
        and actual["source_catalog"] == old_m["source_catalog"]
        and actual["provider_catalog"] == old_m["provider_catalog"]
        and actual["run"]["id"] == run["id"] and actual["run"]["head_sha"] == run["head_sha"]
        and actual["run"]["workflow_id"] == run["workflow_id"] and actual["run"]["run_attempt"] == 1
        and actual["source_creations"] == 9 and actual["compile_claims"] == 0,
        "independent original creation authority")
    require(adoption["schema"] == "ROOT361_OBSERVATION9_ORIGINAL_RESULT_ADOPTION_V1"
        and adoption["status"] == "THREE_CACHE_MODULES_ACCEPTED_ONE_STACK_FAILURE_FIVE_UNENTERED"
        and adoption["run"] == run["id"] and adoption["job"] == job["id"] and adoption["head"] == run["head_sha"]
        and adoption["manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
        and adoption["controller"] == old_m["controller_identity"]
        and adoption["source_catalog"] == old_m["source_catalog"]
        and adoption["original_final_summary"] == CACHE_EVIDENCE_PINS["original_summary"]
        and adoption["accepted_provider_compiles"] == adoption["accepted_provider_replays"] == 0
        and adoption["all_nine_original_bindings_remain_held"] is True
        and len(adoption["accepted"]) == 3 and len(adoption["unentered"]) == 5,
        "complete Root three-cache adoption")
    require(summary["run_id"] == str(run["id"]) and summary["head"] == run["head_sha"]
        and len(summary["targets"]) == len(old_c["sources"]) == len(actual["rendered"]["files"]) == 9
        and len(actual["original_successes"]) == 9
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0,
        "complete original nine-target outcome context")
    admission = actual["rendered"]["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
        and admission["schema"] == "FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1"
        and admission["repository"] == REPO and type(admission["run_id"]) is str
        and admission["run_id"] == str(run["id"]) and type(admission["run_attempt"]) is int
        and admission["run_attempt"] == 1 and admission["head"] == run["head_sha"]
        and admission["manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
        and len(admission["entries"]) == 9
        and actual["rendered"]["repository_mutations_performed"] == actual["rendered"]["native_processes_performed"] == 0,
        "exact original seven-field nine-entry admission")
    begin = "<!-- FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1 -->"
    raw_admission = actual["rendered"]["raw_admission"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
        and raw_admission.index(begin) < raw_admission.index(end)
        and json.loads(raw_admission.split(begin, 1)[1].split(end, 1)[0].strip()) == admission,
        "literal original delimiter-bearing admission")
    receipts = [values["cache_terminal_receipt"], values["cache_middle_receipt"], values["cache_start_receipt"]]
    receipt_names = ["cache_terminal_receipt", "cache_middle_receipt", "cache_start_receipt"]
    for i, (provider, receipt) in enumerate(zip(CACHE_PROVIDER_SPECS, receipts)):
        target, accepted = old_c["sources"][i], adoption["accepted"][i]
        entry, binding = receipt["original_entry"], receipt["original_entry"]["binding"]
        row, success = actual["rendered"]["files"][i], actual["original_successes"][i]
        types = [b["qualified_name"] for b in target["imported_type_bindings"]]
        audits = target["exact_ordered_audit_names"]
        imported = target["exact_ordered_imported_audit_names"]
        q = provider["qualification"]
        require(provider["module"] == target["module"] == receipt["module"]
            and provider["source"] == target["source_identity"] == receipt["source"] == receipt["source_after"]
            and provider["imports"] == target["imports"] == receipt["imports"]
            and provider["object"] == receipt["object"]
            and receipt["exact_source_utf8"] == target["full_source_utf8"],
            "same original source object and imports " + str(i))
        checked(receipt["exact_source_utf8"].encode(), provider["source"], "Original accepted cache source")
        require(q["kind"] == "ORIGINAL_FULL_PASS_EXACT_COPY"
            and q["original_receipt"] == CACHE_EVIDENCE_PINS[receipt_names[i]]
            and q["Root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"]
            and q["original_actual_authority"] == CACHE_EVIDENCE_PINS["original_actual_authority"]
            and q["original_entry_kind"] == "FRESH_ORIGINAL"
            and q["full_imported_type_count"] == [73, 148, 274][i] == len(types)
            and q["inline_axiom_report_count"] == len(audits) == [0, 0, 3][i]
            and q["imported_axiom_report_count"] == len(imported) == [0, 0, 3][i]
            and q["compiler_invocations_in_current_context"] == q["checker_replays_in_current_context"] == 0,
            "literal original scope and zero current replay " + str(i))
        require(receipt["status"] == receipt["verification_status"] == PASS and receipt["invocations"] == 1
            and receipt["accepted_provider_compiles"] == receipt["accepted_provider_replays"] == 0
            and receipt["source_entry_claim_created"] is True
            and receipt["source_entry_claim_created_by_runner"] is False
            and receipt["root_original_binding_validated"] is True and receipt["local_exclusive_intent_created"] is True
            and receipt["provider_source_objects_unchanged"] is True
            and receipt["compile_preserved_before_checker"] is True
            and receipt["transport_status"] == "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED",
            "actual three gates and sole original compiler entry " + str(i))
        require(receipt["input_manifest"] == CACHE_EVIDENCE_PINS["original_manifest"]
            and receipt["source_catalog"] == CACHE_EVIDENCE_PINS["original_source_catalog"]
            and receipt["source_catalog_index"] == i and receipt["source_commit"] == run["head_sha"]
            and receipt["original_catalog_sequence"] is None
            and receipt["verification_scope"] == target["verification_scope"]
            and receipt["proof_claim"] == target["proof_claim"] and "entry_kind" not in receipt,
            "original fresh receipt schema and scope " + str(i))
        require(set(receipt["stages"]) == {"compile", "official_checker", "imported_axiom_audit"},
            "three original native stage records " + str(i))
        for stage_name, stage in receipt["stages"].items():
            require(stage["status"] == "COLLECTED" and stage["process_created"] is True
                and stage["exit_code"] == 0 and stage["wall_timeout"] is False
                and 0 <= stage["elapsed_seconds"] <= 1200, "successful original stage " + str(i) + "/" + stage_name)
            for stream in ("stdout", "stderr"):
                checked(stage[stream].encode(), stage[stream + "_identity"], "Original cache native stream")
        require("replaying " + provider["module"] in receipt["stages"]["official_checker"]["stdout"],
            "same original module official checker " + str(i))
        require(receipt["runtime_integrity_before"] == receipt["runtime_integrity_after"]
            and receipt["runtime_integrity_before"]["status"] == "EXACT"
            and receipt["runtime_integrity_before"]["lean_sha256"] == PINNED_RUNTIME["lean_binary_sha256"]
            and receipt["runtime_integrity_before"]["standard_object_count"] == 1471
            and receipt["runtime_integrity_before"]["standard_catalog"] == old_m["standard_object_catalog"],
            "same original runtime " + str(i))
        require(receipt["expected_public_theorem_audits"] == len(audits)
            and receipt["expected_imported_axiom_reports"] == len(imported)
            and receipt["inline_axiom_audit"] == audit_output(receipt["stages"]["compile"], audits)
            and receipt["imported_axiom_audit"] == audit_output(receipt["stages"]["imported_axiom_audit"], imported)
            and receipt["inline_axiom_audit"]["passed"] is True
            and receipt["imported_axiom_audit"]["passed"] is True,
            "exact original ordered inline and imported axiom reports " + str(i))
        require(receipt["expected_existing_api_type_checks"] == types and target["imported_type_check_names"] == []
            and receipt["imported_api_type_checks"] == {
                "names": types, "command_template": "LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_AND_EXACT_ORDERED_AXIOM_REPORTS",
                "passed": True, "source": target["imported_audit_source_identity"]}
            and receipt["imported_audit_source_utf8"] == target["imported_audit_source_utf8"],
            "full typed-driver assertions, distinct from empty check whitelist " + str(i))
        checked(receipt["imported_audit_source_utf8"].encode(), target["imported_audit_source_identity"],
            "Original complete cache typed driver")
        require(len(receipt["object_versions"]) == 1 and receipt["object_versions"][0]["stage"] == "compile"
            and receipt["object_versions"][0]["identity"] == provider["object"], "one exact original object " + str(i))
        if i == 0:
            parent = OBSERVATION_PROVIDER_SPECS[1]
            plan = [{"kind": "COPIED_EXACT_PROVIDER", "module": parent["module"],
                     "source": parent["source"], "object": parent["object"]}]
        else:
            parent = CACHE_PROVIDER_SPECS[i - 1]
            old_parent = old_c["sources"][i - 1]
            plan = [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
                     "source": parent["source"], "target_index": i,
                     "ordered_audits": old_parent["exact_ordered_audit_names"],
                     "verification_scope": old_parent["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                     "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]
        expected_binding = {
            "schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
            "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT", "repository": REPO, "branch": "main",
            "run_id": str(run["id"]), "run_attempt": 1, "head": run["head_sha"], "workflow_id": run["workflow_id"],
            "workflow_path": old_m["workflow_path"], "job_id": job["id"], "job_name": old_m["workflow_job_name"],
            "owner_anchor": old_m["owner_anchor"], "claim_marker": old_m["claim_marker"],
            "manifest": CACHE_EVIDENCE_PINS["original_manifest"], "controller": old_m["controller_identity"],
            "source_catalog": old_m["source_catalog"], "provider_catalog": old_m["provider_catalog"],
            "module": provider["module"], "source": provider["source"], "ordered_audits": audits,
            "verification_scope": target["verification_scope"], "proof_claim": target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": actual["probe"]["id"],
            "initial_context_artifact": actual["context"]["id"], "direct_project_dependency_plan": plan,
            "fresh_dependency_policy": old_m["fresh_dependency_policy"],
            "excluded_prior_sources": old_m["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"}
        require(len(binding) == 31 and binding == expected_binding
            and type(binding["run_id"]) is str and type(binding["run_attempt"]) is int
            and target["entry_kind"] == "FRESH_ORIGINAL" and target["original_catalog_sequence"] is None,
            "complete original thirty-one-field fresh binding " + str(i))
        require(row["target_index"] == i + 1 and row["binding"] == binding
            and row["content_identity"] == entry["binding_identity"] and row["path"] == entry["binding_path"]
            and json.loads(row["content_utf8"]) == binding, "independent original binding content " + str(i))
        checked(row["content_utf8"].encode(), row["content_identity"], "Original cache binding bytes")
        admitted = admission["entries"][i]
        require(success["tool"] == "mcp__codex_apps__github_create_file"
            and success["source_git_blob"] == provider["source"]["git_blob"]
            and success["arguments"]["repository_full_name"] == REPO and success["arguments"]["branch"] == "main"
            and success["arguments"]["path"] == row["path"] and success["arguments"]["content"] == row["content_utf8"]
            and "sha" not in success["arguments"] and success["original_response"].get("isError") is False
            and success["original_response"]["structuredContent"] == {"commit_sha": entry["commit"]},
            "original supported create-only request and success " + str(i))
        commit = success["full_creation_commit"]
        require(commit["sha"] == entry["commit"] and len(commit["parents"]) == 1 and len(commit["files"]) == 1
            and commit["files"][0]["filename"] == row["path"] and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == row["content_identity"]["git_blob"]
            and admitted == entry["creation_authority"]["original_connector_record"]
            and admitted["source_git_blob"] == provider["source"]["git_blob"]
            and admitted["tool"] == "mcp__codex_apps__github_create_file"
            and admitted["request"] == {"repository_full_name": REPO, "branch": "main", "path": row["path"],
                "content_identity": row["content_identity"], "sha_argument_supplied": False}
            and admitted["response"] == {"commit_sha": entry["commit"]}
            and admitted["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED",
            "sole-added original creation and admitted response " + str(i))
        require(entry["readback_complete"] is True and entry["created_by_this_controller"] is False
            and entry["repository_write_by_runner"] is False
            and entry["local_status"] == "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            and entry["source_invocations"] == 0 and entry["once_only_claim_remains_held_on_any_failure"] is True
            and summary["root_bindings"][provider["source"]["git_blob"]] == entry["commit"]
            and summary["targets"][i]["original_entry"] == entry
            and summary["targets"][i]["status"] == summary["targets"][i]["verification_status"] == PASS
            and summary["targets"][i]["invocations"] == 1,
            "complete original summary/readback/local once-only intent " + str(i))
        resolved = entry["resolved_project_providers_before_entry"]
        if i == 0:
            require(len(resolved) == 1 and all(resolved[0][k] == v for k, v in plan[0].items())
                and resolved[0]["resolution"] == "EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED",
                "original copied Part02 dependency " + str(i))
        else:
            pr = receipts[i - 1]
            require(len(resolved) == 1 and all(resolved[0][k] == v for k, v in plan[0].items())
                and resolved[0]["resolution"] == "SAME_RUN_THREE_GATES_AND_BOTH_ORIGINAL_ARTIFACTS_REVALIDATED"
                and resolved[0]["object"] == parent["object"]
                and resolved[0]["final_local_receipt"] == CACHE_EVIDENCE_PINS[receipt_names[i - 1]]
                and resolved[0]["original_binding_commit"] == pr["original_entry"]["commit"]
                and resolved[0]["compile_carrier"] == pr["compile_carrier"]
                and resolved[0]["final_carrier"] == pr["final_carrier"],
                "same-run previous accepted cache and both original carriers " + str(i))
        for key, suffix in (("compile_carrier", "compile"), ("final_carrier", "result")):
            carrier = receipt[key]
            matches = [x for x in artifacts["artifacts"] if x["id"] == carrier["artifact_id"]]
            require(len(matches) == 1 and matches[0]["name"] == carrier["artifact_name"]
                and matches[0]["workflow_run"]["id"] == run["id"]
                and matches[0]["workflow_run"]["head_sha"] == run["head_sha"]
                and matches[0]["size_in_bytes"] == carrier["outer_archive"]["bytes"]
                and matches[0]["digest"] == "sha256:" + carrier["outer_archive"]["sha256"]
                and carrier["run"] == str(run["id"]) and carrier["head"] == run["head_sha"]
                and carrier["immutable_overwrite"] is False
                and carrier["package_member"] == "target" + str(i + 1).zfill(3) + "-" + suffix + ".tar.gz"
                and carrier["transport"]["exit_code"] == 0 and carrier["transport"]["wall_timeout"] is False,
                "exact original artifact metadata " + str(i) + "/" + key)
        require(accepted["module"] == provider["module"] and accepted["source"] == provider["source"]
            and accepted["receipt"] == CACHE_EVIDENCE_PINS[receipt_names[i]]
            and accepted["object"] == provider["object"]
            and accepted["compile_artifact"] == receipt["compile_carrier"]["artifact_id"]
            and accepted["result_artifact"] == receipt["final_carrier"]["artifact_id"]
            and accepted["compile_seconds"] == receipt["stages"]["compile"]["elapsed_seconds"]
            and accepted["kernel_seconds"] == receipt["stages"]["official_checker"]["elapsed_seconds"]
            and accepted["type_count"] == len(types) and accepted["audit_count"] == len(audits)
            and accepted["public_audits"] == receipt["inline_axiom_audit"]["reports"]
            and accepted["verification_status"] == PASS and accepted["native_reentry_authorized"] is False
            and accepted["physical_git_object_transport"] == "PENDING",
            "historical exact adopted record, without replacing its pending transport field " + str(i))
    CACHE_COPY_VALIDATED = True
    write_json("accepted_observation_caches/original_qualification.json", {
        "status": "THREE_ORIGINAL_CACHE_PASSES_VALIDATED_WITHOUT_REPLAY",
        "evidence": CACHE_EVIDENCE_PINS, "sources": [p["source"] for p in CACHE_PROVIDER_SPECS],
        "objects": [p["object"] for p in CACHE_PROVIDER_SPECS],
        "current_provider_compiles": 0, "current_provider_checker_replays": 0})
    return values

def validate_observation_cache_physical_copies(original):
    """Retain Root's completed physical readback and repeat exact bounded decoding."""
    global CACHE_PHYSICAL_VALIDATED
    CACHE_PHYSICAL_VALIDATED = False
    def require(ok, why):
        if not ok:
            raise RuntimeError("Accepted Observation cache physical copies: " + why)
    require(CACHE_COPY_VALIDATED is True, "original three-gate qualification must precede transport")
    require(PROVIDERS["accepted_cache_physical_pins"] == CACHE_PHYSICAL_PINS
        and len(CACHE_PHYSICAL_PINS) == len(CACHE_TRANSPORT_EXECUTIONS) == len(CACHE_PROVIDER_SPECS) == 3,
        "three exact physical input sets")
    results = []
    names = ["cache_terminal_receipt", "cache_middle_receipt", "cache_start_receipt"]
    for i, (p, pins, execution) in enumerate(zip(CACHE_PROVIDER_SPECS, CACHE_PHYSICAL_PINS, CACHE_TRANSPORT_EXECUTIONS)):
        require(set(pins) == {"transport", "reconstruction", "physical_readback", "descriptor"}
            and p["qualification"]["physical_readback"] == pins["physical_readback"]
            and p["qualification"]["transport_receipt"] == pins["transport"]
            and p["qualification"]["root_reconstruction"] == pins["reconstruction"],
            "exact physical proof-to-transport joins " + str(i))
        d = {name: pinned_json(pin, "Cache physical " + str(i) + "/" + name)[0] for name, pin in pins.items()}
        t, reconstruction, ph, descriptor = d["transport"], d["reconstruction"], d["physical_readback"], d["descriptor"]
        r, a = original[names[i]], original["Root_adoption"]
        carrier, meta, chunks = r["compile_carrier"], t["artifact_metadata"], reconstruction["chunks"]
        require(t["schema"] == "P196_EXACT_ORIGINAL_OBJECT_ZLIB_TRANSPORT_RECEIPT_V1"
            and t["status"] == "EXACT_ORIGINAL_OBJECT_COMPRESSED_NO_PROOF_EXECUTION"
            and t["repository"] == REPO and t["source"] == p["source"] and t["object"] == p["object"]
            and t["Root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"]
            and t["original_full_PASS_receipt"] == CACHE_EVIDENCE_PINS[names[i]]
            and type(t["original_run"]) is int and t["original_run"] == a["run"] and t["original_head"] == a["head"],
            "actual original-object-only transport " + str(i))
        require(t["current_run"] == str(execution["run"]) and t["current_attempt"] == 1
            and t["current_head"] == execution["head"] and t["controller"] == execution["controller"]
            and t["manifest"] == execution["manifest"], "separate exact transport execution " + str(i))
        require(t["artifact_id"] == carrier["artifact_id"] and t["artifact_name"] == carrier["artifact_name"]
            and t["outer_archive"] == carrier["outer_archive"] and t["package"] == carrier["package"]
            and t["package_member"] == carrier["package_member"]
            and t["extracted_member"] == "object/" + p["module"].replace(".", "/") + ".olean",
            "same original compiled object carrier " + str(i))
        require(meta["id"] == t["artifact_id"] and meta["name"] == t["artifact_name"] and meta["expired"] is False
            and meta["size_in_bytes"] == t["outer_archive"]["bytes"]
            and meta["digest"] == "sha256:" + t["outer_archive"]["sha256"]
            and meta["workflow_run"]["id"] == t["original_run"]
            and meta["workflow_run"]["head_sha"] == t["original_head"], "original donor metadata " + str(i))
        require(all(type(t[k]) is int and t[k] == 0 for k in ("compiler_invocations", "checker_invocations",
            "provider_rebuilds", "source_entries", "original_job_log_endpoint_reads", "repository_mutations",
            "request_retries", "archive_extractions_to_filesystem", "non_object_tar_file_contents_read"))
            and t["signed_redirect_authorization_forwarded"] is False, "zero proof replay and original endpoint reads " + str(i))
        require([q["method"] for q in t["requests"]] == ["GET"] * 4
            and [q["status"] for q in t["requests"]] == [200, 200, 302, 200]
            and [q["authorization_attached"] for q in t["requests"]] == [True, True, True, False]
            and [q["label"] for q in t["requests"]] == ["activation_commit", "artifact_metadata", "artifact_zip", "signed_artifact_zip"],
            "literal four requests and redirect authorization " + str(i))
        require(t["limits"] == {"address_space_bytes":536870912,"chunk_bytes":16384,"cpu_seconds":60,
            "http_requests":4,"http_seconds":20,"maximum_chunks":256,"members":16,"metadata_bytes":1048576,
            "signed_redirects":1,"tar_bytes":16777216,"wall_seconds":180}
            and 0 <= t["elapsed_seconds"] <= 180 and t["tar_bytes"] <= 16777216
            and len(t["tar_members"]) <= 16 and t["chunk_bytes"] == 16384
            and t["chunk_count"] == execution["chunk_count"], "unchanged transport resource bounds " + str(i))
        require(t["output_transport"] == {"algorithm":"zlib","kind":"BOUNDED_ZLIB_GIT","level":9,
            "maximum_decoded_bytes":p["object"]["bytes"] + 1,"maximum_payload_bytes":4194304,"wbits":15}
            and t["compressed_roundtrip_verified"] is True and t["compressed_payload"] == p["transport"]["payload"]
            and t["descriptor"] == pins["descriptor"], "exact compressed object identity " + str(i))
        require(descriptor == {"schema":"p196-exact-zlib-object-carrier-v1","algorithm":"zlib",
            "byte_verification":"ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED","object":p["object"],
            "compressed":p["transport"]["payload"],"original_full_PASS_receipt":CACHE_EVIDENCE_PINS[names[i]],
            "Root_adoption":CACHE_EVIDENCE_PINS["Root_adoption"],"original_path":t["extracted_member"],
            "payload_path":"object/" + p["object"]["git_blob"] + ".olean.zlib"}, "complete exact descriptor " + str(i))
        require(reconstruction["schema"] == "P196_EXACT_ZLIB_OBJECT_ROOT_RECONSTRUCTION_V1"
            and reconstruction["mode"] == "BOUNDED_ZLIB_GIT" and reconstruction["run"] == execution["run"]
            and reconstruction["job"] == execution["job"] and reconstruction["head"] == t["current_head"]
            and reconstruction["object"] == p["object"] and reconstruction["compressed_payload"] == p["transport"]["payload"]
            and reconstruction["descriptor"] == pins["descriptor"] and reconstruction["receipt"] == pins["transport"]
            and reconstruction["manifest"] == t["manifest"]
            and reconstruction["original_receipt"] == CACHE_EVIDENCE_PINS[names[i]]
            and reconstruction["root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"],
            "complete Root reconstruction provenance " + str(i))
        require(reconstruction["all_compressed_byte_hashes_exact"] is True
            and reconstruction["physical_readback_pending"] is True
            and reconstruction["raw_git_availability_asserted"] is False
            and reconstruction["no_new_mathematical_credit"] is True
            and reconstruction["raw_decompression_roundtrip"] ==
                "Verified by the original transport; copied-provider gate must repeat bounded raw length/hash/eof checks",
            "historical reconstruction pending flag remains literal " + str(i))
        require(len(chunks) == execution["chunk_count"] and reconstruction["frames"] == execution["frames"]
            and all(q["index"] == j + 1 and q["offset"] == j * 16384
                and q["bytes"] == min(16384, p["transport"]["payload"]["bytes"] - j * 16384)
                and re.fullmatch(r"[0-9a-f]{64}", q["sha256"]) is not None for j, q in enumerate(chunks))
            and sum(q["bytes"] for q in chunks) == p["transport"]["payload"]["bytes"],
            "all exact compressed chunk boundaries " + str(i))
        require(ph["schema"] == "P196_EXACT_ZLIB_ORIGINAL_OBJECT_PHYSICAL_READBACK_V1"
            and ph["status"] == "COMPLETE_SUPPORTED_BASE64_FILE_READBACK_VERIFIED"
            and ph["module"] == p["module"] and ph["source"] == p["source"] and ph["object"] == p["object"]
            and ph["compressed_payload"] == p["transport"]["payload"] and ph["descriptor"] == pins["descriptor"]
            and ph["transport_receipt"] == pins["transport"] and ph["root_reconstruction"] == pins["reconstruction"]
            and ph["original_receipt"] == CACHE_EVIDENCE_PINS[names[i]]
            and ph["root_adoption"] == CACHE_EVIDENCE_PINS["Root_adoption"]
            and ph["readback_arguments"] == {"repository_full_name":REPO,"path":execution["payload_path"],
                "ref":execution["payload_commit"],"encoding":"base64"}
            and ph["response_metadata"] == {"sha":p["transport"]["payload"]["git_blob"],"encoding":"base64",
                "git_lfs_pointer":False,"base64_characters":4 * ((p["transport"]["payload"]["bytes"] + 2) // 3)}
            and ph["base64_full_response_received"] is True
            and ph["complete_decoded_payload_identities_checked"] is True
            and ph["mathematical_credit"] == "Original accepted receipt/adoption only" and ph["native_replays"] == 0,
            "Root completed supported physical readback, separate from pending reconstruction " + str(i))
        require(execution["payload_path"].endswith("/" + descriptor["payload_path"])
            and p["transport"] == {"kind":"BOUNDED_ZLIB_GIT","descriptor":pins["descriptor"],
                "payload":t["compressed_payload"],"maximum_decoded_bytes":p["object"]["bytes"] + 1},
            "exact immutable payload route and decoding bound " + str(i))
        # The compact physical record contains Root's full-readback result, not a copied payload.
        # This native gate rechecks every immutable compressed and uncompressed byte itself.
        compressed = blob(p["transport"]["payload"]["git_blob"])
        checked(compressed, p["transport"]["payload"], "Current exact cache compressed payload")
        for q in chunks:
            require(hashlib.sha256(compressed[q["offset"]:q["offset"] + q["bytes"]]).hexdigest() == q["sha256"],
                "exact original transport chunk " + str(i))
        decoder = zlib.decompressobj()
        raw = decoder.decompress(compressed, p["transport"]["maximum_decoded_bytes"])
        require(len(raw) == p["object"]["bytes"] and decoder.eof
            and not decoder.unused_data and not decoder.unconsumed_tail,
            "bounded raw length/eof/trailing-data guard " + str(i))
        checked(raw, p["object"], "Same original accepted cache object")
        results.append(d)
    CACHE_PHYSICAL_VALIDATED = True
    return results

def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    def require(ok, why):
        if not ok:
            raise RuntimeError("Observation five original zero-entry continuations: " + why)
    policy = ZERO_ENTRY_POLICY
    reviewed, _ = pinned_json(ZERO_ENTRY_POLICY_PIN, "Reviewed Observation continuation policy")
    require(policy == reviewed == M["zero_entry_continuation_policy"]
        and M["zero_entry_continuation_policy_identity"] == ZERO_ENTRY_POLICY_PIN,
        "complete reviewed policy identity")
    pins = policy["pins"]
    expected_pins = {"original_controller", "original_manifest", "original_source_catalog",
        "original_provider_catalog", "terminal_summary", "adoption", "terminal_metadata",
        "original_actual_authority", "original_raw_admission_preservation", "original_failed_parent_receipt",
        "parent_repair_delta", "parent_repair_author", "parent_repair_peer"}
    for old_index in range(5, 10):
        expected_pins.update(("original_creation_custody_" + str(old_index), "original_binding_" + str(old_index)))
    require(set(pins) == expected_pins, "complete twenty-three immutable evidence inputs")
    values, raw_values = {}, {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, name)
        else:
            value, raw = pinned_json(pin, "Original Observation continuation " + name)
            values[name] = value
        raw_values[name] = raw
    old_run, old_job, old_head = "53289231420", 165029610100, "c43b092c34bf1503655bd602b5e5d11b527b65b3"
    source_ids = ("f8291b057e50653d58ac3fdbe341bbf3b78de4cc",
        "ca5a0c76d6a04471f182657c7c69394b79609458", "207e263b691dbcfb00fc7d6e1be89e76fd9fb27d",
        "97929bfcc063a1de5e317a6a7d4f9af372fdd22a", "fa5a0281118cd7ccbbcf03a4e4481e144da0e73f",
        "1550b8023a09f7e263d906aa4a955ab6b0ed8a6c")
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
        and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
        and policy["original_head"] == old_head and tuple(TARGET_SOURCES) == source_ids
        and tuple(CONTINUED_SOURCES) == source_ids[1:]
        and len(TARGETS) == len(TARGET_SPECS) == len(CATALOG["sources"]) == 6
        and len(policy["source_contracts"]) == 5, "exact old-nine to current-six selection")
    require(policy["maximum_continuation_claims_per_source"] == 1
        and policy["maximum_total_compiler_entries_per_source"] == 1
        and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
        and policy["old_global_file_overwrites"] == 0
        and policy["original_admission_accepted"] is True and policy["original_admission_failure"] is None
        and policy["fresh_target_indices"] == [1] and policy["continued_target_indices"] == [2, 3, 4, 5, 6]
        and policy["no_new_native_authority"] is True
        and policy["per_native_guard_metadata_seconds"] == 60, "first-entry-only authority and finite guard")
    require(GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
        and CONTINUATION_PREFIX == CONTINUATION_ENTRY_PREFIX == policy["continuation_entry_prefix"],
        "separate immutable original and first-continuation prefixes")
    old_m, old_c, old_p = values["original_manifest"], values["original_source_catalog"], values["original_provider_catalog"]
    summary, adoption, terminal = values["terminal_summary"], values["adoption"], values["terminal_metadata"]
    actual, raw_adoption = values["original_actual_authority"], values["original_raw_admission_preservation"]
    require(old_m["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and old_m["controller_identity"] == pins["original_controller"]
        and old_m["source_catalog"] == pins["original_source_catalog"]
        and old_m["provider_catalog"] == pins["original_provider_catalog"]
        and old_m["runtime"] == M["runtime"] and old_m["checker"] == M["checker"]
        and old_m["limits"] == PINNED_LIMITS == M["limits"]
        and PINNED_LIMITS == {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1}
        and old_m["standard_object_catalog"] == M["standard_object_catalog"]
        and old_m["owner_anchor"] == policy["original_owner_anchor"] == 8302706624
        and old_m["workflow_path"] == policy["original_workflow_path"]
        and old_m["workflow_job_name"] == policy["original_job_name"]
        and old_m["claim_marker"] == policy["original_claim_marker"]
        and old_c["source_count"] == len(old_c["sources"]) == 9,
        "complete original frozen context and historical owner")
    require(M["source_catalog"] == policy["current_source_catalog"]
        and M["provider_catalog"] == policy["current_copy_base"]
        and policy["current_context_count"] == policy["current_required_count"] == 14
        and policy["current_unused_count"] == policy["current_donor_count"] == 0
        and PROVIDERS["count"] == PROVIDERS["required_union"] == 14
        and PROVIDERS["unused_providers"] == 0 and PROVIDERS["donors"] == []
        and PROVIDERS["accepted_pairs"] == old_p["accepted_pairs"] == PROVIDER_SPECS
        and old_p["count"] == old_p["required_union"] == 11 and old_p["unused_providers"] == 0
        and PROVIDERS["compiled_proof_providers"] == old_p["compiled_proof_providers"] + CACHE_PROVIDER_SPECS
        and CACHE_COPY_VALIDATED is True and CACHE_PHYSICAL_VALIDATED is True,
        "literal eleven copies plus three separately qualified cache copies")
    for index, (target, specification, row) in enumerate(zip(TARGETS, TARGET_SPECS, CATALOG["sources"]), 1):
        require(target["module"] == specification["module"] == row["module"]
            and target["source"] == specification["source"] == row["source_identity"]
            and target["source"]["git_blob"] == source_ids[index - 1]
            and target["source_utf8"] == row["full_source_utf8"]
            and target["imports"] == specification["imports"] == row["imports"]
            and target["audits"] == specification["audits"] == row["exact_ordered_audit_names"]
            and target["imported_audits"] == specification["imported_audits"] == row["exact_ordered_imported_audit_names"]
            and target["entry_kind"] == row["entry_kind"]
            and target["entry_kind"] == ("FRESH_ORIGINAL" if index == 1 else "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION")
            and row["native_entries_at_preparation"] == 0
            and row["original_catalog_sequence"] == (None if index == 1 else index + 3),
            "exact current source and entry-kind join " + str(index))
        checked(target["source_utf8"].encode(), target["source"], "Current Observation source")
        checked(row["imported_audit_source_utf8"].encode(), row["imported_audit_source_identity"], "Current literal typed driver")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    require(set(policy["original_entry_invariant_functions"]) == {
        "main", "run_cohort", "check_target", "reserve_original", "record_unentered",
        "finish_unentered", "await_root_bindings"}, "original control witness set")
    for name, witness in policy["original_entry_invariant_functions"].items():
        checked(witness["text"].encode(), witness["identity"], "Original entry control " + name)
        require(witness["text"].startswith("def " + name + "(") and text.count(witness["text"]) == 1,
            "complete literal original control witness " + name)
    require(text.count("        await_root_bindings()\n") == text.count("        run_cohort(lean, checker, env)\n") == 1
        and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n")
        and 'record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n        check_target(' in text,
        "original blocker precedes every source reservation and process")
    run, jobs, artifacts = terminal["run"], terminal["jobs"], terminal["artifacts"]
    require(type(run["id"]) is int and run["id"] == int(old_run) and run["run_attempt"] == 1
        and run["head_sha"] == old_head and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["workflow_id"] == policy["original_workflow_id"] and run["path"] == policy["original_workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1, "completed exact original run")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
        and job["name"] == policy["original_job_name"] and job["status"] == "completed"
        and job["conclusion"] == "failure"
        and artifacts["total_count"] == len(artifacts["artifacts"]) == 12, "completed original job and all twelve artifact metadata rows")
    require(actual["schema"] == "ROOT361_OBSERVATION9_ACTUAL_CREATION_AND_ADMISSION_V1"
        and actual["frozen_manifest"] == pins["original_manifest"] and actual["controller"] == pins["original_controller"]
        and actual["source_catalog"] == pins["original_source_catalog"]
        and actual["provider_catalog"] == pins["original_provider_catalog"]
        and actual["run"]["id"] == run["id"] and actual["run"]["head_sha"] == old_head
        and actual["run"]["run_attempt"] == 1 and actual["run"]["workflow_id"] == run["workflow_id"]
        and actual["source_creations"] == 9 and actual["compile_claims"] == 0
        and len(actual["rendered"]["files"]) == len(actual["original_successes"]) == 9,
        "independent complete original nine-create authority")
    require(summary["run_id"] == old_run and summary["head"] == old_head and summary["branch"] == "main"
        and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
        and len(summary["targets"]) == 9
        and [r["invocations"] for r in summary["targets"]] == [1, 1, 1, 1, 0, 0, 0, 0, 0]
        and [r["status"] for r in summary["targets"]] == [PASS, PASS, PASS, "COMPILE_OR_INLINE_AUDIT_REJECTED"]
            + ["UNENTERED_BLOCKED"] * 5
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0,
        "original accepted/rejected/blocked entry vector")
    require(adoption["schema"] == "ROOT361_OBSERVATION9_ORIGINAL_RESULT_ADOPTION_V1"
        and adoption["status"] == "THREE_CACHE_MODULES_ACCEPTED_ONE_STACK_FAILURE_FIVE_UNENTERED"
        and adoption["run"] == int(old_run) and adoption["job"] == old_job and adoption["head"] == old_head
        and adoption["manifest"] == pins["original_manifest"] and adoption["controller"] == pins["original_controller"]
        and adoption["source_catalog"] == pins["original_source_catalog"]
        and adoption["original_final_summary"] == pins["terminal_summary"]
        and adoption["all_nine_original_bindings_remain_held"] is True
        and adoption["accepted_provider_compiles"] == adoption["accepted_provider_replays"] == 0
        and len(adoption["accepted"]) == 3 and len(adoption["unentered"]) == 5,
        "separate complete Root adoption")
    admission = actual["rendered"]["admission"]
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
        and admission["schema"] == policy["original_admission_schema"]
        and admission["repository"] == REPO and type(admission["run_id"]) is str and admission["run_id"] == old_run
        and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
        and admission["head"] == old_head and admission["manifest"] == pins["original_manifest"]
        and len(admission["entries"]) == 9
        and actual["rendered"]["repository_mutations_performed"] == actual["rendered"]["native_processes_performed"] == 0,
        "complete original seven-field nine-success admission")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    raw = actual["rendered"]["raw_admission"]
    require(raw.count(begin) == raw.count(end) == 1 and raw.index(begin) < raw.index(end)
        and json.loads(raw.split(begin, 1)[1].split(end, 1)[0].strip()) == admission
        and raw_adoption["schema"] == "ROOT361_OBSERVATION9_RAW_ADMISSION_PRESERVATION_V1"
        and raw_adoption["authority"] == pins["original_actual_authority"]
        and raw_adoption["raw_admission"] == raw and raw_adoption["admission"] == admission,
        "original raw admission wrapper and exact delimiters")
    require(actual["probe"]["id"] == policy["original_probe_artifact"] == 18461814642
        and actual["context"]["id"] == policy["original_context_artifact"] == 18462636301
        and summary["audit_probe"]["carrier"]["artifact_id"] == policy["original_probe_artifact"]
        and summary["initial_context_carrier"]["artifact_id"] == policy["original_context_artifact"],
        "original successful nonproject probe and exact copied context")
    for artifact in (actual["probe"], actual["context"]):
        matches = [x for x in artifacts["artifacts"] if x["id"] == artifact["id"]]
        require(len(matches) == 1 and matches[0]["workflow_run"]["id"] == int(old_run)
            and matches[0]["workflow_run"]["head_sha"] == old_head
            and all(matches[0][k] == artifact[k] for k in ("name", "size_in_bytes", "digest")),
            "original probe/context artifact metadata")
    original_plans = []
    old_providers = {p["module"]: p for p in old_p["accepted_pairs"] + old_p["compiled_proof_providers"]}
    for i, old_target in enumerate(old_c["sources"]):
        plan = []
        for module in old_target["imports"]:
            previous = [(j, t) for j, t in enumerate(old_c["sources"][:i]) if t["module"] == module]
            if previous:
                j, parent = previous[0]
                plan.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": module,
                    "source": parent["source_identity"], "target_index": j + 1,
                    "ordered_audits": parent["exact_ordered_audit_names"], "verification_scope": parent["verification_scope"],
                    "required_status": "REQUIRE_FULL_PASS", "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
            else:
                parent = old_providers[module]
                plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": module,
                    "source": parent["source"], "object": parent["object"]})
        original_plans.append(plan)
        row, success, admitted = actual["rendered"]["files"][i], actual["original_successes"][i], admission["entries"][i]
        source = old_target["source_identity"]
        path = GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
        binding = {
            "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": "main", "run_id": old_run, "run_attempt": 1, "head": old_head,
            "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
            "job_id": old_job, "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": old_target["module"], "source": source,
            "ordered_audits": old_target["exact_ordered_audit_names"], "verification_scope": old_target["verification_scope"],
            "proof_claim": old_target["proof_claim"], "max_original_compiler_entries": 1,
            "probe_artifact": policy["original_probe_artifact"], "initial_context_artifact": policy["original_context_artifact"],
            "direct_project_dependency_plan": plan, "fresh_dependency_policy": old_m["fresh_dependency_policy"],
            "excluded_prior_sources": old_m["excluded_prior_source_ids"], "prior_http403_not_resolved_or_retried": True,
            "root_create_only_file_required": True, "global_entry_path": path}
        require(len(binding) == 31 and row["binding"] == binding and json.loads(row["content_utf8"]) == binding
            and row["path"] == path and row["target_index"] == i + 1
            and type(row["binding"]["run_id"]) is str and type(row["binding"]["run_attempt"]) is int,
            "complete original thirty-one-field binding " + str(i + 1))
        checked(row["content_utf8"].encode(), row["content_identity"], "Original exact binding " + str(i + 1))
        require(success["tool"] == "mcp__codex_apps__github_create_file"
            and success["source_git_blob"] == source["git_blob"]
            and success["arguments"]["repository_full_name"] == REPO and success["arguments"]["branch"] == "main"
            and success["arguments"]["path"] == path and success["arguments"]["content"] == row["content_utf8"]
            and "sha" not in success["arguments"] and success["original_response"].get("isError") is False,
            "original create-only request " + str(i + 1))
        commit = success["full_creation_commit"]
        require(success["original_response"]["structuredContent"] == {"commit_sha": commit["sha"]}
            and len(commit["parents"]) == 1 and len(commit["files"]) == 1
            and commit["files"][0]["filename"] == path and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == row["content_identity"]["git_blob"]
            and summary["root_bindings"][source["git_blob"]] == commit["sha"]
            and admitted == {"source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
                "request": {"repository_full_name": REPO, "branch": "main", "path": path,
                            "content_identity": row["content_identity"], "sha_argument_supplied": False},
                "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": {"commit_sha": commit["sha"]}},
            "original sole-added commit and exact admission " + str(i + 1))
    failed = values["original_failed_parent_receipt"]
    require(failed["module"] == old_c["sources"][3]["module"] == TARGETS[0]["module"]
        and failed["source"] == old_c["sources"][3]["source_identity"]
        and failed["source"]["git_blob"] == "cddd907dc1982ad2c5556136a6f52c22d66882cc"
        and failed["exact_source_utf8"] == old_c["sources"][3]["full_source_utf8"]
        and failed["source_after"] == failed["source"] and failed["invocations"] == 1
        and failed["status"] == failed["verification_status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
        and set(failed["stages"]) == {"compile"} and failed["stages"]["compile"]["exit_code"] == -6
        and failed["stages"]["compile"]["wall_timeout"] is False
        and failed["stages"]["compile"]["stdout"] == ""
        and failed["stages"]["compile"]["stderr"] == "\nStack overflow detected. Aborting.\n"
        and "object" not in failed and failed["input_manifest"] == pins["original_manifest"]
        and failed["source_commit"] == old_head and failed["source_catalog"] == pins["original_source_catalog"]
        and failed["original_entry"]["binding"] == actual["rendered"]["files"][3]["binding"]
        and failed["original_entry"] == summary["targets"][3]["original_entry"],
        "measured original parent stack failure, without inferred proof location")
    for stream in ("stdout", "stderr"):
        checked(failed["stages"]["compile"][stream].encode(), failed["stages"]["compile"][stream + "_identity"],
            "Original consumed parent stream")
    require(values["parent_repair_peer"] == policy["fresh_repair_peer_record"]
        and policy["fresh_repair_peer_record"] is not None
        and pins["parent_repair_peer"] == SOURCE_REVIEW["fresh_repair"]["Root_peer"]
        and values["parent_repair_peer"]["status"] == "CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"
        and values["parent_repair_peer"]["source"] == TARGETS[0]["source"]
        and values["parent_repair_peer"]["driver"] == CATALOG["sources"][0]["imported_audit_source_identity"],
        "actual closed distinct fresh source-peer record")
    delta = values["parent_repair_delta"]
    require(delta["basis"] == failed["source"] and delta["selected"] == TARGETS[0]["source"]
        and len(delta["spans"]) == 37, "exact measured thirty-seven-span repair")
    repaired = failed["exact_source_utf8"]
    for edit in delta["spans"]:
        require(repaired.count(edit["before"]) == 1, "unique exact old repair span")
        repaired = repaired.replace(edit["before"], edit["after"], 1)
    require(repaired == TARGETS[0]["source_utf8"]
        and CATALOG["sources"][0]["imported_audit_source_utf8"] == old_c["sources"][3]["imported_audit_source_utf8"]
        and CATALOG["sources"][0]["imports"] == old_c["sources"][3]["imports"],
        "complete repair, unchanged imports and full typed driver")
    validated = {}
    for contract in policy["source_contracts"]:
        oi, ci = contract["original_target_index"], contract["current_target_index"]
        require(oi in range(5, 10) and ci == oi - 3, "exact original-five to current-five index map")
        target, current = TARGETS[ci - 1], CATALOG["sources"][ci - 1]
        old_target, row = old_c["sources"][oi - 1], summary["targets"][oi - 1]
        source = target["source"]["git_blob"]
        binding = values["original_binding_" + str(oi)]
        saved = actual["rendered"]["files"][oi - 1]
        custody = values["original_creation_custody_" + str(oi)]
        require(custody == actual["original_successes"][oi - 1]
            and binding == saved["binding"]
            and pins["original_binding_" + str(oi)] == saved["content_identity"]
            and raw_values["original_binding_" + str(oi)].decode("utf-8") == saved["content_utf8"],
            "independent full held binding and creation custody " + str(oi))
        require(target["source"] == contract["source"] == old_target["source_identity"]
            and target["module"] == contract["module"] == old_target["module"]
            and target["source_utf8"] == old_target["full_source_utf8"]
            and target["imports"] == old_target["imports"]
            and target["audits"] == contract["ordered_audits"] == old_target["exact_ordered_audit_names"]
            and target["imported_audits"] == contract["ordered_imported_audits"] == old_target["exact_ordered_imported_audit_names"]
            and current["imported_type_bindings"] == old_target["imported_type_bindings"]
            and contract["imported_type_names"] == [b["qualified_name"] for b in old_target["imported_type_bindings"]]
            and current["imported_audit_source_identity"] == contract["imported_type_driver"]
                == old_target["imported_audit_source_identity"]
            and current["imported_audit_source_utf8"] == old_target["imported_audit_source_utf8"]
            and current["diagnostics"] == old_target["diagnostics"],
            "literal unchanged held source, diagnostics and complete driver " + str(oi))
        require(row == contract["original_summary_row"] and len(row) == 13
            and row["module"] == target["module"] and row["source"] == target["source"]
            and row["status"] == contract["original_status"] == "UNENTERED_BLOCKED"
            and row["invocations"] == contract["original_native_entries"] == 0
            and row["original_entry"] is contract["original_entry"] is None
            and row["verification_status"] is None and row["blocked_by"] == contract["original_blocked_by"]
            and row["record_path"] == contract["original_summary_record"]
            and row["verification_scope"] == old_target["verification_scope"]
            and row["proof_claim"] == old_target["proof_claim"]
            and row["expected_public_theorem_audits"] == len(old_target["exact_ordered_audit_names"])
            and row["expected_imported_axiom_reports"] == len(old_target["exact_ordered_imported_audit_names"])
            and row["expected_existing_api_type_checks"] == old_target["imported_type_check_names"],
            "complete thirteen-field original zero-entry summary " + str(oi))
        adopted = adoption["unentered"][oi - 5]
        require(adopted == contract["Root_adoption_outcome"] and len(adopted) == 5
            and adopted == {"module": row["module"], "source": row["source"], "invocations": 0,
                            "status": "UNENTERED_BLOCKED", "blocked_by": row["blocked_by"]},
            "separate five-field Root adoption, never the thirteen-field summary " + str(oi))
        require(contract["original_global_path"] == saved["path"] == GLOBAL_ENTRY_PREFIX + "/" + source + ".json"
            and contract["original_binding_identity"] == saved["content_identity"]
            and contract["original_binding_commit"] == custody["full_creation_commit"]["sha"]
            and contract["current_continuation_path"] == CONTINUATION_PREFIX + "/" + source + ".json"
            and contract["recursive_continuation"] is False
            and contract["original_dependency_plan"] == binding["direct_project_dependency_plan"] == original_plans[oi - 1]
            and contract["current_parent_is_continued"] is (ci > 2),
            "preserved original global file and sole new first-continuation path " + str(oi))
        current_plan = direct_dependency_plan(target)
        parent = TARGETS[ci - 2]
        expected_plan = [{"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": parent["module"],
            "source": parent["source"], "target_index": ci - 1, "ordered_audits": parent["audits"],
            "verification_scope": parent["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
            "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"}]
        require(current_plan == contract["current_dependency_plan"] == expected_plan,
            "same-run full-parent dependency before first entry " + str(oi))
        repair = contract["ancestor_repair"]
        require(repair["source"] == TARGETS[0]["source"] and repair["old_rejected_source"] == failed["source"]
            and repair["original_failed_receipt"] == pins["original_failed_parent_receipt"]
            and repair["delta"] == pins["parent_repair_delta"] and repair["repair_author"] == pins["parent_repair_author"]
            and repair["repair_peer"] == pins["parent_repair_peer"],
            "same reviewed repaired ancestor for every unchanged descendant " + str(oi))
        require(repair["original_driver"] == old_c["sources"][3]["imported_audit_source_identity"]
            and repair["current_driver"] == CATALOG["sources"][0]["imported_audit_source_identity"]
            and repair["immediate_parent_repaired"] is (ci == 2)
            and repair["old_selected_ancestor_index"] == 4 and repair["current_selected_ancestor_index"] == 1,
            "fresh ancestor repair without relabeling later held parents as failed " + str(oi))
        args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
        authority = {
            "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
            "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
            "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": pins["original_binding_" + str(oi)],
            "original_binding_commit": contract["original_binding_commit"],
            "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
            "original_single_added_file_commit": {"sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins["original_creation_custody_" + str(oi)],
                "original_create_file_success_container": pins["original_creation_custody_" + str(oi)]},
            "original_owner_admission": {"status": "ACCEPTED_ORIGINAL_NINE_SOURCE_ADMISSION",
                "parsed_raw_block": admission, "original_actual_authority": pins["original_actual_authority"]},
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_ORIGINAL_BLOCKED_ROW_PRECEDES_CHECK_TARGET_RESERVATION_AND_POPEN",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False}
        require(len(authority) == 25, "literal twenty-five-field continuation authority")
        require(source not in validated, "unique held source authority")
        validated[source] = authority
    require(set(validated) == set(CONTINUED_SOURCES), "exact five returned continuation authorities")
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


def hydrate_providers():
    available = validate_legacy_copy_catalog()
    original_core = validate_literal_core_original_pass(available)
    core_physical = validate_literal_core_physical_copy(original_core)
    available.add(CORE_PROVIDER_SPEC["module"])
    original_support = validate_causal_support_original_pass(available)
    support_physical = validate_causal_support_physical_copy(original_support)
    available.add(SUPPORT_PROVIDER_SPEC["module"])
    original_geometry = validate_fixed_geometry_original_pass(available)
    geometry_physical = validate_fixed_geometry_physical_copy(original_geometry)
    available.add(GEOMETRY_PROVIDER_SPEC["module"])
    original_observation = validate_observation_original_pass(available)
    validate_observation_part01_physical_copy(original_observation)
    validate_observation_part02_physical_copy(original_observation)
    available.update(p["module"] for p in OBSERVATION_PROVIDER_SPECS)
    original_caches = validate_observation_cache_original_pass(available)
    validate_observation_cache_physical_copies(original_caches)
    available.update(p["module"] for p in CACHE_PROVIDER_SPECS)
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
    provider = CORE_PROVIDER_SPEC
    source = blob(provider["source"]["git_blob"])
    checked(source, provider["source"], "Accepted LiteralCore copied source")
    obj = blob(provider["transport"]["payload"]["git_blob"])
    checked(obj, provider["object"], "Accepted LiteralCore exact original object")
    restoration.append(install_provider(
        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
        {"kind": "EXACT_ORIGINAL_LITERAL_CORE_THREE_GATE_PASS_COPY",
         "original_receipt": CORE_EVIDENCE_PINS["original_receipt"],
         "Root_adoption": CORE_EVIDENCE_PINS["Root_adoption"],
         "physical_evidence": CORE_PHYSICAL_PINS, "retained_transport": provider["transport"],
         "original_native_run": original_core["Root_adoption"]["run_id"],
         "original_native_invocations": 1, "historical_zero_entry_invocations": 0,
         "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
         "new_official_checker_credit": False, "no_compile": True, "no_replay": True}))
    provider = SUPPORT_PROVIDER_SPEC
    source = blob(provider["source"]["git_blob"])
    checked(source, provider["source"], "Accepted CausalSupport copied source")
    payload = blob(provider["transport"]["payload"]["git_blob"])
    checked(payload, provider["transport"]["payload"], "Accepted CausalSupport exact compressed payload")
    decoder = zlib.decompressobj()
    obj = decoder.decompress(payload, provider["transport"]["maximum_decoded_bytes"])
    if (len(obj) != provider["object"]["bytes"] or not decoder.eof
            or decoder.unused_data or decoder.unconsumed_tail):
        raise RuntimeError("CausalSupport compressed stream is truncated, oversized or has trailing data")
    checked(obj, provider["object"], "Accepted CausalSupport exact original object")
    restoration.append(install_provider(
        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
        {"kind": "EXACT_ORIGINAL_CAUSAL_SUPPORT_THREE_GATE_PASS_COPY",
         "original_receipt": SUPPORT_EVIDENCE_PINS["original_receipt"],
         "Root_adoption": SUPPORT_EVIDENCE_PINS["Root_adoption"],
         "physical_evidence": SUPPORT_PHYSICAL_PINS, "retained_transport": provider["transport"],
         "original_native_run": str(original_support["Root_adoption"]["run"]),
         "original_native_invocations": 1, "current_source_compiler_invocations": 0,
         "current_checker_invocations": 0, "new_official_checker_credit": False,
         "no_compile": True, "no_replay": True}))
    provider = GEOMETRY_PROVIDER_SPEC
    source = blob(provider["source"]["git_blob"])
    checked(source, provider["source"], "Accepted FixedGeometry copied source")
    obj = blob(provider["transport"]["payload"]["git_blob"])
    checked(obj, provider["object"], "Accepted FixedGeometry exact original object")
    restoration.append(install_provider(
        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
        {"kind": "EXACT_ORIGINAL_GEOMETRY_THREE_GATE_PASS_COPY",
         "original_receipt": GEOMETRY_EVIDENCE_PINS["original_receipt"],
         "Root_adoption": GEOMETRY_EVIDENCE_PINS["Root_adoption"],
         "physical_evidence": GEOMETRY_PHYSICAL_PINS, "retained_transport": provider["transport"],
         "original_native_run": str(original_geometry["Root_adoption"]["run"]),
         "original_native_invocations": 1, "current_source_compiler_invocations": 0,
         "current_checker_invocations": 0, "new_official_checker_credit": False,
         "no_compile": True, "no_replay": True}))
    for i, provider in enumerate(OBSERVATION_PROVIDER_SPECS):
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], "Accepted Observation copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], "Accepted Observation retained original payload")
        if i == 0 and transport["kind"] == "RAW_GIT":
            obj = payload
        elif i == 1 and transport["kind"] == "BOUNDED_ZLIB_GIT":
            decoder = zlib.decompressobj()
            obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
            if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail):
                raise RuntimeError("Observation compressed stream is truncated, oversized or has trailing data")
        else:
            raise RuntimeError("Unreviewed Observation copied-object transport")
        checked(obj, provider["object"], "Accepted Observation exact original object")
        name = "part01_receipt" if i == 0 else "part02_receipt"
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_OBSERVATION_THREE_GATE_FULL_TYPE_PASS_COPY",
             "original_receipt": OBSERVATION_EVIDENCE_PINS[name],
             "Root_adoption": OBSERVATION_EVIDENCE_PINS["Root_adoption"],
             "original_actual_authority": OBSERVATION_EVIDENCE_PINS["original_actual_authority"],
             "physical_evidence": OBSERVATION_PHYSICAL_PINS[i], "retained_transport": transport,
             "original_entry_kind": original_observation[name]["entry_kind"],
             "original_native_invocations": 1, "full_imported_type_count": [44, 72][i],
             "source_axiom_report_count": 0, "imported_axiom_report_count": 0,
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "new_official_checker_credit": False, "no_compile": True, "no_replay": True}))
    for i, provider in enumerate(CACHE_PROVIDER_SPECS):
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], "Accepted Observation cache copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], "Accepted cache exact compressed payload")
        if transport["kind"] != "BOUNDED_ZLIB_GIT":
            raise RuntimeError("Unreviewed cache copied-object transport")
        decoder = zlib.decompressobj()
        obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
        if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                or decoder.unused_data or decoder.unconsumed_tail):
            raise RuntimeError("Cache compressed stream is truncated, oversized or has trailing data")
        checked(obj, provider["object"], "Same original accepted cache object")
        name = ["cache_terminal_receipt", "cache_middle_receipt", "cache_start_receipt"][i]
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_OBSERVATION_CACHE_THREE_GATE_FULL_TYPE_PASS_COPY",
             "original_receipt": CACHE_EVIDENCE_PINS[name],
             "Root_adoption": CACHE_EVIDENCE_PINS["Root_adoption"],
             "original_actual_authority": CACHE_EVIDENCE_PINS["original_actual_authority"],
             "physical_evidence": CACHE_PHYSICAL_PINS[i], "retained_transport": transport,
             "original_entry_kind": "FRESH_ORIGINAL", "original_native_invocations": 1,
             "full_imported_type_count": [73, 148, 274][i],
             "source_axiom_report_count": [0, 0, 3][i], "imported_axiom_report_count": [0, 0, 3][i],
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "new_official_checker_credit": False, "no_compile": True, "no_replay": True}))
    if len(PROVIDER_PINS) != 14 or len(INITIAL_PROVIDER_MODULES) != 14:
        raise RuntimeError("Exact fourteen accepted copied providers are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "ORIGINAL196_OBSERVATION_STACK_REPAIR_FOURTEEN_CONTEXT_V1",
        "accepted": 6, "owned_actual_PASS": 8, "native_inline_only": 0, "installed": restoration,
        "original_authorities": COPY_AUTHORITIES, "archive_donor_downloads": 0,
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
    })
    return restoration

def build_imported_audit(target):
    if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX":
        matches = [s for s in TARGET_SPECS
                   if s["module"] == target["module"] and s["source"] == target["source_identity"]]
        if len(matches) != 1:
            raise RuntimeError("Observation source/module is not exactly selected")
        specification = matches[0]
        if (target["expected_audit_count"] != len(specification["audits"])
                or target["expected_imported_audit_count"] != len(specification["imported_audits"])
                or target["exact_ordered_audit_names"] != specification["audits"]
                or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
                or target["literal_audit_directives"] != [b["source_directive"] for b in target["audit_bindings"]]
                or target["imported_api_bindings"] != []
                or target["imported_type_check_names"] != specification["type_checks"]
                or target["imported_type_bindings"] != specification["imported_type_bindings"]
                or target["imported_audit_source_identity"] != specification["imported_driver"]):
            raise RuntimeError("Observation exact full types or audit endpoints differ")
        bindings = target["audit_bindings"]
        if (len(bindings) != len(specification["imported_audits"])
                or [b["qualified_name"] for b in bindings] != specification["imported_audits"]
                or any(b["declaration_visibility"] != "public"
                       or b["user_qualified_name"] != b["qualified_name"]
                       or b["type_check_command"] != "#check @" + b["qualified_name"]
                       or b["literal_typed_driver"] != specification["imported_driver"]
                       for b in bindings)):
            raise RuntimeError("Observation exact public audit binding differs")
        driver = IMPORTED_DRIVERS[target["module"]]
        text = driver["text"]
        if (driver["identity"] != specification["imported_driver"]
                or text != target["imported_audit_source_utf8"]
                or re.findall(r"^import\s+(\S+)\s*$", text, re.M) != [target["module"]]
                or re.findall(r"^[ \t]*(#print[ \t]+axioms[ \t]+\S+)[ \t]*$", text, re.M)
                    != ["#print axioms " + n for n in specification["imported_audits"]]
                or len(re.findall(r"^example\b", text, re.M)) != len(specification["imported_type_bindings"])
                or any(b["command"] not in text for b in specification["imported_type_bindings"])):
            raise RuntimeError("Observation complete reviewed typed driver differs")
        checked(text.encode(), specification["imported_driver"], "Exact Observation full types and audits")
        return text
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
        "continuation_guard_actual_seconds": ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"],
        "continuation_guard_reserved_seconds_per_stage": 120,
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
            or M["repository_api_mutations"] != 0 or M["maximum_artifacts"] != 24
            or M["root_binding_policy"] != "ROOT_CONNECTOR_CREATE_ONLY_FILE_ACTUAL_RUN_ATTEMPT_HEAD_JOB_MANIFEST_SOURCE"
            or M["root_binding_wait_seconds"] != 600 or M["root_binding_max_polls"] != 20):
        raise RuntimeError("Read-only source-entry/preservation policy differs")
    if (M["unentered_original_admissions"] != list(CONTINUED_SOURCES) or tuple(M["excluded_prior_source_ids"]) != EXCLUDED_PRIOR_SOURCES
            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX
            or M["prior_source_current_disposition"] != "ONE_FRESH_OBSERVATION_REPAIR_AND_FIVE_ORIGINAL_ZERO_ENTRY_CONTINUATIONS_CURRENT14_NO_REPLAY"):
        raise RuntimeError("Excluded prior sources must not be admitted to this cohort")
    if (M["review_evidence"]["source_review"] != SOURCE_REVIEW
            or SOURCE_REVIEW["selected_source_ids"] != list(TARGET_SOURCES)):
        raise RuntimeError("Exact repaired Part03 and unchanged-five closed source reviews differ")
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact six reviewed Observation source catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact fourteen original accepted copied-provider catalog")
    if CATALOG["schema"] != "ORIGINAL196_OBSERVATION_STACK_REPAIR_SIX_CURRENT14_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 6 or len(TARGET_SPECS) != 6:
        raise RuntimeError("Exactly one fresh repaired Part03 and five unchanged continuations are selected")
    if M["current_snapshots"] != {"original_providers528": COPY_AUTHORITIES["providers528"],
                                   "original_retiming628": COPY_AUTHORITIES["retiming628"]}:
        raise RuntimeError("Exact original196 exclusion authorities differ")
    available = validate_legacy_copy_catalog()
    original_core = validate_literal_core_original_pass(available)
    validate_literal_core_physical_copy(original_core)
    available.add(CORE_PROVIDER_SPEC["module"])
    original_support = validate_causal_support_original_pass(available)
    validate_causal_support_physical_copy(original_support)
    available.add(SUPPORT_PROVIDER_SPEC["module"])
    original_geometry = validate_fixed_geometry_original_pass(available)
    validate_fixed_geometry_physical_copy(original_geometry)
    available.add(GEOMETRY_PROVIDER_SPEC["module"])
    original_observation = validate_observation_original_pass(available)
    validate_observation_part01_physical_copy(original_observation)
    validate_observation_part02_physical_copy(original_observation)
    available.update(p["module"] for p in OBSERVATION_PROVIDER_SPECS)
    original_caches = validate_observation_cache_original_pass(available)
    validate_observation_cache_physical_copies(original_caches)
    available.update(p["module"] for p in CACHE_PROVIDER_SPECS)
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
                or target["predecessor"] != specification["predecessor"] or target["original_catalog_sequence"] != (None if index == 1 else index + 3)
                or target["full_topological_sequence"] != index
                or target["native_entries_at_preparation"] != 0
                or target["entry_kind"] != specification["entry_kind"]
                or target["entry_kind"] != ("FRESH_ORIGINAL" if index == 1 else "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION")):
            raise RuntimeError("Exact source/audit/scope/order/first-entry kind changed")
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
        if re.search(r"^\s*#(?:eval|reduce)\b", target["full_source_utf8"], re.M):
            raise RuntimeError("Unplanned evaluation command")
        diagnostic_lines = re.findall(r"^[ \t]*(#check[^\r\n]*)$", target["full_source_utf8"], re.M)
        if (diagnostic_lines != specification["diagnostic_directives"]
                or target["literal_diagnostic_directives"] != specification["diagnostic_directives"]
                or target["ordered_diagnostic_names"] != specification["diagnostic_names"]):
            raise RuntimeError("Structural prefix diagnostic whitelist differs")
        target.update(source=source, source_utf8=target["full_source_utf8"],
                      audits=target["exact_ordered_audit_names"],
                      imported_audits=target["exact_ordered_imported_audit_names"],
                      full_imported_type_names=[b["qualified_name"] for b in target["imported_type_bindings"]],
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
            or CATALOG["audit_vector"] != [1, 0, 0, 0, 0, 9]
            or CATALOG["imported_full_type_vector"] != [1, 4, 4, 4, 4, 19]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact five-edge Observation policy or audit vector differs")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    validate_zero_entry_evidence()
    assert_continuation_paths_absent()
    configure_deadline()
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 6, "inline_audits": 10, "imported_audits": 10,
        "imported_full_type_assertions": 36, "source_diagnostic_lines": 222,
        "accepted": 6, "owned_PASS": 8, "native_inline_only": 0,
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
    if len(ARTIFACT_HISTORY) >= 23:
        raise RuntimeError("Finite twenty-three controller artifacts exhausted; one separate fallback is reserved")
    package, package_id = package_files(label, paths)
    private = ROOT / "transport_private"
    private.mkdir(exist_ok=True)
    out_path, err_path = private / (label + ".out"), private / (label + ".err")
    output_path = private / (label + ".outputs")
    output_path.touch(mode=0o600, exist_ok=False)
    name = "original196-prebadge-observation-part03-stack-repair-five-continuations-current14-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_OBSERVATION_FOURTEEN_COPY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 6, "original_FULL_PASS_providers": 8,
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
    type_names = (target["full_imported_type_names"]
                  if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX"
                  else target["imported_type_check_names"])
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
              "expected_existing_api_type_checks": type_names,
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
                "names": type_names,
                "command_template": ("LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_AND_EXACT_ORDERED_AXIOM_REPORTS"
                                     if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX"
                                     else "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"),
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
                       "imported_api_type_checks": type_names,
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
        or re.fullmatch(r"/contents/" + re.escape(CONTINUATION_PREFIX)
                        + r"/(?:" + "|".join(CONTINUED_SOURCES) + r")\.json\?ref=main", path)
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
                "status": "UNENTERED_BLOCKED"},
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
    if (block.get("schema") != "FFBA_ROOT_OBSERVATION_PART03_REPAIR_FIVE_CONTINUATIONS_CURRENT14_ADMISSIONS_V1"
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
    if len(INITIAL_PROVIDER_MODULES) != 14:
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
        CONTROL_STAGE = "EXACT_FOURTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_ONE_FRESH_AND_FIVE_HELD_OBSERVATION_CHECKS"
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
