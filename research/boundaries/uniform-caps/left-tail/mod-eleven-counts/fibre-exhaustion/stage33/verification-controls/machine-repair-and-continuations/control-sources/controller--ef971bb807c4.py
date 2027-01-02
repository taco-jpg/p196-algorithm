#!/usr/bin/env python3
"""One fresh measured CompactMachine repair and four unchanged original zero-entry continuations.
Exactly twenty-three accepted providers are copied, including original Words544a.
Root alone freezes, activates and creates the original or continuation source bindings.
All legacy qualifications, original source claims and process/resource guards remain in force.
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
PREFIX = "research/checkpoints/original196-stage33-machine-repair-four-continuations-current23-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original196-stage33-machine-repair-four-continuations-current23-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8211901373
CLAIM_MARKER = "ORIGINAL196_STAGE33_MACHINE_REPAIR_FOUR_CONTINUATIONS_CURRENT23_ARTIFACT_ONLY_HOSTED_RESERVED"
TARGET_SOURCES = ("994a7e69a80cafe30ba2e1c873d86e76fa3ee70b", "deefa852a33bb36b3453898fae41bbe482581f65", "81c24ad8b1b0c5de670a61e5593f8c045ab45866", "eb6427cbfece9037750ae3695212b676c13b1303", "d144cb12e030ff07054a1e98d8aeba520c99434f")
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

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3", "bcc6e37845e38b79d19f76624d9a71be148ff7c9", "4352d49a986003e9fe1dab52714233109faf099a", "3909b7a1d8a2e90fd84dc0aa376965aa60342407", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "48e519de0dbdbcdeb43144a855bc56de75e0bb3e", "ebc1388c7ac2776911ea7f8224180d89d18bf9fb", "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "b8cbeabbe2e037a3d2c899002acb4b447609b163", "e44b8bfe5361720837db4ebccad28e9d7ac8a2da", "aa53a52fc6d4303d5159678e05e26d092df3f56d", "cec139129bd249c277312632f7dc9a6589dd71ab", "0bbb3d636457794a2c78b871bd5b1232e62509af", "4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb", "936e2df6389e74e4d020f2faee2bf9aea77d8f0f", "9db953ecf6fdbe4ab107beeda095cc908102065d", "27a2eeb40209a286211c29655cb4267722821a76", "0090cae452815e673d5cae15f407dfadf7060fd1")
ROOT_BINDINGS = {}
CONTINUED_SOURCES = ("deefa852a33bb36b3453898fae41bbe482581f65", "81c24ad8b1b0c5de670a61e5593f8c045ab45866", "eb6427cbfece9037750ae3695212b676c13b1303", "d144cb12e030ff07054a1e98d8aeba520c99434f")
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
ZERO_ENTRY_POLICY = json.loads("{\"original_binding_schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"original_admission_schema\":\"FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1\",\"original_admission_begin\":\"<!-- FFBA_ROOT_STAGE33_SIX22_REPAIR02_FILE_ADMISSIONS_V1 -->\",\"original_admission_end\":\"<!-- /FFBA_ROOT_STAGE33_SIX22_REPAIR02_FILE_ADMISSIONS_V1 -->\",\"current_binding_schema\":\"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1\",\"current_admission_schema\":\"FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1\",\"continuation_entry_schema\":\"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1\",\"continuation_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"maximum_continuation_claims_per_source\":1,\"maximum_total_compiler_entries_per_source\":1,\"recursive_continuation\":false,\"old_run_retry\":false,\"old_global_file_overwrites\":0,\"global_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries\",\"continuation_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations\",\"per_native_guard_metadata_seconds\":60,\"current_paths_absence\":\"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION\",\"no_new_native_authority\":\"Requires separate assembled CONTROL, Root freeze, exact unique ACTIVATE, supported original continuation create_file success, and current parent all-gates PASS before child local reservation or any Popen.\",\"schema\":\"ORIGINAL196_STAGE33_MACHINE_REPAIR_FOUR_HELD_ZERO_ENTRY_POLICY_V1\",\"status\":\"PREPARED_EXACT_ORIGINAL_ZERO_ENTRY_POLICY_NO_CURRENT_ENTRY_AUTHORITY\",\"original_run_id\":\"53228515945\",\"original_job_id\":164835776800,\"original_head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"original_workflow_id\":477309663,\"original_workflow_path\":\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\",\"original_job_name\":\"Original196 stage33 first SIX current22 repair02 artifact-only\",\"original_owner_anchor\":8211901373,\"original_claim_marker\":\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\",\"pins\":{\"original_manifest\":{\"bytes\":103532,\"sha256\":\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\",\"git_blob\":\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\"},\"original_controller\":{\"bytes\":339694,\"sha256\":\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\",\"git_blob\":\"606fe87b57844000138ef17a3f8413ce645fbc34\"},\"original_source_catalog\":{\"bytes\":1608045,\"sha256\":\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\",\"git_blob\":\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\"},\"original_provider_catalog\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"terminal_summary\":{\"bytes\":55674,\"sha256\":\"da519aca76c87222aa50b1fcfd7b047770cefc2110ef18f0969b59b2e88249cf\",\"git_blob\":\"10284cbf1c367d7369884b386e737fc6053176d5\"},\"adoption\":{\"bytes\":4669,\"sha256\":\"e4f87684c970e435d45a9bffafc64e156e2e0521fd43f77d8e1723d3bd800671\",\"git_blob\":\"d9cd77161adb4f2d2130f07d31e288f797344531\"},\"original_admission\":{\"bytes\":5340,\"sha256\":\"11b4ccb7acae3e453d12aa327188b8bac1160cc2304920a9e47c147b9045416c\",\"git_blob\":\"bed7b7b375c7b0ce3387c0d8b1bb2782f34d7ac1\"},\"original_failed_parent_receipt\":{\"bytes\":117944,\"sha256\":\"8aeb0d53bfb16497e0c10cacae5777e881eb49ef8d5fbf69f817a1b60cf79a11\",\"git_blob\":\"2cc190e1365212d06c8017a56a891428ba7e1087\"},\"selected_parent_delta\":{\"bytes\":5803,\"sha256\":\"7d03f86f678af80043bcadaaad2645b72ecdd6484dcf0ac7cf858df39bb5da72\",\"git_blob\":\"3b43119b8f1bfec0cecaca974fdbb68191bc0fc1\"},\"accepted_words_receipt\":{\"bytes\":44379,\"sha256\":\"5f8f4eb4a30b70d29abe3c4eea488bd866ed5ebc8d7fa14df9abc9c4cf7232ff\",\"git_blob\":\"aaba22171d70c30c38fe87a18c4d219eb398b325\"},\"accepted_words_adoption\":{\"bytes\":5388,\"sha256\":\"32c79433512892d677a49fb75ae7c549ca772634f18a04b31a9573acd41bb20c\",\"git_blob\":\"4bd390ed8da35b25703da27100dce0ca24b72f74\"},\"original_target_2_custody\":{\"bytes\":97581,\"sha256\":\"f7934b6c4dda8e84b33e763571294649a49377d5ab341ce6732949e971f5a543\",\"git_blob\":\"87f5ccda027b2f0061f097a53d0d000860430e26\"},\"original_target_4_custody\":{\"bytes\":93807,\"sha256\":\"260d4f3a257442c6dc79dc60630d9cd30dbd078475d268e7fe957a21f7634717\",\"git_blob\":\"03c551a68851f516fc19ca642a2e2a875e0f7b82\"},\"original_target_5_custody\":{\"bytes\":98955,\"sha256\":\"6850f8aa0e4b6c5c3a794a0fd845175b5a19f26aa19afdea922b54bed9b337fc\",\"git_blob\":\"394f9d5488b101e2f25a3c7c7be193f324b4a476\"},\"original_target_6_custody\":{\"bytes\":89901,\"sha256\":\"e370d22277550ae4ea38c5e52c35f9c5a21ba8897902de5fc6fc0f0410496637\",\"git_blob\":\"6d71680afb5be844d1683f4dcbfccb677b1f1dd0\"}},\"original_terminal_disposition\":[{\"source\":{\"bytes\":77696,\"sha256\":\"9c979140d5d9ea74d1e4c647b9548a01af77c467bb40d9657c10235584108762\",\"git_blob\":\"0090cae452815e673d5cae15f407dfadf7060fd1\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"invocations\":1,\"original_entry_is_null\":false},{\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"invocations\":1,\"original_entry_is_null\":false},{\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true},{\"source\":{\"bytes\":1320514,\"sha256\":\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\",\"git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry_is_null\":true}],\"original_entry_invariant_functions\":{\"run_cohort\":{\"identity\":{\"bytes\":797,\"sha256\":\"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866\",\"git_blob\":\"2015e9d3f24a379edb6ccc87081b0f9ec7931538\"},\"start_utf8\":308014,\"end_utf8\":308811,\"qualification\":\"Complete original function bytes; exact sole-entry and blocker control flow retained.\"},\"record_unentered\":{\"identity\":{\"bytes\":1323,\"sha256\":\"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948\",\"git_blob\":\"dbcba05f4ca36efc9955988a46ad30e3947e9929\"},\"start_utf8\":306257,\"end_utf8\":307580,\"qualification\":\"Complete original function bytes; exact sole-entry and blocker control flow retained.\"},\"finish_unentered\":{\"identity\":{\"bytes\":434,\"sha256\":\"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b\",\"git_blob\":\"38b5e14681b1760926633283d3ded66beb532ca1\"},\"start_utf8\":307580,\"end_utf8\":308014,\"qualification\":\"Complete original function bytes; exact sole-entry and blocker control flow retained.\"},\"check_target\":{\"identity\":{\"bytes\":7370,\"sha256\":\"3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461\",\"git_blob\":\"94ee712fe1f0215bfe0ec85a88837e5d5a4575e4\"},\"start_utf8\":298887,\"end_utf8\":306257,\"qualification\":\"Complete original function bytes; exact sole-entry and blocker control flow retained.\"},\"reserve_original\":{\"identity\":{\"bytes\":978,\"sha256\":\"589ecb3c63e07b98b292828e200275cbb54be2cb5ea6df759a49e4d2cd1cd480\",\"git_blob\":\"02138a52d3b0fe3939e14974d9f50235f305dc5d\"},\"start_utf8\":335016,\"end_utf8\":335994,\"qualification\":\"Complete original function bytes; exact sole-entry and blocker control flow retained.\"},\"main\":{\"identity\":{\"bytes\":3652,\"sha256\":\"95208fae1167a56abedd1fbca34f35edc0d65f77cfe400f3471dd462ffdd519e\",\"git_blob\":\"c11d1931a966fc5db7704b39de02c0334fbec198\"},\"start_utf8\":335994,\"end_utf8\":339646,\"qualification\":\"Complete original function bytes; exact sole-entry and blocker control flow retained.\"}},\"source_contracts\":[{\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"original_target_index\":2,\"current_target_index\":2,\"original_summary_row\":{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"expected_public_theorem_audits\":6,\"expected_imported_axiom_reports\":6,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target002.json\",\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"original_entry\":null},\"original_disposition_row\":{\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"original_root_binding_remains_held\":true},\"original_summary_record\":{\"container\":{\"bytes\":55674,\"sha256\":\"da519aca76c87222aa50b1fcfd7b047770cefc2110ef18f0969b59b2e88249cf\",\"git_blob\":\"10284cbf1c367d7369884b386e737fc6053176d5\"},\"json_pointer\":\"/targets/1\",\"kind\":\"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT\"},\"original_creation_pin_key\":\"original_target_2_custody\",\"original_binding_identity\":{\"bytes\":12131,\"sha256\":\"5d91abc78335999586fc6fae4f1b879aaf7e15aa4d57f368a296a2481e2f6215\",\"git_blob\":\"60afe710221b04333f160a998bd78f2fad3056b6\"},\"original_binding_commit\":\"8a100de42cade71575a88daa86543b57024e6e20\",\"original_binding_parent\":\"6cc40597fdb0dc128b2b0517bb15fb17e0a40a0f\",\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/deefa852a33bb36b3453898fae41bbe482581f65.json\",\"original_binding_full_utf8\":\"{\\n  \\\"schema\\\": \\\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\\\",\\n  \\\"status\\\": \\\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\\\",\\n  \\\"repository\\\": \\\"taco-jpg/p196-algorithm\\\",\\n  \\\"branch\\\": \\\"main\\\",\\n  \\\"run_id\\\": \\\"53228515945\\\",\\n  \\\"run_attempt\\\": 1,\\n  \\\"head\\\": \\\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\\\",\\n  \\\"workflow_id\\\": 477309663,\\n  \\\"workflow_path\\\": \\\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\\\",\\n  \\\"job_id\\\": 164835776800,\\n  \\\"job_name\\\": \\\"Original196 stage33 first SIX current22 repair02 artifact-only\\\",\\n  \\\"owner_anchor\\\": 8211901373,\\n  \\\"claim_marker\\\": \\\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\\\",\\n  \\\"manifest\\\": {\\n    \\\"bytes\\\": 103532,\\n    \\\"sha256\\\": \\\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\\\",\\n    \\\"git_blob\\\": \\\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\\\"\\n  },\\n  \\\"controller\\\": {\\n    \\\"bytes\\\": 339694,\\n    \\\"sha256\\\": \\\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\\\",\\n    \\\"git_blob\\\": \\\"606fe87b57844000138ef17a3f8413ce645fbc34\\\"\\n  },\\n  \\\"source_catalog\\\": {\\n    \\\"bytes\\\": 1608045,\\n    \\\"sha256\\\": \\\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\\\",\\n    \\\"git_blob\\\": \\\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\\\"\\n  },\\n  \\\"provider_catalog\\\": {\\n    \\\"bytes\\\": 69566,\\n    \\\"sha256\\\": \\\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\\\",\\n    \\\"git_blob\\\": \\\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\\\"\\n  },\\n  \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\\",\\n  \\\"source\\\": {\\n    \\\"bytes\\\": 95023,\\n    \\\"sha256\\\": \\\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\\\",\\n    \\\"git_blob\\\": \\\"deefa852a33bb36b3453898fae41bbe482581f65\\\"\\n  },\\n  \\\"ordered_audits\\\": [\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\\\"\\n  ],\\n  \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n  \\\"proof_claim\\\": \\\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\\\",\\n  \\\"max_original_compiler_entries\\\": 1,\\n  \\\"probe_artifact\\\": 18437136966,\\n  \\\"initial_context_artifact\\\": 18437196383,\\n  \\\"direct_project_dependency_plan\\\": [\\n    {\\n      \\\"kind\\\": \\\"PLANNED_EARLIER_FRESH_TARGET\\\",\\n      \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\\\",\\n      \\\"source\\\": {\\n        \\\"bytes\\\": 77696,\\n        \\\"sha256\\\": \\\"9c979140d5d9ea74d1e4c647b9548a01af77c467bb40d9657c10235584108762\\\",\\n        \\\"git_blob\\\": \\\"0090cae452815e673d5cae15f407dfadf7060fd1\\\"\\n      },\\n      \\\"target_index\\\": 1,\\n      \\\"ordered_audits\\\": [\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\\\"\\n      ],\\n      \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n      \\\"required_status\\\": \\\"REQUIRE_FULL_PASS\\\",\\n      \\\"object_resolution\\\": \\\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\\\"\\n    }\\n  ],\\n  \\\"fresh_dependency_policy\\\": \\\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\\\",\\n  \\\"excluded_prior_sources\\\": [\\n    \\\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\\\",\\n    \\\"fa94213c3d10530f50330b157349c529443bee13\\\",\\n    \\\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\\\",\\n    \\\"6ab2122ed38cae13d168bf7dceae145031444ab2\\\",\\n    \\\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\\\",\\n    \\\"fe56594243e8da4d78bed368abf4e62a2c21c65b\\\",\\n    \\\"819d42ea27ccca785917dab9d58b7ce9973a7a41\\\",\\n    \\\"332ee5edce5b6a054738fc04c453872647254d3a\\\",\\n    \\\"dbe843ed77be6b1cf5a6aa39140c39296903728d\\\",\\n    \\\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\\\",\\n    \\\"7698d0102016762e108876bf461522e678d01196\\\",\\n    \\\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\\\",\\n    \\\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\\\",\\n    \\\"9670e96b77b167c676142e515e626a68fd6b5786\\\",\\n    \\\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\\\",\\n    \\\"bcdf157c85229fc2f93a9371c5d486a067c04837\\\",\\n    \\\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\\\",\\n    \\\"e2e5036fcf38e72a14695630be909e2f9d610c3c\\\",\\n    \\\"737a86354873ae494fc0e5ee69defa255f7d1359\\\",\\n    \\\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\\\",\\n    \\\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\\\",\\n    \\\"b6801715aaa302bda2ee833019933f91a83f0810\\\",\\n    \\\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\\\",\\n    \\\"aaac7deb63d005a9235316c82f2adcf680439c60\\\",\\n    \\\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\\\",\\n    \\\"c16149178a2a264ba17b444c96318e295481724e\\\",\\n    \\\"6e00d0a1bd535bd72147559d2204b67092647eba\\\",\\n    \\\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\\\",\\n    \\\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\\\",\\n    \\\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\\\",\\n    \\\"eca14304955da1a39155a9e24ccc9684818708a3\\\",\\n    \\\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\\\",\\n    \\\"edcce14e0af076c2d5d8c876a9251729c6516537\\\",\\n    \\\"d94580f2fe56d20132962fc08a72745f004ffe13\\\",\\n    \\\"6fed135d1314f574562b7ccf6e09a63568a85221\\\",\\n    \\\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\\\",\\n    \\\"3a45701c54ebb8201a4501f3983a273109fb53cd\\\",\\n    \\\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\\\",\\n    \\\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\\\",\\n    \\\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\\\",\\n    \\\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\\\",\\n    \\\"6893e564a826aae08160435adfd2130a7749592d\\\",\\n    \\\"2cffb794c905141f3e024d8eb01f609cd78bfebb\\\",\\n    \\\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\\\",\\n    \\\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\\\",\\n    \\\"655218248ad33ec242e6a6f0cc72a6d23299c80c\\\",\\n    \\\"4443e48af386eb948f5a6e3596f19b62d08392ff\\\",\\n    \\\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\\\",\\n    \\\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\\\",\\n    \\\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\\\",\\n    \\\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\\\",\\n    \\\"6fec82011646e3f36fb2736223d71f4885a35d3a\\\",\\n    \\\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\\\",\\n    \\\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\\\",\\n    \\\"6215c4ecd3827f5098d7760004873120e2dc1b5f\\\",\\n    \\\"12d241d49009082da68ddba379f77fc3619f8815\\\",\\n    \\\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\\\",\\n    \\\"a335a1750fbddf2290e806f30ce25993c86c6fba\\\",\\n    \\\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\\\",\\n    \\\"976e2a254bce51bed7458ce1b19d361be5be35d3\\\",\\n    \\\"eda288f1cf28904757933e589eddf70b394b3e1c\\\",\\n    \\\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\\\",\\n    \\\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\\\",\\n    \\\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\\\",\\n    \\\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\\\",\\n    \\\"798722ed5828721f3a38bc7a512e04758ad6189e\\\",\\n    \\\"a86b89a9be75d3c620624b26d973d9fb963d2d40\\\",\\n    \\\"a374e33c8388147f47f32129a546e54163b4c873\\\",\\n    \\\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\\\",\\n    \\\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\\\",\\n    \\\"2e86b5f3502cae346edf047b015b4e2142486c10\\\",\\n    \\\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\\\",\\n    \\\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\\\",\\n    \\\"a19644906bf08a267956e5a8df2dbac809db615c\\\",\\n    \\\"611f364930a4b8b319cbba1a44d47bf9cc68a246\\\",\\n    \\\"0abe849e07db2c64a6d00143376e28ca54f1e756\\\",\\n    \\\"18213be9fe89f5fa504f82cda65dc20b7deefa74\\\",\\n    \\\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\\\",\\n    \\\"f493f640ff10c43a87e3fde5edd769f46df2f35c\\\",\\n    \\\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\\\",\\n    \\\"b242d60be936dd26116f250e40fdfb49a1bcb58b\\\",\\n    \\\"782e258924b989674cfe9332626598c2c1c4a127\\\",\\n    \\\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\\\",\\n    \\\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\\\",\\n    \\\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\\\",\\n    \\\"983a109f248b29c2a413f43c7f82ce6d494dc65c\\\",\\n    \\\"f428557eb582dfdbc6925dd60b281e16791852d4\\\",\\n    \\\"f4da57dd3f157386d559979369b7f1ec22c5ba13\\\",\\n    \\\"db9991b7f5898cd3869e6697e744ae22635cd38c\\\",\\n    \\\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\\\",\\n    \\\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\\\",\\n    \\\"eb39640d04a0918135fbc1d82389f1fba92dd109\\\",\\n    \\\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\\\",\\n    \\\"89e95cff67fb524738997c174733d2666ea25b79\\\",\\n    \\\"0eb4271719492802d0a05c5959af91a69dd622fb\\\",\\n    \\\"98144c761168f883ca7e32da6e266153fd18fa22\\\",\\n    \\\"ec1fe3f57f184ee91e675a67507b5f4646e52309\\\",\\n    \\\"62732d4dc2747c7e706d85d4aedfa82963fabb49\\\",\\n    \\\"39bb799a00da6c113ebffb1054a754d23b058c5d\\\",\\n    \\\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\\\",\\n    \\\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\\\",\\n    \\\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\\\",\\n    \\\"4dee19e50d833bfd96ce5d23646a37465c659c4e\\\",\\n    \\\"d789dc2bdbbac5519006679c2927121971c64155\\\",\\n    \\\"5e2514f514845c401c01a59118ed5ff14c3d8d89\\\",\\n    \\\"967a4bef1173586b5349f590443d64dd1c1464d3\\\",\\n    \\\"2005d037b228ef846acfcfee73f7d4f341829b48\\\",\\n    \\\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\\\",\\n    \\\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\\\",\\n    \\\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\\\",\\n    \\\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\\\",\\n    \\\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\\\",\\n    \\\"108f198d498187e01db13d67bf91decf2c48dd23\\\",\\n    \\\"bae048b057b3655f308d70a3a2714025bee2b5f5\\\",\\n    \\\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\\\",\\n    \\\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\\\",\\n    \\\"32a001ea3bd0359a9048f374b4a99787d29f9026\\\",\\n    \\\"f59fc1765be6c0044d8ab6d819de33277d1dd780\\\",\\n    \\\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\\\",\\n    \\\"e73756bf350397a471c4c2c1646daddc21aa0edb\\\",\\n    \\\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\\\",\\n    \\\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\\\",\\n    \\\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\\\",\\n    \\\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\\\",\\n    \\\"9a24550d2de2a7721d012966a395d3d244a88d6b\\\",\\n    \\\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\\\",\\n    \\\"da9eff3b22736311c3ce335633a875bfdb211e65\\\",\\n    \\\"1da8e621ef4539a14761c2170cda665835745d38\\\",\\n    \\\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\\\",\\n    \\\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\\\",\\n    \\\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\\\",\\n    \\\"4352d49a986003e9fe1dab52714233109faf099a\\\",\\n    \\\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\\\",\\n    \\\"358afe43829f10bb0a64179c2eb3875e44a39f61\\\",\\n    \\\"d27f9d79fb4526557efda01c6de45736e71461f2\\\",\\n    \\\"4574ec3d8d3a86efc5210b19c3714c761f57d780\\\",\\n    \\\"52a20d0ab91c4eaf509007603a416f1876ab014e\\\",\\n    \\\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\\\",\\n    \\\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\\\",\\n    \\\"8610cc84df29e818dbf7169ff52bf5093696adf1\\\",\\n    \\\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\\\",\\n    \\\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\\\",\\n    \\\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\\\",\\n    \\\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\\\",\\n    \\\"b8cbeabbe2e037a3d2c899002acb4b447609b163\\\",\\n    \\\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\\\",\\n    \\\"aa53a52fc6d4303d5159678e05e26d092df3f56d\\\",\\n    \\\"cec139129bd249c277312632f7dc9a6589dd71ab\\\",\\n    \\\"0bbb3d636457794a2c78b871bd5b1232e62509af\\\",\\n    \\\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\\\",\\n    \\\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\\\",\\n    \\\"9db953ecf6fdbe4ab107beeda095cc908102065d\\\",\\n    \\\"27a2eeb40209a286211c29655cb4267722821a76\\\"\\n  ],\\n  \\\"prior_http403_not_resolved_or_retried\\\": true,\\n  \\\"root_create_only_file_required\\\": true,\\n  \\\"global_entry_path\\\": \\\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/deefa852a33bb36b3453898fae41bbe482581f65.json\\\"\\n}\\n\",\"original_binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53228515945\",\"run_attempt\":1,\"head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"workflow_id\":477309663,\"workflow_path\":\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\",\"job_id\":164835776800,\"job_name\":\"Original196 stage33 first SIX current22 repair02 artifact-only\",\"owner_anchor\":8211901373,\"claim_marker\":\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\",\"manifest\":{\"bytes\":103532,\"sha256\":\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\",\"git_blob\":\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\"},\"controller\":{\"bytes\":339694,\"sha256\":\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\",\"git_blob\":\"606fe87b57844000138ef17a3f8413ce645fbc34\"},\"source_catalog\":{\"bytes\":1608045,\"sha256\":\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\",\"git_blob\":\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\"},\"provider_catalog\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18437136966,\"initial_context_artifact\":18437196383,\"direct_project_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":77696,\"sha256\":\"9c979140d5d9ea74d1e4c647b9548a01af77c467bb40d9657c10235584108762\",\"git_blob\":\"0090cae452815e673d5cae15f407dfadf7060fd1\"},\"target_index\":1,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\"4352d49a986003e9fe1dab52714233109faf099a\",\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\"cec139129bd249c277312632f7dc9a6589dd71ab\",\"0bbb3d636457794a2c78b871bd5b1232e62509af\",\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\"9db953ecf6fdbe4ab107beeda095cc908102065d\",\"27a2eeb40209a286211c29655cb4267722821a76\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/deefa852a33bb36b3453898fae41bbe482581f65.json\"},\"original_admission_entry\":{\"source_git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/deefa852a33bb36b3453898fae41bbe482581f65.json\",\"content_identity\":{\"bytes\":12131,\"sha256\":\"5d91abc78335999586fc6fae4f1b879aaf7e15aa4d57f368a296a2481e2f6215\",\"git_blob\":\"60afe710221b04333f160a998bd78f2fad3056b6\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"8a100de42cade71575a88daa86543b57024e6e20\"}},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":77696,\"sha256\":\"9c979140d5d9ea74d1e4c647b9548a01af77c467bb40d9657c10235584108762\",\"git_blob\":\"0090cae452815e673d5cae15f407dfadf7060fd1\"},\"target_index\":1,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"target_index\":1,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_native_entries\":0,\"maximum_total_source_native_entries\":1,\"recursive_continuation\":false,\"proposed_once_only_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/deefa852a33bb36b3453898fae41bbe482581f65.json\"},{\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"original_target_index\":4,\"current_target_index\":3,\"original_summary_row\":{\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"expected_public_theorem_audits\":7,\"expected_imported_axiom_reports\":7,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target004.json\",\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"original_entry\":null},\"original_disposition_row\":{\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"original_root_binding_remains_held\":true},\"original_summary_record\":{\"container\":{\"bytes\":55674,\"sha256\":\"da519aca76c87222aa50b1fcfd7b047770cefc2110ef18f0969b59b2e88249cf\",\"git_blob\":\"10284cbf1c367d7369884b386e737fc6053176d5\"},\"json_pointer\":\"/targets/3\",\"kind\":\"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT\"},\"original_creation_pin_key\":\"original_target_4_custody\",\"original_binding_identity\":{\"bytes\":11532,\"sha256\":\"6b90537ab28c67c23271e83498e9f750a9faa75c65d6d66b6179f2085b907920\",\"git_blob\":\"a9414f83fca7be26abc7b367341304bae08166e4\"},\"original_binding_commit\":\"8b73f5a1588079d64c02a3847795d7ed9ced80a0\",\"original_binding_parent\":\"f372d2c5d88ca9bc1ca5b003f94755542cd5405a\",\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\",\"original_binding_full_utf8\":\"{\\n  \\\"schema\\\": \\\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\\\",\\n  \\\"status\\\": \\\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\\\",\\n  \\\"repository\\\": \\\"taco-jpg/p196-algorithm\\\",\\n  \\\"branch\\\": \\\"main\\\",\\n  \\\"run_id\\\": \\\"53228515945\\\",\\n  \\\"run_attempt\\\": 1,\\n  \\\"head\\\": \\\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\\\",\\n  \\\"workflow_id\\\": 477309663,\\n  \\\"workflow_path\\\": \\\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\\\",\\n  \\\"job_id\\\": 164835776800,\\n  \\\"job_name\\\": \\\"Original196 stage33 first SIX current22 repair02 artifact-only\\\",\\n  \\\"owner_anchor\\\": 8211901373,\\n  \\\"claim_marker\\\": \\\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\\\",\\n  \\\"manifest\\\": {\\n    \\\"bytes\\\": 103532,\\n    \\\"sha256\\\": \\\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\\\",\\n    \\\"git_blob\\\": \\\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\\\"\\n  },\\n  \\\"controller\\\": {\\n    \\\"bytes\\\": 339694,\\n    \\\"sha256\\\": \\\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\\\",\\n    \\\"git_blob\\\": \\\"606fe87b57844000138ef17a3f8413ce645fbc34\\\"\\n  },\\n  \\\"source_catalog\\\": {\\n    \\\"bytes\\\": 1608045,\\n    \\\"sha256\\\": \\\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\\\",\\n    \\\"git_blob\\\": \\\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\\\"\\n  },\\n  \\\"provider_catalog\\\": {\\n    \\\"bytes\\\": 69566,\\n    \\\"sha256\\\": \\\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\\\",\\n    \\\"git_blob\\\": \\\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\\\"\\n  },\\n  \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\\\",\\n  \\\"source\\\": {\\n    \\\"bytes\\\": 9605,\\n    \\\"sha256\\\": \\\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\\\",\\n    \\\"git_blob\\\": \\\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\\\"\\n  },\\n  \\\"ordered_audits\\\": [\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\\\"\\n  ],\\n  \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n  \\\"proof_claim\\\": \\\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\\\",\\n  \\\"max_original_compiler_entries\\\": 1,\\n  \\\"probe_artifact\\\": 18437136966,\\n  \\\"initial_context_artifact\\\": 18437196383,\\n  \\\"direct_project_dependency_plan\\\": [\\n    {\\n      \\\"kind\\\": \\\"PLANNED_EARLIER_FRESH_TARGET\\\",\\n      \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\\\",\\n      \\\"source\\\": {\\n        \\\"bytes\\\": 95023,\\n        \\\"sha256\\\": \\\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\\\",\\n        \\\"git_blob\\\": \\\"deefa852a33bb36b3453898fae41bbe482581f65\\\"\\n      },\\n      \\\"target_index\\\": 2,\\n      \\\"ordered_audits\\\": [\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\\\"\\n      ],\\n      \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n      \\\"required_status\\\": \\\"REQUIRE_FULL_PASS\\\",\\n      \\\"object_resolution\\\": \\\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\\\"\\n    }\\n  ],\\n  \\\"fresh_dependency_policy\\\": \\\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\\\",\\n  \\\"excluded_prior_sources\\\": [\\n    \\\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\\\",\\n    \\\"fa94213c3d10530f50330b157349c529443bee13\\\",\\n    \\\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\\\",\\n    \\\"6ab2122ed38cae13d168bf7dceae145031444ab2\\\",\\n    \\\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\\\",\\n    \\\"fe56594243e8da4d78bed368abf4e62a2c21c65b\\\",\\n    \\\"819d42ea27ccca785917dab9d58b7ce9973a7a41\\\",\\n    \\\"332ee5edce5b6a054738fc04c453872647254d3a\\\",\\n    \\\"dbe843ed77be6b1cf5a6aa39140c39296903728d\\\",\\n    \\\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\\\",\\n    \\\"7698d0102016762e108876bf461522e678d01196\\\",\\n    \\\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\\\",\\n    \\\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\\\",\\n    \\\"9670e96b77b167c676142e515e626a68fd6b5786\\\",\\n    \\\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\\\",\\n    \\\"bcdf157c85229fc2f93a9371c5d486a067c04837\\\",\\n    \\\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\\\",\\n    \\\"e2e5036fcf38e72a14695630be909e2f9d610c3c\\\",\\n    \\\"737a86354873ae494fc0e5ee69defa255f7d1359\\\",\\n    \\\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\\\",\\n    \\\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\\\",\\n    \\\"b6801715aaa302bda2ee833019933f91a83f0810\\\",\\n    \\\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\\\",\\n    \\\"aaac7deb63d005a9235316c82f2adcf680439c60\\\",\\n    \\\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\\\",\\n    \\\"c16149178a2a264ba17b444c96318e295481724e\\\",\\n    \\\"6e00d0a1bd535bd72147559d2204b67092647eba\\\",\\n    \\\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\\\",\\n    \\\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\\\",\\n    \\\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\\\",\\n    \\\"eca14304955da1a39155a9e24ccc9684818708a3\\\",\\n    \\\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\\\",\\n    \\\"edcce14e0af076c2d5d8c876a9251729c6516537\\\",\\n    \\\"d94580f2fe56d20132962fc08a72745f004ffe13\\\",\\n    \\\"6fed135d1314f574562b7ccf6e09a63568a85221\\\",\\n    \\\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\\\",\\n    \\\"3a45701c54ebb8201a4501f3983a273109fb53cd\\\",\\n    \\\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\\\",\\n    \\\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\\\",\\n    \\\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\\\",\\n    \\\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\\\",\\n    \\\"6893e564a826aae08160435adfd2130a7749592d\\\",\\n    \\\"2cffb794c905141f3e024d8eb01f609cd78bfebb\\\",\\n    \\\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\\\",\\n    \\\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\\\",\\n    \\\"655218248ad33ec242e6a6f0cc72a6d23299c80c\\\",\\n    \\\"4443e48af386eb948f5a6e3596f19b62d08392ff\\\",\\n    \\\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\\\",\\n    \\\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\\\",\\n    \\\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\\\",\\n    \\\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\\\",\\n    \\\"6fec82011646e3f36fb2736223d71f4885a35d3a\\\",\\n    \\\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\\\",\\n    \\\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\\\",\\n    \\\"6215c4ecd3827f5098d7760004873120e2dc1b5f\\\",\\n    \\\"12d241d49009082da68ddba379f77fc3619f8815\\\",\\n    \\\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\\\",\\n    \\\"a335a1750fbddf2290e806f30ce25993c86c6fba\\\",\\n    \\\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\\\",\\n    \\\"976e2a254bce51bed7458ce1b19d361be5be35d3\\\",\\n    \\\"eda288f1cf28904757933e589eddf70b394b3e1c\\\",\\n    \\\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\\\",\\n    \\\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\\\",\\n    \\\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\\\",\\n    \\\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\\\",\\n    \\\"798722ed5828721f3a38bc7a512e04758ad6189e\\\",\\n    \\\"a86b89a9be75d3c620624b26d973d9fb963d2d40\\\",\\n    \\\"a374e33c8388147f47f32129a546e54163b4c873\\\",\\n    \\\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\\\",\\n    \\\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\\\",\\n    \\\"2e86b5f3502cae346edf047b015b4e2142486c10\\\",\\n    \\\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\\\",\\n    \\\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\\\",\\n    \\\"a19644906bf08a267956e5a8df2dbac809db615c\\\",\\n    \\\"611f364930a4b8b319cbba1a44d47bf9cc68a246\\\",\\n    \\\"0abe849e07db2c64a6d00143376e28ca54f1e756\\\",\\n    \\\"18213be9fe89f5fa504f82cda65dc20b7deefa74\\\",\\n    \\\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\\\",\\n    \\\"f493f640ff10c43a87e3fde5edd769f46df2f35c\\\",\\n    \\\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\\\",\\n    \\\"b242d60be936dd26116f250e40fdfb49a1bcb58b\\\",\\n    \\\"782e258924b989674cfe9332626598c2c1c4a127\\\",\\n    \\\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\\\",\\n    \\\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\\\",\\n    \\\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\\\",\\n    \\\"983a109f248b29c2a413f43c7f82ce6d494dc65c\\\",\\n    \\\"f428557eb582dfdbc6925dd60b281e16791852d4\\\",\\n    \\\"f4da57dd3f157386d559979369b7f1ec22c5ba13\\\",\\n    \\\"db9991b7f5898cd3869e6697e744ae22635cd38c\\\",\\n    \\\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\\\",\\n    \\\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\\\",\\n    \\\"eb39640d04a0918135fbc1d82389f1fba92dd109\\\",\\n    \\\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\\\",\\n    \\\"89e95cff67fb524738997c174733d2666ea25b79\\\",\\n    \\\"0eb4271719492802d0a05c5959af91a69dd622fb\\\",\\n    \\\"98144c761168f883ca7e32da6e266153fd18fa22\\\",\\n    \\\"ec1fe3f57f184ee91e675a67507b5f4646e52309\\\",\\n    \\\"62732d4dc2747c7e706d85d4aedfa82963fabb49\\\",\\n    \\\"39bb799a00da6c113ebffb1054a754d23b058c5d\\\",\\n    \\\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\\\",\\n    \\\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\\\",\\n    \\\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\\\",\\n    \\\"4dee19e50d833bfd96ce5d23646a37465c659c4e\\\",\\n    \\\"d789dc2bdbbac5519006679c2927121971c64155\\\",\\n    \\\"5e2514f514845c401c01a59118ed5ff14c3d8d89\\\",\\n    \\\"967a4bef1173586b5349f590443d64dd1c1464d3\\\",\\n    \\\"2005d037b228ef846acfcfee73f7d4f341829b48\\\",\\n    \\\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\\\",\\n    \\\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\\\",\\n    \\\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\\\",\\n    \\\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\\\",\\n    \\\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\\\",\\n    \\\"108f198d498187e01db13d67bf91decf2c48dd23\\\",\\n    \\\"bae048b057b3655f308d70a3a2714025bee2b5f5\\\",\\n    \\\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\\\",\\n    \\\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\\\",\\n    \\\"32a001ea3bd0359a9048f374b4a99787d29f9026\\\",\\n    \\\"f59fc1765be6c0044d8ab6d819de33277d1dd780\\\",\\n    \\\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\\\",\\n    \\\"e73756bf350397a471c4c2c1646daddc21aa0edb\\\",\\n    \\\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\\\",\\n    \\\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\\\",\\n    \\\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\\\",\\n    \\\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\\\",\\n    \\\"9a24550d2de2a7721d012966a395d3d244a88d6b\\\",\\n    \\\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\\\",\\n    \\\"da9eff3b22736311c3ce335633a875bfdb211e65\\\",\\n    \\\"1da8e621ef4539a14761c2170cda665835745d38\\\",\\n    \\\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\\\",\\n    \\\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\\\",\\n    \\\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\\\",\\n    \\\"4352d49a986003e9fe1dab52714233109faf099a\\\",\\n    \\\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\\\",\\n    \\\"358afe43829f10bb0a64179c2eb3875e44a39f61\\\",\\n    \\\"d27f9d79fb4526557efda01c6de45736e71461f2\\\",\\n    \\\"4574ec3d8d3a86efc5210b19c3714c761f57d780\\\",\\n    \\\"52a20d0ab91c4eaf509007603a416f1876ab014e\\\",\\n    \\\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\\\",\\n    \\\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\\\",\\n    \\\"8610cc84df29e818dbf7169ff52bf5093696adf1\\\",\\n    \\\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\\\",\\n    \\\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\\\",\\n    \\\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\\\",\\n    \\\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\\\",\\n    \\\"b8cbeabbe2e037a3d2c899002acb4b447609b163\\\",\\n    \\\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\\\",\\n    \\\"aa53a52fc6d4303d5159678e05e26d092df3f56d\\\",\\n    \\\"cec139129bd249c277312632f7dc9a6589dd71ab\\\",\\n    \\\"0bbb3d636457794a2c78b871bd5b1232e62509af\\\",\\n    \\\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\\\",\\n    \\\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\\\",\\n    \\\"9db953ecf6fdbe4ab107beeda095cc908102065d\\\",\\n    \\\"27a2eeb40209a286211c29655cb4267722821a76\\\"\\n  ],\\n  \\\"prior_http403_not_resolved_or_retried\\\": true,\\n  \\\"root_create_only_file_required\\\": true,\\n  \\\"global_entry_path\\\": \\\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\\\"\\n}\\n\",\"original_binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53228515945\",\"run_attempt\":1,\"head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"workflow_id\":477309663,\"workflow_path\":\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\",\"job_id\":164835776800,\"job_name\":\"Original196 stage33 first SIX current22 repair02 artifact-only\",\"owner_anchor\":8211901373,\"claim_marker\":\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\",\"manifest\":{\"bytes\":103532,\"sha256\":\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\",\"git_blob\":\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\"},\"controller\":{\"bytes\":339694,\"sha256\":\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\",\"git_blob\":\"606fe87b57844000138ef17a3f8413ce645fbc34\"},\"source_catalog\":{\"bytes\":1608045,\"sha256\":\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\",\"git_blob\":\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\"},\"provider_catalog\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18437136966,\"initial_context_artifact\":18437196383,\"direct_project_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"target_index\":2,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\"4352d49a986003e9fe1dab52714233109faf099a\",\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\"cec139129bd249c277312632f7dc9a6589dd71ab\",\"0bbb3d636457794a2c78b871bd5b1232e62509af\",\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\"9db953ecf6fdbe4ab107beeda095cc908102065d\",\"27a2eeb40209a286211c29655cb4267722821a76\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\"},\"original_admission_entry\":{\"source_git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\",\"content_identity\":{\"bytes\":11532,\"sha256\":\"6b90537ab28c67c23271e83498e9f750a9faa75c65d6d66b6179f2085b907920\",\"git_blob\":\"a9414f83fca7be26abc7b367341304bae08166e4\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"8b73f5a1588079d64c02a3847795d7ed9ced80a0\"}},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"target_index\":2,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"target_index\":2,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_native_entries\":0,\"maximum_total_source_native_entries\":1,\"recursive_continuation\":false,\"proposed_once_only_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/81c24ad8b1b0c5de670a61e5593f8c045ab45866.json\"},{\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"P196.OriginalCountObserver.StageThirtyThreeWords\"],\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"original_target_index\":5,\"current_target_index\":4,\"original_summary_row\":{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"expected_public_theorem_audits\":6,\"expected_imported_axiom_reports\":6,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target005.json\",\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\"],\"original_entry\":null},\"original_disposition_row\":{\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\"],\"original_root_binding_remains_held\":true},\"original_summary_record\":{\"container\":{\"bytes\":55674,\"sha256\":\"da519aca76c87222aa50b1fcfd7b047770cefc2110ef18f0969b59b2e88249cf\",\"git_blob\":\"10284cbf1c367d7369884b386e737fc6053176d5\"},\"json_pointer\":\"/targets/4\",\"kind\":\"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT\"},\"original_creation_pin_key\":\"original_target_5_custody\",\"original_binding_identity\":{\"bytes\":12296,\"sha256\":\"d02c76a5d8ce88dfd7e0d2c6d13c387022cf0de469dbde37b695544f159960ad\",\"git_blob\":\"e3437b5b9a81f90a5ed20a06562526e601b714e0\"},\"original_binding_commit\":\"de5dba0ab27a8281b63a4297249f40eaea36d2b6\",\"original_binding_parent\":\"8b73f5a1588079d64c02a3847795d7ed9ced80a0\",\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/eb6427cbfece9037750ae3695212b676c13b1303.json\",\"original_binding_full_utf8\":\"{\\n  \\\"schema\\\": \\\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\\\",\\n  \\\"status\\\": \\\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\\\",\\n  \\\"repository\\\": \\\"taco-jpg/p196-algorithm\\\",\\n  \\\"branch\\\": \\\"main\\\",\\n  \\\"run_id\\\": \\\"53228515945\\\",\\n  \\\"run_attempt\\\": 1,\\n  \\\"head\\\": \\\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\\\",\\n  \\\"workflow_id\\\": 477309663,\\n  \\\"workflow_path\\\": \\\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\\\",\\n  \\\"job_id\\\": 164835776800,\\n  \\\"job_name\\\": \\\"Original196 stage33 first SIX current22 repair02 artifact-only\\\",\\n  \\\"owner_anchor\\\": 8211901373,\\n  \\\"claim_marker\\\": \\\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\\\",\\n  \\\"manifest\\\": {\\n    \\\"bytes\\\": 103532,\\n    \\\"sha256\\\": \\\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\\\",\\n    \\\"git_blob\\\": \\\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\\\"\\n  },\\n  \\\"controller\\\": {\\n    \\\"bytes\\\": 339694,\\n    \\\"sha256\\\": \\\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\\\",\\n    \\\"git_blob\\\": \\\"606fe87b57844000138ef17a3f8413ce645fbc34\\\"\\n  },\\n  \\\"source_catalog\\\": {\\n    \\\"bytes\\\": 1608045,\\n    \\\"sha256\\\": \\\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\\\",\\n    \\\"git_blob\\\": \\\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\\\"\\n  },\\n  \\\"provider_catalog\\\": {\\n    \\\"bytes\\\": 69566,\\n    \\\"sha256\\\": \\\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\\\",\\n    \\\"git_blob\\\": \\\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\\\"\\n  },\\n  \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\\\",\\n  \\\"source\\\": {\\n    \\\"bytes\\\": 7511,\\n    \\\"sha256\\\": \\\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\\\",\\n    \\\"git_blob\\\": \\\"eb6427cbfece9037750ae3695212b676c13b1303\\\"\\n  },\\n  \\\"ordered_audits\\\": [\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\\\",\\n    \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\\\"\\n  ],\\n  \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n  \\\"proof_claim\\\": \\\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\\\",\\n  \\\"max_original_compiler_entries\\\": 1,\\n  \\\"probe_artifact\\\": 18437136966,\\n  \\\"initial_context_artifact\\\": 18437196383,\\n  \\\"direct_project_dependency_plan\\\": [\\n    {\\n      \\\"kind\\\": \\\"PLANNED_EARLIER_FRESH_TARGET\\\",\\n      \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\\\",\\n      \\\"source\\\": {\\n        \\\"bytes\\\": 9605,\\n        \\\"sha256\\\": \\\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\\\",\\n        \\\"git_blob\\\": \\\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\\\"\\n      },\\n      \\\"target_index\\\": 4,\\n      \\\"ordered_audits\\\": [\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\\\"\\n      ],\\n      \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n      \\\"required_status\\\": \\\"REQUIRE_FULL_PASS\\\",\\n      \\\"object_resolution\\\": \\\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\\\"\\n    },\\n    {\\n      \\\"kind\\\": \\\"PLANNED_EARLIER_FRESH_TARGET\\\",\\n      \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeWords\\\",\\n      \\\"source\\\": {\\n        \\\"bytes\\\": 15286,\\n        \\\"sha256\\\": \\\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\\\",\\n        \\\"git_blob\\\": \\\"544a3eaefcee1d7be43e7379253c783bea3f09a0\\\"\\n      },\\n      \\\"target_index\\\": 3,\\n      \\\"ordered_audits\\\": [\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\\\"\\n      ],\\n      \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n      \\\"required_status\\\": \\\"REQUIRE_FULL_PASS\\\",\\n      \\\"object_resolution\\\": \\\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\\\"\\n    }\\n  ],\\n  \\\"fresh_dependency_policy\\\": \\\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\\\",\\n  \\\"excluded_prior_sources\\\": [\\n    \\\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\\\",\\n    \\\"fa94213c3d10530f50330b157349c529443bee13\\\",\\n    \\\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\\\",\\n    \\\"6ab2122ed38cae13d168bf7dceae145031444ab2\\\",\\n    \\\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\\\",\\n    \\\"fe56594243e8da4d78bed368abf4e62a2c21c65b\\\",\\n    \\\"819d42ea27ccca785917dab9d58b7ce9973a7a41\\\",\\n    \\\"332ee5edce5b6a054738fc04c453872647254d3a\\\",\\n    \\\"dbe843ed77be6b1cf5a6aa39140c39296903728d\\\",\\n    \\\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\\\",\\n    \\\"7698d0102016762e108876bf461522e678d01196\\\",\\n    \\\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\\\",\\n    \\\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\\\",\\n    \\\"9670e96b77b167c676142e515e626a68fd6b5786\\\",\\n    \\\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\\\",\\n    \\\"bcdf157c85229fc2f93a9371c5d486a067c04837\\\",\\n    \\\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\\\",\\n    \\\"e2e5036fcf38e72a14695630be909e2f9d610c3c\\\",\\n    \\\"737a86354873ae494fc0e5ee69defa255f7d1359\\\",\\n    \\\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\\\",\\n    \\\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\\\",\\n    \\\"b6801715aaa302bda2ee833019933f91a83f0810\\\",\\n    \\\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\\\",\\n    \\\"aaac7deb63d005a9235316c82f2adcf680439c60\\\",\\n    \\\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\\\",\\n    \\\"c16149178a2a264ba17b444c96318e295481724e\\\",\\n    \\\"6e00d0a1bd535bd72147559d2204b67092647eba\\\",\\n    \\\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\\\",\\n    \\\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\\\",\\n    \\\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\\\",\\n    \\\"eca14304955da1a39155a9e24ccc9684818708a3\\\",\\n    \\\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\\\",\\n    \\\"edcce14e0af076c2d5d8c876a9251729c6516537\\\",\\n    \\\"d94580f2fe56d20132962fc08a72745f004ffe13\\\",\\n    \\\"6fed135d1314f574562b7ccf6e09a63568a85221\\\",\\n    \\\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\\\",\\n    \\\"3a45701c54ebb8201a4501f3983a273109fb53cd\\\",\\n    \\\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\\\",\\n    \\\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\\\",\\n    \\\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\\\",\\n    \\\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\\\",\\n    \\\"6893e564a826aae08160435adfd2130a7749592d\\\",\\n    \\\"2cffb794c905141f3e024d8eb01f609cd78bfebb\\\",\\n    \\\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\\\",\\n    \\\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\\\",\\n    \\\"655218248ad33ec242e6a6f0cc72a6d23299c80c\\\",\\n    \\\"4443e48af386eb948f5a6e3596f19b62d08392ff\\\",\\n    \\\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\\\",\\n    \\\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\\\",\\n    \\\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\\\",\\n    \\\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\\\",\\n    \\\"6fec82011646e3f36fb2736223d71f4885a35d3a\\\",\\n    \\\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\\\",\\n    \\\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\\\",\\n    \\\"6215c4ecd3827f5098d7760004873120e2dc1b5f\\\",\\n    \\\"12d241d49009082da68ddba379f77fc3619f8815\\\",\\n    \\\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\\\",\\n    \\\"a335a1750fbddf2290e806f30ce25993c86c6fba\\\",\\n    \\\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\\\",\\n    \\\"976e2a254bce51bed7458ce1b19d361be5be35d3\\\",\\n    \\\"eda288f1cf28904757933e589eddf70b394b3e1c\\\",\\n    \\\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\\\",\\n    \\\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\\\",\\n    \\\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\\\",\\n    \\\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\\\",\\n    \\\"798722ed5828721f3a38bc7a512e04758ad6189e\\\",\\n    \\\"a86b89a9be75d3c620624b26d973d9fb963d2d40\\\",\\n    \\\"a374e33c8388147f47f32129a546e54163b4c873\\\",\\n    \\\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\\\",\\n    \\\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\\\",\\n    \\\"2e86b5f3502cae346edf047b015b4e2142486c10\\\",\\n    \\\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\\\",\\n    \\\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\\\",\\n    \\\"a19644906bf08a267956e5a8df2dbac809db615c\\\",\\n    \\\"611f364930a4b8b319cbba1a44d47bf9cc68a246\\\",\\n    \\\"0abe849e07db2c64a6d00143376e28ca54f1e756\\\",\\n    \\\"18213be9fe89f5fa504f82cda65dc20b7deefa74\\\",\\n    \\\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\\\",\\n    \\\"f493f640ff10c43a87e3fde5edd769f46df2f35c\\\",\\n    \\\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\\\",\\n    \\\"b242d60be936dd26116f250e40fdfb49a1bcb58b\\\",\\n    \\\"782e258924b989674cfe9332626598c2c1c4a127\\\",\\n    \\\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\\\",\\n    \\\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\\\",\\n    \\\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\\\",\\n    \\\"983a109f248b29c2a413f43c7f82ce6d494dc65c\\\",\\n    \\\"f428557eb582dfdbc6925dd60b281e16791852d4\\\",\\n    \\\"f4da57dd3f157386d559979369b7f1ec22c5ba13\\\",\\n    \\\"db9991b7f5898cd3869e6697e744ae22635cd38c\\\",\\n    \\\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\\\",\\n    \\\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\\\",\\n    \\\"eb39640d04a0918135fbc1d82389f1fba92dd109\\\",\\n    \\\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\\\",\\n    \\\"89e95cff67fb524738997c174733d2666ea25b79\\\",\\n    \\\"0eb4271719492802d0a05c5959af91a69dd622fb\\\",\\n    \\\"98144c761168f883ca7e32da6e266153fd18fa22\\\",\\n    \\\"ec1fe3f57f184ee91e675a67507b5f4646e52309\\\",\\n    \\\"62732d4dc2747c7e706d85d4aedfa82963fabb49\\\",\\n    \\\"39bb799a00da6c113ebffb1054a754d23b058c5d\\\",\\n    \\\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\\\",\\n    \\\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\\\",\\n    \\\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\\\",\\n    \\\"4dee19e50d833bfd96ce5d23646a37465c659c4e\\\",\\n    \\\"d789dc2bdbbac5519006679c2927121971c64155\\\",\\n    \\\"5e2514f514845c401c01a59118ed5ff14c3d8d89\\\",\\n    \\\"967a4bef1173586b5349f590443d64dd1c1464d3\\\",\\n    \\\"2005d037b228ef846acfcfee73f7d4f341829b48\\\",\\n    \\\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\\\",\\n    \\\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\\\",\\n    \\\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\\\",\\n    \\\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\\\",\\n    \\\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\\\",\\n    \\\"108f198d498187e01db13d67bf91decf2c48dd23\\\",\\n    \\\"bae048b057b3655f308d70a3a2714025bee2b5f5\\\",\\n    \\\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\\\",\\n    \\\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\\\",\\n    \\\"32a001ea3bd0359a9048f374b4a99787d29f9026\\\",\\n    \\\"f59fc1765be6c0044d8ab6d819de33277d1dd780\\\",\\n    \\\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\\\",\\n    \\\"e73756bf350397a471c4c2c1646daddc21aa0edb\\\",\\n    \\\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\\\",\\n    \\\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\\\",\\n    \\\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\\\",\\n    \\\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\\\",\\n    \\\"9a24550d2de2a7721d012966a395d3d244a88d6b\\\",\\n    \\\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\\\",\\n    \\\"da9eff3b22736311c3ce335633a875bfdb211e65\\\",\\n    \\\"1da8e621ef4539a14761c2170cda665835745d38\\\",\\n    \\\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\\\",\\n    \\\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\\\",\\n    \\\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\\\",\\n    \\\"4352d49a986003e9fe1dab52714233109faf099a\\\",\\n    \\\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\\\",\\n    \\\"358afe43829f10bb0a64179c2eb3875e44a39f61\\\",\\n    \\\"d27f9d79fb4526557efda01c6de45736e71461f2\\\",\\n    \\\"4574ec3d8d3a86efc5210b19c3714c761f57d780\\\",\\n    \\\"52a20d0ab91c4eaf509007603a416f1876ab014e\\\",\\n    \\\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\\\",\\n    \\\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\\\",\\n    \\\"8610cc84df29e818dbf7169ff52bf5093696adf1\\\",\\n    \\\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\\\",\\n    \\\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\\\",\\n    \\\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\\\",\\n    \\\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\\\",\\n    \\\"b8cbeabbe2e037a3d2c899002acb4b447609b163\\\",\\n    \\\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\\\",\\n    \\\"aa53a52fc6d4303d5159678e05e26d092df3f56d\\\",\\n    \\\"cec139129bd249c277312632f7dc9a6589dd71ab\\\",\\n    \\\"0bbb3d636457794a2c78b871bd5b1232e62509af\\\",\\n    \\\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\\\",\\n    \\\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\\\",\\n    \\\"9db953ecf6fdbe4ab107beeda095cc908102065d\\\",\\n    \\\"27a2eeb40209a286211c29655cb4267722821a76\\\"\\n  ],\\n  \\\"prior_http403_not_resolved_or_retried\\\": true,\\n  \\\"root_create_only_file_required\\\": true,\\n  \\\"global_entry_path\\\": \\\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/eb6427cbfece9037750ae3695212b676c13b1303.json\\\"\\n}\\n\",\"original_binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53228515945\",\"run_attempt\":1,\"head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"workflow_id\":477309663,\"workflow_path\":\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\",\"job_id\":164835776800,\"job_name\":\"Original196 stage33 first SIX current22 repair02 artifact-only\",\"owner_anchor\":8211901373,\"claim_marker\":\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\",\"manifest\":{\"bytes\":103532,\"sha256\":\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\",\"git_blob\":\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\"},\"controller\":{\"bytes\":339694,\"sha256\":\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\",\"git_blob\":\"606fe87b57844000138ef17a3f8413ce645fbc34\"},\"source_catalog\":{\"bytes\":1608045,\"sha256\":\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\",\"git_blob\":\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\"},\"provider_catalog\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18437136966,\"initial_context_artifact\":18437196383,\"direct_project_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"target_index\":4,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"},{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"target_index\":3,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\",\"P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\"4352d49a986003e9fe1dab52714233109faf099a\",\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\"cec139129bd249c277312632f7dc9a6589dd71ab\",\"0bbb3d636457794a2c78b871bd5b1232e62509af\",\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\"9db953ecf6fdbe4ab107beeda095cc908102065d\",\"27a2eeb40209a286211c29655cb4267722821a76\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/eb6427cbfece9037750ae3695212b676c13b1303.json\"},\"original_admission_entry\":{\"source_git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/eb6427cbfece9037750ae3695212b676c13b1303.json\",\"content_identity\":{\"bytes\":12296,\"sha256\":\"d02c76a5d8ce88dfd7e0d2c6d13c387022cf0de469dbde37b695544f159960ad\",\"git_blob\":\"e3437b5b9a81f90a5ed20a06562526e601b714e0\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"de5dba0ab27a8281b63a4297249f40eaea36d2b6\"}},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"target_index\":4,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"},{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"target_index\":3,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeWords.weak_word_data\",\"P196.OriginalCountObserver.StageThirtyThreeWords.final_word_data\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"target_index\":3,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"},{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"object\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"}}],\"original_native_entries\":0,\"maximum_total_source_native_entries\":1,\"recursive_continuation\":false,\"proposed_once_only_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/eb6427cbfece9037750ae3695212b676c13b1303.json\"},{\"source\":{\"bytes\":1320514,\"sha256\":\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\",\"git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeReachData\",\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\"],\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Definitions-only finite reach-carrier data for the reviewed stage33 certificate. No new theorem or axiom-audit credit.\",\"original_target_index\":6,\"current_target_index\":5,\"original_summary_row\":{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeReachData\",\"source\":{\"bytes\":1320514,\"sha256\":\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\",\"git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Definitions-only finite reach-carrier data for the reviewed stage33 certificate. No new theorem or axiom-audit credit.\",\"expected_public_theorem_audits\":0,\"expected_imported_axiom_reports\":0,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target006.json\",\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\"],\"original_entry\":null},\"original_disposition_row\":{\"source\":{\"bytes\":1320514,\"sha256\":\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\",\"git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeReachData\",\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"blocked_by\":[\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\"],\"original_root_binding_remains_held\":true},\"original_summary_record\":{\"container\":{\"bytes\":55674,\"sha256\":\"da519aca76c87222aa50b1fcfd7b047770cefc2110ef18f0969b59b2e88249cf\",\"git_blob\":\"10284cbf1c367d7369884b386e737fc6053176d5\"},\"json_pointer\":\"/targets/5\",\"kind\":\"EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT\"},\"original_creation_pin_key\":\"original_target_6_custody\",\"original_binding_identity\":{\"bytes\":10918,\"sha256\":\"bb4ef2c91d77a8ec842f47353d82ac17b513f960134a847eecada3c8fe378907\",\"git_blob\":\"b4a9f0977cb122b3f24394f2b30f64581167aea1\"},\"original_binding_commit\":\"d58a3b687a76d19778aee55b8adef4887b53704d\",\"original_binding_parent\":\"de5dba0ab27a8281b63a4297249f40eaea36d2b6\",\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d144cb12e030ff07054a1e98d8aeba520c99434f.json\",\"original_binding_full_utf8\":\"{\\n  \\\"schema\\\": \\\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\\\",\\n  \\\"status\\\": \\\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\\\",\\n  \\\"repository\\\": \\\"taco-jpg/p196-algorithm\\\",\\n  \\\"branch\\\": \\\"main\\\",\\n  \\\"run_id\\\": \\\"53228515945\\\",\\n  \\\"run_attempt\\\": 1,\\n  \\\"head\\\": \\\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\\\",\\n  \\\"workflow_id\\\": 477309663,\\n  \\\"workflow_path\\\": \\\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\\\",\\n  \\\"job_id\\\": 164835776800,\\n  \\\"job_name\\\": \\\"Original196 stage33 first SIX current22 repair02 artifact-only\\\",\\n  \\\"owner_anchor\\\": 8211901373,\\n  \\\"claim_marker\\\": \\\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\\\",\\n  \\\"manifest\\\": {\\n    \\\"bytes\\\": 103532,\\n    \\\"sha256\\\": \\\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\\\",\\n    \\\"git_blob\\\": \\\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\\\"\\n  },\\n  \\\"controller\\\": {\\n    \\\"bytes\\\": 339694,\\n    \\\"sha256\\\": \\\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\\\",\\n    \\\"git_blob\\\": \\\"606fe87b57844000138ef17a3f8413ce645fbc34\\\"\\n  },\\n  \\\"source_catalog\\\": {\\n    \\\"bytes\\\": 1608045,\\n    \\\"sha256\\\": \\\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\\\",\\n    \\\"git_blob\\\": \\\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\\\"\\n  },\\n  \\\"provider_catalog\\\": {\\n    \\\"bytes\\\": 69566,\\n    \\\"sha256\\\": \\\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\\\",\\n    \\\"git_blob\\\": \\\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\\\"\\n  },\\n  \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeReachData\\\",\\n  \\\"source\\\": {\\n    \\\"bytes\\\": 1320514,\\n    \\\"sha256\\\": \\\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\\\",\\n    \\\"git_blob\\\": \\\"d144cb12e030ff07054a1e98d8aeba520c99434f\\\"\\n  },\\n  \\\"ordered_audits\\\": [],\\n  \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n  \\\"proof_claim\\\": \\\"Definitions-only finite reach-carrier data for the reviewed stage33 certificate. No new theorem or axiom-audit credit.\\\",\\n  \\\"max_original_compiler_entries\\\": 1,\\n  \\\"probe_artifact\\\": 18437136966,\\n  \\\"initial_context_artifact\\\": 18437196383,\\n  \\\"direct_project_dependency_plan\\\": [\\n    {\\n      \\\"kind\\\": \\\"PLANNED_EARLIER_FRESH_TARGET\\\",\\n      \\\"module\\\": \\\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\\\",\\n      \\\"source\\\": {\\n        \\\"bytes\\\": 7511,\\n        \\\"sha256\\\": \\\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\\\",\\n        \\\"git_blob\\\": \\\"eb6427cbfece9037750ae3695212b676c13b1303\\\"\\n      },\\n      \\\"target_index\\\": 5,\\n      \\\"ordered_audits\\\": [\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\\\",\\n        \\\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\\\"\\n      ],\\n      \\\"verification_scope\\\": \\\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\\\",\\n      \\\"required_status\\\": \\\"REQUIRE_FULL_PASS\\\",\\n      \\\"object_resolution\\\": \\\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\\\"\\n    }\\n  ],\\n  \\\"fresh_dependency_policy\\\": \\\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\\\",\\n  \\\"excluded_prior_sources\\\": [\\n    \\\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\\\",\\n    \\\"fa94213c3d10530f50330b157349c529443bee13\\\",\\n    \\\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\\\",\\n    \\\"6ab2122ed38cae13d168bf7dceae145031444ab2\\\",\\n    \\\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\\\",\\n    \\\"fe56594243e8da4d78bed368abf4e62a2c21c65b\\\",\\n    \\\"819d42ea27ccca785917dab9d58b7ce9973a7a41\\\",\\n    \\\"332ee5edce5b6a054738fc04c453872647254d3a\\\",\\n    \\\"dbe843ed77be6b1cf5a6aa39140c39296903728d\\\",\\n    \\\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\\\",\\n    \\\"7698d0102016762e108876bf461522e678d01196\\\",\\n    \\\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\\\",\\n    \\\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\\\",\\n    \\\"9670e96b77b167c676142e515e626a68fd6b5786\\\",\\n    \\\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\\\",\\n    \\\"bcdf157c85229fc2f93a9371c5d486a067c04837\\\",\\n    \\\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\\\",\\n    \\\"e2e5036fcf38e72a14695630be909e2f9d610c3c\\\",\\n    \\\"737a86354873ae494fc0e5ee69defa255f7d1359\\\",\\n    \\\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\\\",\\n    \\\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\\\",\\n    \\\"b6801715aaa302bda2ee833019933f91a83f0810\\\",\\n    \\\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\\\",\\n    \\\"aaac7deb63d005a9235316c82f2adcf680439c60\\\",\\n    \\\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\\\",\\n    \\\"c16149178a2a264ba17b444c96318e295481724e\\\",\\n    \\\"6e00d0a1bd535bd72147559d2204b67092647eba\\\",\\n    \\\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\\\",\\n    \\\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\\\",\\n    \\\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\\\",\\n    \\\"eca14304955da1a39155a9e24ccc9684818708a3\\\",\\n    \\\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\\\",\\n    \\\"edcce14e0af076c2d5d8c876a9251729c6516537\\\",\\n    \\\"d94580f2fe56d20132962fc08a72745f004ffe13\\\",\\n    \\\"6fed135d1314f574562b7ccf6e09a63568a85221\\\",\\n    \\\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\\\",\\n    \\\"3a45701c54ebb8201a4501f3983a273109fb53cd\\\",\\n    \\\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\\\",\\n    \\\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\\\",\\n    \\\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\\\",\\n    \\\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\\\",\\n    \\\"6893e564a826aae08160435adfd2130a7749592d\\\",\\n    \\\"2cffb794c905141f3e024d8eb01f609cd78bfebb\\\",\\n    \\\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\\\",\\n    \\\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\\\",\\n    \\\"655218248ad33ec242e6a6f0cc72a6d23299c80c\\\",\\n    \\\"4443e48af386eb948f5a6e3596f19b62d08392ff\\\",\\n    \\\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\\\",\\n    \\\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\\\",\\n    \\\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\\\",\\n    \\\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\\\",\\n    \\\"6fec82011646e3f36fb2736223d71f4885a35d3a\\\",\\n    \\\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\\\",\\n    \\\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\\\",\\n    \\\"6215c4ecd3827f5098d7760004873120e2dc1b5f\\\",\\n    \\\"12d241d49009082da68ddba379f77fc3619f8815\\\",\\n    \\\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\\\",\\n    \\\"a335a1750fbddf2290e806f30ce25993c86c6fba\\\",\\n    \\\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\\\",\\n    \\\"976e2a254bce51bed7458ce1b19d361be5be35d3\\\",\\n    \\\"eda288f1cf28904757933e589eddf70b394b3e1c\\\",\\n    \\\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\\\",\\n    \\\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\\\",\\n    \\\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\\\",\\n    \\\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\\\",\\n    \\\"798722ed5828721f3a38bc7a512e04758ad6189e\\\",\\n    \\\"a86b89a9be75d3c620624b26d973d9fb963d2d40\\\",\\n    \\\"a374e33c8388147f47f32129a546e54163b4c873\\\",\\n    \\\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\\\",\\n    \\\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\\\",\\n    \\\"2e86b5f3502cae346edf047b015b4e2142486c10\\\",\\n    \\\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\\\",\\n    \\\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\\\",\\n    \\\"a19644906bf08a267956e5a8df2dbac809db615c\\\",\\n    \\\"611f364930a4b8b319cbba1a44d47bf9cc68a246\\\",\\n    \\\"0abe849e07db2c64a6d00143376e28ca54f1e756\\\",\\n    \\\"18213be9fe89f5fa504f82cda65dc20b7deefa74\\\",\\n    \\\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\\\",\\n    \\\"f493f640ff10c43a87e3fde5edd769f46df2f35c\\\",\\n    \\\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\\\",\\n    \\\"b242d60be936dd26116f250e40fdfb49a1bcb58b\\\",\\n    \\\"782e258924b989674cfe9332626598c2c1c4a127\\\",\\n    \\\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\\\",\\n    \\\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\\\",\\n    \\\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\\\",\\n    \\\"983a109f248b29c2a413f43c7f82ce6d494dc65c\\\",\\n    \\\"f428557eb582dfdbc6925dd60b281e16791852d4\\\",\\n    \\\"f4da57dd3f157386d559979369b7f1ec22c5ba13\\\",\\n    \\\"db9991b7f5898cd3869e6697e744ae22635cd38c\\\",\\n    \\\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\\\",\\n    \\\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\\\",\\n    \\\"eb39640d04a0918135fbc1d82389f1fba92dd109\\\",\\n    \\\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\\\",\\n    \\\"89e95cff67fb524738997c174733d2666ea25b79\\\",\\n    \\\"0eb4271719492802d0a05c5959af91a69dd622fb\\\",\\n    \\\"98144c761168f883ca7e32da6e266153fd18fa22\\\",\\n    \\\"ec1fe3f57f184ee91e675a67507b5f4646e52309\\\",\\n    \\\"62732d4dc2747c7e706d85d4aedfa82963fabb49\\\",\\n    \\\"39bb799a00da6c113ebffb1054a754d23b058c5d\\\",\\n    \\\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\\\",\\n    \\\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\\\",\\n    \\\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\\\",\\n    \\\"4dee19e50d833bfd96ce5d23646a37465c659c4e\\\",\\n    \\\"d789dc2bdbbac5519006679c2927121971c64155\\\",\\n    \\\"5e2514f514845c401c01a59118ed5ff14c3d8d89\\\",\\n    \\\"967a4bef1173586b5349f590443d64dd1c1464d3\\\",\\n    \\\"2005d037b228ef846acfcfee73f7d4f341829b48\\\",\\n    \\\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\\\",\\n    \\\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\\\",\\n    \\\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\\\",\\n    \\\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\\\",\\n    \\\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\\\",\\n    \\\"108f198d498187e01db13d67bf91decf2c48dd23\\\",\\n    \\\"bae048b057b3655f308d70a3a2714025bee2b5f5\\\",\\n    \\\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\\\",\\n    \\\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\\\",\\n    \\\"32a001ea3bd0359a9048f374b4a99787d29f9026\\\",\\n    \\\"f59fc1765be6c0044d8ab6d819de33277d1dd780\\\",\\n    \\\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\\\",\\n    \\\"e73756bf350397a471c4c2c1646daddc21aa0edb\\\",\\n    \\\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\\\",\\n    \\\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\\\",\\n    \\\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\\\",\\n    \\\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\\\",\\n    \\\"9a24550d2de2a7721d012966a395d3d244a88d6b\\\",\\n    \\\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\\\",\\n    \\\"da9eff3b22736311c3ce335633a875bfdb211e65\\\",\\n    \\\"1da8e621ef4539a14761c2170cda665835745d38\\\",\\n    \\\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\\\",\\n    \\\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\\\",\\n    \\\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\\\",\\n    \\\"4352d49a986003e9fe1dab52714233109faf099a\\\",\\n    \\\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\\\",\\n    \\\"358afe43829f10bb0a64179c2eb3875e44a39f61\\\",\\n    \\\"d27f9d79fb4526557efda01c6de45736e71461f2\\\",\\n    \\\"4574ec3d8d3a86efc5210b19c3714c761f57d780\\\",\\n    \\\"52a20d0ab91c4eaf509007603a416f1876ab014e\\\",\\n    \\\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\\\",\\n    \\\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\\\",\\n    \\\"8610cc84df29e818dbf7169ff52bf5093696adf1\\\",\\n    \\\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\\\",\\n    \\\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\\\",\\n    \\\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\\\",\\n    \\\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\\\",\\n    \\\"b8cbeabbe2e037a3d2c899002acb4b447609b163\\\",\\n    \\\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\\\",\\n    \\\"aa53a52fc6d4303d5159678e05e26d092df3f56d\\\",\\n    \\\"cec139129bd249c277312632f7dc9a6589dd71ab\\\",\\n    \\\"0bbb3d636457794a2c78b871bd5b1232e62509af\\\",\\n    \\\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\\\",\\n    \\\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\\\",\\n    \\\"9db953ecf6fdbe4ab107beeda095cc908102065d\\\",\\n    \\\"27a2eeb40209a286211c29655cb4267722821a76\\\"\\n  ],\\n  \\\"prior_http403_not_resolved_or_retried\\\": true,\\n  \\\"root_create_only_file_required\\\": true,\\n  \\\"global_entry_path\\\": \\\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d144cb12e030ff07054a1e98d8aeba520c99434f.json\\\"\\n}\\n\",\"original_binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53228515945\",\"run_attempt\":1,\"head\":\"8ce9698eedb8a38fe71c62635aa89ae305c6bd5f\",\"workflow_id\":477309663,\"workflow_path\":\".github/workflows/original196-stage33-first-six-fresh-source-current22-repair02-artifact-only.yml\",\"job_id\":164835776800,\"job_name\":\"Original196 stage33 first SIX current22 repair02 artifact-only\",\"owner_anchor\":8211901373,\"claim_marker\":\"ORIGINAL196_STAGE33_FIRST_SIX_CURRENT22_REPAIR02_ARTIFACT_ONLY_HOSTED_RESERVED\",\"manifest\":{\"bytes\":103532,\"sha256\":\"1805c879b237937ec987a52fe7833a75c92b1813ec572063bad211d123c26821\",\"git_blob\":\"3bbe5c4f7b343606c232c9796f86c7b11eb59f91\"},\"controller\":{\"bytes\":339694,\"sha256\":\"01c48927510c9337295bfdb1ee8565d52d48ea5dc72745192a473f008e7f3015\",\"git_blob\":\"606fe87b57844000138ef17a3f8413ce645fbc34\"},\"source_catalog\":{\"bytes\":1608045,\"sha256\":\"7f43a82ca34d73a46f28519bf1b307e04aa1038d792a613b2182700ea2adbceb\",\"git_blob\":\"f053a91c22a3ec66bba5051552a0bcbb8dfa36eb\"},\"provider_catalog\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"module\":\"P196.OriginalCountObserver.StageThirtyThreeReachData\",\"source\":{\"bytes\":1320514,\"sha256\":\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\",\"git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\"},\"ordered_audits\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Definitions-only finite reach-carrier data for the reviewed stage33 certificate. No new theorem or axiom-audit credit.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18437136966,\"initial_context_artifact\":18437196383,\"direct_project_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"target_index\":5,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"4ab6e3b5b50bc1c907e383ec0f0cdc1dc5c1adc3\",\"bcc6e37845e38b79d19f76624d9a71be148ff7c9\",\"4352d49a986003e9fe1dab52714233109faf099a\",\"3909b7a1d8a2e90fd84dc0aa376965aa60342407\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"48e519de0dbdbcdeb43144a855bc56de75e0bb3e\",\"ebc1388c7ac2776911ea7f8224180d89d18bf9fb\",\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"b8cbeabbe2e037a3d2c899002acb4b447609b163\",\"e44b8bfe5361720837db4ebccad28e9d7ac8a2da\",\"aa53a52fc6d4303d5159678e05e26d092df3f56d\",\"cec139129bd249c277312632f7dc9a6589dd71ab\",\"0bbb3d636457794a2c78b871bd5b1232e62509af\",\"4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb\",\"936e2df6389e74e4d020f2faee2bf9aea77d8f0f\",\"9db953ecf6fdbe4ab107beeda095cc908102065d\",\"27a2eeb40209a286211c29655cb4267722821a76\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d144cb12e030ff07054a1e98d8aeba520c99434f.json\"},\"original_admission_entry\":{\"source_git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/d144cb12e030ff07054a1e98d8aeba520c99434f.json\",\"content_identity\":{\"bytes\":10918,\"sha256\":\"bb4ef2c91d77a8ec842f47353d82ac17b513f960134a847eecada3c8fe378907\",\"git_blob\":\"b4a9f0977cb122b3f24394f2b30f64581167aea1\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"d58a3b687a76d19778aee55b8adef4887b53704d\"}},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"target_index\":5,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"target_index\":4,\"ordered_audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_native_entries\":0,\"maximum_total_source_native_entries\":1,\"recursive_continuation\":false,\"proposed_once_only_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/d144cb12e030ff07054a1e98d8aeba520c99434f.json\"}],\"continued_target_indices\":[2,3,4,5],\"original_continued_target_indices\":[2,4,5,6],\"fresh_target_indices\":[1],\"current_copy_base\":{\"bytes\":69566,\"sha256\":\"415713ef1d1e83816e4eb8b3449f374329f9125a288151e2b823b697d785e6e2\",\"git_blob\":\"3fea4ff891fd15fa0d7939c5c83cac716b426df7\"},\"current_context_count\":23,\"current_donor_count\":0,\"current_required_count\":23,\"current_unused_count\":0,\"current_source_catalog\":{\"bytes\":1594135,\"sha256\":\"ae0d673d5fd529bfdfc4756bf932838e8e3d17df4552e3984d7a5f4325bd2b03\",\"git_blob\":\"c176a6d659225d75d4a6104a318f4253ff04975c\"},\"original_probe_artifact\":18437136966,\"original_context_artifact\":18437196383,\"original_artifact_count\":7,\"original_verified_audits\":2,\"current_same_run_edges\":[{\"consumer_index\":2,\"provider_index\":1,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":3,\"provider_index\":2,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":4,\"provider_index\":3,\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":5,\"provider_index\":4,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"required_status\":\"REQUIRE_FULL_PASS\"}],\"selected_parent_overlays\":[{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"original_source\":{\"bytes\":77696,\"sha256\":\"9c979140d5d9ea74d1e4c647b9548a01af77c467bb40d9657c10235584108762\",\"git_blob\":\"0090cae452815e673d5cae15f407dfadf7060fd1\"},\"selected_source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"delta\":{\"bytes\":5803,\"sha256\":\"7d03f86f678af80043bcadaaad2645b72ecdd6484dcf0ac7cf858df39bb5da72\",\"git_blob\":\"3b43119b8f1bfec0cecaca974fdbb68191bc0fc1\"},\"delta_pin_key\":\"selected_parent_delta\",\"current_source_peer\":{\"bytes\":3137,\"sha256\":\"fb167fb770c17e24fe29ccf437d1c924a66b58b039160ee99db4de38db623f0c\",\"git_blob\":\"80594656b78348f467b5d3c1281aed32f52d97d8\"},\"all_public_statements_imports_and_audits_literal\":true,\"original_source_reentry\":false,\"current_parent_must_pass_before_child_entry\":true,\"copied_parent_assumption\":false}],\"original_accepted_parent_overlays\":[{\"original_target_index\":3,\"current_copied_provider_index\":23,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeWords\",\"source\":{\"bytes\":15286,\"sha256\":\"a9f6d7fe484b91b1f05aca671db926c16986d02fffbe855c2d8d0306f6a08383\",\"git_blob\":\"544a3eaefcee1d7be43e7379253c783bea3f09a0\"},\"object\":{\"bytes\":1621440,\"sha256\":\"7352b7db703f953de57c8fe1e60730157992b94b2a514ced2becde30fbaca377\",\"git_blob\":\"2bd36eb37000ab5ab3bf263582991ca8514ea342\"},\"imports\":[\"P196.Agent107FoldedTransducer.Agent107TransducerDefs\"],\"original_receipt\":{\"bytes\":44379,\"sha256\":\"5f8f4eb4a30b70d29abe3c4eea488bd866ed5ebc8d7fa14df9abc9c4cf7232ff\",\"git_blob\":\"aaba22171d70c30c38fe87a18c4d219eb398b325\"},\"Root_adoption\":{\"bytes\":5388,\"sha256\":\"32c79433512892d677a49fb75ae7c549ca772634f18a04b31a9573acd41bb20c\",\"git_blob\":\"4bd390ed8da35b25703da27100dce0ca24b72f74\"},\"original_invocations\":1,\"all_three_gates_pass\":true,\"source_replay\":false,\"transport_requires_actual_new_receipt_and_full_readback\":true}]}")
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_RAW_CACHE = {}
ZERO_ENTRY_CONTROLLER_BYTES = None
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_STAGE33_MIXED23_FIRST_ENTRY_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_STAGE33_MIXED23_FIRST_ENTRY_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0

TARGET_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_tables_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_injective\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.decoded_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_prefix_certificate\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.physical_member_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_factored\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_safe\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_guard\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_mass\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.full_base_refines_residue\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_run_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_strong\",\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine.compact_membership_of_full\"],\"imports\":[\"P196.OriginalCountObserver.WeightedPrefixComputation\",\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"P196.OriginalCountObserver.FiniteFibreDecisionCertificate\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"predecessor\":{\"source\":{\"bytes\":77696,\"sha256\":\"9c979140d5d9ea74d1e4c647b9548a01af77c467bb40d9657c10235584108762\",\"git_blob\":\"0090cae452815e673d5cae15f407dfadf7060fd1\"},\"complete_receipt\":{\"bytes\":117944,\"sha256\":\"8aeb0d53bfb16497e0c10cacae5777e881eb49ef8d5fbf69f817a1b60cf79a11\",\"git_blob\":\"2cc190e1365212d06c8017a56a891428ba7e1087\"},\"Root_adoption\":{\"bytes\":4669,\"sha256\":\"e4f87684c970e435d45a9bffafc64e156e2e0521fd43f77d8e1723d3bd800671\",\"git_blob\":\"d9cd77161adb4f2d2130f07d31e288f797344531\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"original_native_entries\":1,\"original_source_reentry\":false,\"all_statements_imports_and_audits_unchanged\":true},\"type_checks\":[]},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"audits\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_safe_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_guard_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_image_step\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.nextFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.runFast_exact\",\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution.fast_membership_of_full\"],\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"predecessor\":null,\"type_checks\":[]},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"audits\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.pair_family_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift9_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.shift11_exact\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.mass_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.residue_pair_value\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_complete\",\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily.terminal_family_checked\"],\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"predecessor\":null,\"type_checks\":[]},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"audits\":[\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.carrier_find_mem\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.run_echo_members\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.echo_forces\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_zero_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.supported_succ_lookup\",\"P196.OriginalCountObserver.StageThirtyThreeInverseCertificate.pullback_from_sources\"],\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"P196.OriginalCountObserver.StageThirtyThreeWords\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Exact reviewed stage33 compact-machine, finite execution or certificate support result, retaining its complete stated hypotheses. No global safety, CountEscape or Decimal196 conclusion.\",\"predecessor\":null,\"type_checks\":[]},{\"module\":\"P196.OriginalCountObserver.StageThirtyThreeReachData\",\"source\":{\"bytes\":1320514,\"sha256\":\"18d589a4e5cf1a7aad7e4d45b739e21b0f1ac391c8f12e9f9e45212ee759f8d3\",\"git_blob\":\"d144cb12e030ff07054a1e98d8aeba520c99434f\"},\"audits\":[],\"imports\":[\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"Definitions-only finite reach-carrier data for the reviewed stage33 certificate. No new theorem or axiom-audit credit.\",\"predecessor\":null,\"type_checks\":[]}]")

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
CURRENT_PROVIDER_SPECS = PROVIDER_SPECS + COMPILED_PROVIDER_SPECS[:4] + CURRENT17_PROOF_COPY_SPECS + GENERIC_PROVIDER_SPECS + [STAGE33_GENERIC_COPY_SPEC, WORDS_PROVIDER_SPEC]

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


def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES

    def same(left, right):
        return json.dumps(left, sort_keys=True, separators=(",", ":")) == json.dumps(right, sort_keys=True, separators=(",", ":"))

    def require(condition, label):
        if not condition:
            raise RuntimeError("Original stage33 SIX four-held continuation: " + label)

    def captured_text(response, label):
        require(isinstance(response, dict) and response.get("isError") is False
                and isinstance(response.get("structuredContent"), dict)
                and isinstance(response["structuredContent"].get("content"), str),
                label + " complete connector capture")
        return response["structuredContent"]["content"]

    policy = ZERO_ENTRY_POLICY
    require(same(M["zero_entry_continuation_policy"], policy),
            "the complete reviewed and frozen continuation policies differ")
    pins, values, raw_values = policy["pins"], {}, {}
    require(len(pins) == 15, "the fifteen exact original text inputs differ")
    for name, pin in pins.items():
        if name in ("original_controller", "original_admission"):
            if name not in ZERO_ENTRY_RAW_CACHE:
                ZERO_ENTRY_RAW_CACHE[name] = blob(pin["git_blob"])
            raw = ZERO_ENTRY_RAW_CACHE[name]
            checked(raw, pin, "Original stage33 " + name)
            if name == "original_controller":
                ZERO_ENTRY_CONTROLLER_BYTES = raw
        else:
            value, raw = pinned_json(pin, "Original stage33 zero-entry " + name)
            values[name] = value
        raw_values[name] = raw
        suffix = ".py" if name == "original_controller" else ".txt" if name == "original_admission" else ".json"
        path = EVIDENCE / "original_zero_entry" / (name + suffix)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    adoption = values["adoption"]
    old_run, old_job, old_head = "53228515945", 164835776800, "8ce9698eedb8a38fe71c62635aa89ae305c6bd5f"
    old_indices, current_indices = [2, 4, 5, 6], [2, 3, 4, 5]
    old_ids = [
        "0090cae452815e673d5cae15f407dfadf7060fd1",
        "deefa852a33bb36b3453898fae41bbe482581f65",
        "544a3eaefcee1d7be43e7379253c783bea3f09a0",
        "81c24ad8b1b0c5de670a61e5593f8c045ab45866",
        "eb6427cbfece9037750ae3695212b676c13b1303",
        "d144cb12e030ff07054a1e98d8aeba520c99434f",
    ]
    selected_ids = ["994a7e69a80cafe30ba2e1c873d86e76fa3ee70b"] + [old_ids[i - 1] for i in old_indices]
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
            and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
            and policy["original_head"] == old_head and RUN != old_run and HEAD != old_head
            and len(TARGETS) == 5 and len(TARGET_SPECS) == 5
            and list(TARGET_SOURCES) == selected_ids
            and list(CONTINUED_SOURCES) == selected_ids[1:]
            and policy["original_continued_target_indices"] == old_indices
            and policy["continued_target_indices"] == current_indices and policy["fresh_target_indices"] == [1]
            and policy["maximum_continuation_claims_per_source"] == 1
            and policy["maximum_total_compiler_entries_per_source"] == 1
            and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
            and policy["old_global_file_overwrites"] == 0,
            "only fresh994a and original2/4/5/6 to current2/3/4/5 are permitted")
    require(policy["original_binding_schema"] == "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2"
            and policy["current_binding_schema"] == "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"
            and policy["current_admission_schema"] == "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1"
            and policy["continuation_entry_schema"] == "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1"
            and policy["continuation_receipt_schema"] == "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1"
            and GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
            and CONTINUATION_PREFIX == policy["continuation_entry_prefix"],
            "the established continuation schemas or paths changed")
    contracts = policy["source_contracts"]
    require(len(contracts) == 4 and [c["source"]["git_blob"] for c in contracts] == selected_ids[1:]
            and all(type(c["original_target_index"]) is int and type(c["current_target_index"]) is int for c in contracts)
            and [c["original_target_index"] for c in contracts] == old_indices
            and [c["current_target_index"] for c in contracts] == current_indices,
            "the exact noncontiguous original index mapping differs")
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
            and same(original["controller_identity"], pins["original_controller"])
            and same(original["source_catalog"], pins["original_source_catalog"])
            and same(original["provider_catalog"], pins["original_provider_catalog"])
            and same(original["runtime"], PINNED_RUNTIME) and same(original["checker"], PINNED_CHECKER)
            and same(original["limits"], PINNED_LIMITS)
            and same(original["standard_object_catalog"], M["standard_object_catalog"])
            and original["workflow_path"] == policy["original_workflow_path"]
            and original["workflow_job_name"] == policy["original_job_name"]
            and original["owner_anchor"] == policy["original_owner_anchor"]
            and original["claim_marker"] == policy["original_claim_marker"]
            and original["source_selection"]["source_count"] == 6 and len(old_catalog["sources"]) == 6
            and [t["source_identity"]["git_blob"] for t in old_catalog["sources"]] == old_ids
            and original["provider_policy"]["count"] == 22,
            "the original frozen runtime, six-source order or copied context differs")
    old_rows = old_providers["accepted_pairs"] + old_providers["compiled_proof_providers"]
    current_rows = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]
    require(same(current_rows[:22], old_rows) and same(current_rows[-1], WORDS_PROVIDER_SPEC)
            and len(current_rows) == 23 and old_providers["count"] == 22
            and len(old_providers["accepted_pairs"]) == 12 and len(old_providers["compiled_proof_providers"]) == 10
            and old_providers["native_inline_providers"] == [] and old_providers["donors"] == []
            and PROVIDERS["accepted_pairs"] == old_providers["accepted_pairs"]
            and PROVIDERS["native_inline_providers"] == [] and PROVIDERS["donors"] == []
            and old_providers["topological_order"] == [v["module"] for v in old_rows]
            and PROVIDERS["topological_order"] == [v["module"] for v in current_rows]
            and len({v["module"] for v in current_rows}) == 23
            and PROVIDERS["required_union"] == 23 and PROVIDERS["unused_providers"] == 0
            and same(policy["current_copy_base"], pins["original_provider_catalog"])
            and same(M["source_catalog"], policy["current_source_catalog"])
            and policy["current_context_count"] == 23 and policy["current_donor_count"] == 0
            and policy["current_required_count"] == 23 and policy["current_unused_count"] == 0
            and WORDS_COPY_VALIDATED is True,
            "the original22 copies plus the separately qualified accepted Words copy differ")
    require(CATALOG["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"
            and CATALOG["source_count"] == 5 and CATALOG["copied_context_count"] == 23
            and CATALOG["actual_selected_required_union"] == 23 and CATALOG["retained_unused_providers"] == 0
            and CATALOG["total_union_after_all_selected_PASS"] == 28
            and CATALOG["audit_vector"] == [13, 6, 7, 6, 0]
            and [t["source"]["git_blob"] for t in TARGETS] == selected_ids,
            "the current five-source catalog scope differs")

    overlays = policy["selected_parent_overlays"]
    require(len(overlays) == 1, "only the measured failed CompactMachine repair is permitted")
    overlay, parent, parent_spec, old_parent = overlays[0], TARGETS[0], TARGET_SPECS[0], old_catalog["sources"][0]
    require(overlay["all_public_statements_imports_and_audits_literal"] is True
            and overlay["original_source_reentry"] is False
            and overlay["current_parent_must_pass_before_child_entry"] is True
            and overlay["copied_parent_assumption"] is False
            and same(overlay["original_source"], old_parent["source_identity"])
            and same(overlay["selected_source"], parent["source"])
            and same(parent_spec["source"], parent["source"])
            and parent["module"] == old_parent["module"] == overlay["module"]
            and parent["imports"] == old_parent["imports"]
            and parent["audits"] == old_parent["exact_ordered_audit_names"]
            and parent["imported_audits"] == old_parent["exact_ordered_imported_audit_names"]
            and parent["verification_scope"] == old_parent["verification_scope"]
            and parent["proof_claim"] == old_parent["proof_claim"]
            and parent["entry_kind"] == "FRESH_ORIGINAL_FIRST_COMPILATION"
            and parent["module"] not in {v["module"] for v in current_rows}
            and old_ids[0] in EXCLUDED_PRIOR_SOURCES and selected_ids[0] not in EXCLUDED_PRIOR_SOURCES
            and same(parent["source_review"]["PEER"], overlay["current_source_peer"])
            and same(parent["source_review"]["exact_delta"], overlay["delta"])
            and same(parent_spec["predecessor"], parent["predecessor"])
            and same(parent["predecessor"]["source"], old_parent["source_identity"])
            and same(parent["predecessor"]["complete_receipt"], pins["original_failed_parent_receipt"])
            and same(parent["predecessor"]["Root_adoption"], pins["adoption"]),
            "the fresh repair or original consumed-source authority differs")
    checked(parent["source_utf8"].encode(), overlay["selected_source"], "Selected compact repair source")
    delta = values["selected_parent_delta"]
    require(overlay["delta_pin_key"] == "selected_parent_delta"
            and same(overlay["delta"], pins["selected_parent_delta"])
            and same(delta["original"], overlay["original_source"])
            and same(delta["selected"], overlay["selected_source"])
            and [s["declaration"] for s in delta["spans"]] == [
                "stepNode_live_factor", "decoded_step", "run_map_initial", "compact_run_exact"]
            and all(delta[k] is False for k in (
                "public_statements_changed", "data_changed", "imports_changed", "options_changed", "audit_lines_changed"))
            and delta["forward_exact"] is True and delta["inverse_exact"] is True,
            "the measured four-body repair differs")
    old_text, new_text = old_parent["full_source_utf8"], parent["source_utf8"]
    require(all(ord(c) <= 0xffff for c in old_text + new_text),
            "the recorded UTF16 offsets cannot be used as Python indices")
    spans, shift = [], 0
    for span in delta["spans"]:
        start, before, after = span["original_start"], span["before"], span["after"]
        require(type(start) is int and span["original_end"] == start + len(before)
                and span["selected_start"] == start + shift
                and span["selected_end"] == start + shift + len(after),
                "a complete changed proof span differs")
        spans.append((start, before, after, start + shift))
        shift += len(after) - len(before)
    require(spans == sorted(spans, key=lambda s: s[0])
            and all(old_text[s:s + len(b)] == b and new_text[n:n + len(a)] == a for s, b, a, n in spans)
            and all(spans[i][0] + len(spans[i][1]) <= spans[i + 1][0]
                    and spans[i][3] + len(spans[i][2]) <= spans[i + 1][3] for i in range(3)),
            "the four exact nonoverlapping proof spans differ")
    rebuilt, restored = old_text, new_text
    for start, before, after, new_start in reversed(spans):
        rebuilt = rebuilt[:start] + after + rebuilt[start + len(before):]
        restored = restored[:new_start] + before + restored[new_start + len(after):]
    require(rebuilt == new_text and restored == old_text,
            "the complete original and repaired sources do not reconstruct exactly")

    current_plans, actual_edges = {}, []
    for index, target in enumerate(TARGETS, 1):
        plan = direct_dependency_plan(target)
        current_plans[index] = plan
        for item in plan:
            if item["kind"] == "PLANNED_EARLIER_FRESH_TARGET":
                require(type(item["target_index"]) is int and item["target_index"] < index
                        and item["required_status"] == "REQUIRE_FULL_PASS"
                        and item["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
                        and "object" not in item,
                        "a planned same-run parent received premature object credit")
                actual_edges.append({"consumer_index": index, "provider_index": item["target_index"],
                                     "module": item["module"], "source": item["source"],
                                     "required_status": "REQUIRE_FULL_PASS"})
            else:
                require(item["kind"] == "COPIED_EXACT_PROVIDER", "an unexpected dependency kind appeared")
    require(same(actual_edges, policy["current_same_run_edges"])
            and same(CATALOG["selected_target_dependencies"], actual_edges)
            and [(e["consumer_index"], e["provider_index"]) for e in actual_edges] == [(2, 1), (3, 2), (4, 3), (5, 4)]
            and all(same(current_plans[c["current_target_index"]], c["current_dependency_plan"]) for c in contracts),
            "the complete current plans or same-run selected edges differ")

    raw_controller = ZERO_ENTRY_CONTROLLER_BYTES
    require(set(policy["original_entry_invariant_functions"]) == {
        "run_cohort", "record_unentered", "finish_unentered", "check_target", "reserve_original", "main"},
        "the six original control-flow witnesses differ")
    for name, span in policy["original_entry_invariant_functions"].items():
        start, end = span["start_utf8"], span["end_utf8"]
        require(type(start) is int and type(end) is int and 0 <= start < end <= len(raw_controller),
                "an original control-flow byte span is invalid")
        fragment = raw_controller[start:end]
        checked(fragment, span["identity"], "Original stage33 entry invariant " + name)
        require(fragment.startswith(("def " + name + "(").encode()),
                "an original control-flow span does not start at its named function")
    text = raw_controller.decode("utf-8")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
            and text.count("        run_cohort(lean, checker, env)\n") == 1
            and text.count("        await_root_bindings()\n") == 1,
            "the original synchronous sole-entry path differs")

    raw_admission = raw_values["original_admission"].decode("utf-8")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    require(begin == "<!-- FFBA_ROOT_STAGE33_SIX22_REPAIR02_FILE_ADMISSIONS_V1 -->"
            and end == "<!-- /FFBA_ROOT_STAGE33_SIX22_REPAIR02_FILE_ADMISSIONS_V1 -->"
            and raw_admission.count(begin) == raw_admission.count(end) == 1
            and raw_admission.index(begin) < raw_admission.index(end)
            and not raw_admission[:raw_admission.index(begin)].strip()
            and not raw_admission[raw_admission.index(end) + len(end):].strip(),
            "the exact original delimited admission differs")
    payload = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require("\x60\x60\x60" not in payload, "the original admission must be raw JSON")
    admission = json.loads(payload)
    require(set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
            and admission["schema"] == policy["original_admission_schema"] == "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1"
            and admission["repository"] == REPO and type(admission["run_id"]) is str
            and admission["run_id"] == old_run and type(admission["run_attempt"]) is int
            and admission["run_attempt"] == 1 and admission["head"] == old_head
            and same(admission["manifest"], pins["original_manifest"]) and len(admission["entries"]) == 6
            and [a["source_git_blob"] for a in admission["entries"]] == old_ids,
            "the complete original seven-field admission differs")
    statuses = ["COMPILE_OR_INLINE_AUDIT_REJECTED", "UNENTERED_BLOCKED",
                PASS, "UNENTERED_BLOCKED", "UNENTERED_BLOCKED", "UNENTERED_BLOCKED"]
    require(summary["schema"] == "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            and type(summary["run_id"]) is str and summary["run_id"] == old_run
            and summary["head"] == old_head and summary["branch"] == BRANCH
            and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            and len(summary["targets"]) == 6
            and [r["status"] for r in summary["targets"]] == statuses
            and [r["invocations"] for r in summary["targets"]] == [1, 0, 1, 0, 0, 0]
            and all(type(r["invocations"]) is int for r in summary["targets"])
            and [r["source"]["git_blob"] for r in summary["targets"]] == old_ids
            and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
            and summary["source_entry_claims_for_blocked_targets"] == 0
            and summary["repository_api_mutations"] == summary["repository_checkpoint_operations"] == 0
            and summary["artifact_count"] == policy["original_artifact_count"] == 7
            and summary["verified_public_theorem_audits"] == policy["original_verified_audits"] == 2
            and summary["usable_provider_count"] == 23
            and summary["audit_probe"]["status"] == "PROBE_PASS_NO_P196_CREDIT"
            and summary["audit_probe"]["carrier"]["artifact_id"] == policy["original_probe_artifact"] == 18437136966
            and summary["initial_context_carrier"]["artifact_id"] == policy["original_context_artifact"] == 18437196383,
            "the original complete terminal summary or zero-entry counters differ")
    require(same(policy["original_terminal_disposition"], [
                {"source": r["source"], "status": r["status"], "invocations": r["invocations"],
                 "original_entry_is_null": r["original_entry"] is None} for r in summary["targets"]])
            and adoption["schema"] == "ROOT_SIX_REPAIR02_TERMINAL_DISPOSITION_V1"
            and adoption["status"] == "ONE_ACCEPTED_ONE_REJECTED_FOUR_UNENTERED"
            and type(adoption["run_id"]) is int and adoption["run_id"] == int(old_run)
            and type(adoption["job_id"]) is int and adoption["job_id"] == old_job and adoption["head"] == old_head
            and same(adoption["summary"], pins["terminal_summary"])
            and same(adoption["original_raw_admission"], pins["original_admission"])
            and same(adoption["accepted"], pins["accepted_words_adoption"])
            and same(adoption["rejected"]["source"], old_parent["source_identity"])
            and same(adoption["rejected"]["receipt"], pins["original_failed_parent_receipt"])
            and adoption["rejected"]["invocations"] == 1 and adoption["rejected"]["no_accepted_object"] is True
            and len(adoption["unentered"]) == 4 and len(adoption["original_creation_custodies"]) == 6,
            "the exact Root terminal disposition differs")
    require(set(summary["root_bindings"]) == set(old_ids)
            and all(a["response"] == {"commit_sha": summary["root_bindings"][a["source_git_blob"]]}
                    for a in admission["entries"]),
            "the six original admission commits and terminal binding inventory differ")

    initial = {p["module"]: p for p in old_rows}
    selected = {t["module"]: (i + 1, t) for i, t in enumerate(old_catalog["sources"])}
    validated = {}
    for contract, disposition_row in zip(contracts, adoption["unentered"]):
        old_index, current_index = contract["original_target_index"], contract["current_target_index"]
        old_target, row = old_catalog["sources"][old_index - 1], summary["targets"][old_index - 1]
        target, spec = TARGETS[current_index - 1], TARGET_SPECS[current_index - 1]
        source, module = contract["source"], contract["module"]
        creation_key = contract["original_creation_pin_key"]
        require(creation_key == "original_target_" + str(old_index) + "_custody"
                and same(pins[creation_key], adoption["original_creation_custodies"][old_index - 1]),
                "the noncontiguous original creation-custody mapping differs")
        created = values[creation_key]
        args, response_capture = created["arguments"], created["original_response"]
        require(created["tool"] == "mcp__codex_apps__github_create_file"
                and created["source_git_blob"] == source["git_blob"]
                and set(args) == {"repository_full_name", "branch", "path", "content", "message"}
                and args["repository_full_name"] == REPO and args["branch"] == BRANCH
                and isinstance(args["content"], str) and isinstance(args["message"], str)
                and response_capture.get("isError") is False
                and isinstance(response_capture.get("structuredContent"), dict),
                "the exact original supported create-only call or success differs")
        response = response_capture["structuredContent"]
        require(set(response) == {"commit_sha"} and re.fullmatch(r"[0-9a-f]{40}", response["commit_sha"]),
                "the original create_file success has no exact commit_sha")
        path = GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
        binding_raw = args["content"].encode()
        binding_identity = checked(binding_raw, contract["original_binding_identity"], "Original held binding")
        binding = json.loads(binding_raw)
        require(args["path"] == path and same(created["binding_identity"], binding_identity)
                and same(created["binding"], binding)
                and captured_text(created["full_file_readback"], "Original binding readback") == args["content"]
                and created["full_file_readback"]["structuredContent"]["sha"] == binding_identity["git_blob"],
                "the original held binding bytes or full readback differ")
        commit = created["full_creation_commit"]
        require(same(json.loads(captured_text(created["full_commit_response"], "Original creation commit")), commit)
                and commit["sha"] == response["commit_sha"] == contract["original_binding_commit"]
                and len(commit["parents"]) == 1 and commit["parents"][0]["sha"] == contract["original_binding_parent"]
                and created["absence_head"] == contract["original_binding_parent"]
                and len(commit["files"]) == 1 and commit["files"][0]["filename"] == path
                and commit["files"][0]["status"] == "added" and commit["files"][0]["sha"] == binding_identity["git_blob"],
                "the original supported success is not the exact sole-added commit")
        old_plan = []
        for imported in old_target["imports"]:
            if not imported.startswith("P196."):
                continue
            if imported in initial:
                provider = initial[imported]
                old_plan.append({"kind": "COPIED_EXACT_PROVIDER", "module": imported,
                                 "source": provider["source"], "object": provider["object"]})
            else:
                require(imported in selected and selected[imported][0] < old_index,
                        "an original planned parent is not earlier in the original source order")
                parent_index, parent_target = selected[imported]
                old_plan.append({"kind": "PLANNED_EARLIER_FRESH_TARGET", "module": imported,
                                 "source": parent_target["source_identity"], "target_index": parent_index,
                                 "ordered_audits": parent_target["exact_ordered_audit_names"],
                                 "verification_scope": parent_target["verification_scope"], "required_status": "REQUIRE_FULL_PASS",
                                 "object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"})
        expected_binding = {
            "schema": policy["original_binding_schema"], "status": "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT",
            "repository": REPO, "branch": BRANCH, "run_id": old_run, "run_attempt": 1, "head": old_head,
            "workflow_id": policy["original_workflow_id"], "workflow_path": policy["original_workflow_path"],
            "job_id": old_job, "job_name": policy["original_job_name"], "owner_anchor": policy["original_owner_anchor"],
            "claim_marker": policy["original_claim_marker"], "manifest": pins["original_manifest"],
            "controller": pins["original_controller"], "source_catalog": pins["original_source_catalog"],
            "provider_catalog": pins["original_provider_catalog"], "module": module, "source": source,
            "ordered_audits": old_target["exact_ordered_audit_names"],
            "verification_scope": old_target["verification_scope"], "proof_claim": old_target["proof_claim"],
            "max_original_compiler_entries": 1, "probe_artifact": policy["original_probe_artifact"],
            "initial_context_artifact": policy["original_context_artifact"], "direct_project_dependency_plan": old_plan,
            "fresh_dependency_policy": "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN",
            "excluded_prior_sources": original["excluded_prior_source_ids"],
            "prior_http403_not_resolved_or_retried": True, "root_create_only_file_required": True,
            "global_entry_path": path,
        }
        require(len(binding) == 31 and type(binding["run_id"]) is str and type(binding["run_attempt"]) is int
                and type(binding["job_id"]) is int and type(binding["workflow_id"]) is int
                and same(binding, expected_binding) and same(binding, contract["original_binding"]),
                "the complete original31-field typed binding differs")
        admitted = {"source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
                    "request": {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                                "content_identity": binding_identity, "sha_argument_supplied": False},
                    "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED", "response": response}
        require(same(admission["entries"][old_index - 1], admitted)
                and same(contract["original_admission_entry"], admitted)
                and summary["root_bindings"][source["git_blob"]] == commit["sha"],
                "the original owner admission differs from its actual supported success")
        expected_blocked = [p["module"] for p in old_plan if p["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
                            and summary["targets"][p["target_index"] - 1]["status"] != PASS]
        require(same(row, contract["original_summary_row"]) and len(row) == 13
                and type(row["invocations"]) is int and row["invocations"] == 0
                and row["status"] == "UNENTERED_BLOCKED" and row["verification_status"] is None
                and row["original_entry"] is None
                and not any(k in row for k in ("stages", "object", "object_versions", "compile_carrier", "final_carrier"))
                and row["blocked_by"] == expected_blocked and len(expected_blocked) > 0
                and same(row["source"], source) and row["module"] == module
                and contract["original_native_entries"] == 0 and contract["maximum_total_source_native_entries"] == 1
                and contract["recursive_continuation"] is False,
                "a held source is not its exact original zero-entry summary row")
        require(same(disposition_row, contract["original_disposition_row"]) and len(disposition_row) == 6
                and same(disposition_row["source"], source) and disposition_row["module"] == module
                and disposition_row["status"] == "UNENTERED_BLOCKED"
                and type(disposition_row["invocations"]) is int and disposition_row["invocations"] == 0
                and disposition_row["blocked_by"] == expected_blocked
                and disposition_row["original_root_binding_remains_held"] is True,
                "the independent six-field Root disposition row differs")
        require(same(target["source"], source) and same(spec["source"], source)
                and same(old_target["source_identity"], source) and target["module"] == module == old_target["module"]
                and target["imports"] == contract["imports"] == old_target["imports"]
                and target["source_utf8"] == old_target["full_source_utf8"]
                and target["audits"] == contract["ordered_audits"] == old_target["exact_ordered_audit_names"]
                and target["imported_audits"] == old_target["exact_ordered_imported_audit_names"]
                and target["verification_scope"] == contract["verification_scope"] == old_target["verification_scope"]
                and target["proof_claim"] == contract["proof_claim"] == old_target["proof_claim"]
                and target["entry_kind"] == "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                and row["expected_public_theorem_audits"] == len(target["audits"])
                and row["expected_imported_axiom_reports"] == len(target["imported_audits"])
                and source["git_blob"] not in EXCLUDED_PRIOR_SOURCES,
                "a continued Lean source, imports, audits or entry kind changed")
        checked(target["source_utf8"].encode(), source, "Unchanged original continuation source")
        current_plan = current_plans[current_index]
        require(contract["original_global_path"] == path
                and contract["proposed_once_only_continuation_path"] == CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"
                and same(contract["original_summary_record"], {
                    "container": pins["terminal_summary"], "json_pointer": "/targets/" + str(old_index - 1),
                    "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"})
                and contract["original_binding_full_utf8"] == args["content"]
                and same(contract["original_dependency_plan"], old_plan)
                and same(contract["current_dependency_plan"], current_plan),
                "the exact held path, original binding or current dependency overlay differs")
        files = commit["files"]
        validated[source["git_blob"]] = {
            "schema": "FFBA_PRESERVED_ACTUAL17_BLOCKED_ZERO_ENTRY_AUTHORITY_V1",
            "source": source, "module": module, "ordered_audits": target["audits"],
            "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
            "original_binding_path": contract["original_global_path"],
            "original_binding_identity": contract["original_binding_identity"],
            "original_binding_commit": contract["original_binding_commit"], "original_binding": binding,
            "original_create_file_arguments": args, "original_create_file_response": response_capture,
            "original_single_added_file_commit": {
                "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
                "file": {"filename": files[0]["filename"], "status": files[0]["status"], "sha": files[0]["sha"]}},
            "original_commit_verification_provenance": {
                "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins[creation_key],
                "original_create_file_success_container": pins[creation_key]},
            "original_owner_admission": admission,
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
            "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
            "current_dependency_plan": current_plan, "recursive_continuation": False,
        }

    failed, failed_row = values["original_failed_parent_receipt"], summary["targets"][0]
    require(same(failed["source"], old_parent["source_identity"]) and failed["module"] == old_parent["module"]
            and failed["exact_source_utf8"] == old_parent["full_source_utf8"] and failed["source_catalog_index"] == 0
            and failed["source_commit"] == old_head and same(failed["input_manifest"], pins["original_manifest"])
            and same(failed["source_catalog"], pins["original_source_catalog"])
            and type(failed["invocations"]) is int and failed["invocations"] == 1
            and failed["status"] == failed_row["status"] == "COMPILE_OR_INLINE_AUDIT_REJECTED"
            and same(failed["original_entry"], failed_row["original_entry"])
            and failed["original_entry"]["commit"] == summary["root_bindings"][old_ids[0]]
            and set(failed["stages"]) == {"compile"} and "object" not in failed and "object_versions" not in failed
            and failed["inline_axiom_audit"]["passed"] is False
            and failed["stages"]["compile"]["exit_code"] == 1
            and failed["stages"]["compile"]["wall_timeout"] is False
            and same(failed["stages"]["compile"]["stdout_identity"], adoption["rejected"]["stdout"])
            and failed["accepted_provider_compiles"] == failed["accepted_provider_replays"] == 0,
            "the consumed CompactMachine source must remain the original one-entry rejection")
    words, words_adoption = values["accepted_words_receipt"], values["accepted_words_adoption"]
    word_overlay = policy["original_accepted_parent_overlays"]
    require(len(word_overlay) == 1 and word_overlay[0]["original_target_index"] == 3
            and word_overlay[0]["current_copied_provider_index"] == 23
            and same(word_overlay[0]["source"], WORDS_PROVIDER_SPEC["source"])
            and same(word_overlay[0]["object"], WORDS_PROVIDER_SPEC["object"])
            and word_overlay[0]["imports"] == WORDS_PROVIDER_SPEC["imports"]
            and same(word_overlay[0]["original_receipt"], pins["accepted_words_receipt"])
            and same(word_overlay[0]["Root_adoption"], pins["accepted_words_adoption"])
            and word_overlay[0]["source_replay"] is False
            and words["status"] == words["verification_status"] == PASS
            and words["source_catalog_index"] == 2 and type(words["invocations"]) is int and words["invocations"] == 1
            and same(words["source"], old_catalog["sources"][2]["source_identity"])
            and same(words["object"], WORDS_PROVIDER_SPEC["object"])
            and same(words["original_entry"], summary["targets"][2]["original_entry"])
            and words["original_entry"]["commit"] == summary["root_bindings"][old_ids[2]]
            and same(words_adoption["receipt"], pins["accepted_words_receipt"])
            and same(words_adoption["summary"], pins["terminal_summary"])
            and words_adoption["run_id"] == int(old_run) and words_adoption["job_id"] == old_job
            and words_adoption["head"] == old_head and old_ids[2] not in selected_ids,
            "the accepted original Words result cannot be converted into a selected recompile")
    require(set(validated) == set(CONTINUED_SOURCES) and len(validated) == 4
            and all(len(v) == 25 for v in validated.values()),
            "the established continuation source set or25-field authority shape differs")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


def validate_legacy_copy_catalog():
    # The historical function name is retained; current selection is exactly twenty-three copies.
    expected = CURRENT_PROVIDER_SPECS
    if (PROVIDERS["schema"] != "P196_STAGE33_MIXED_EXACT_TWENTY_THREE_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "ALL_TWENTY_THREE_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or PROVIDERS["count"] != 23 or PROVIDERS["accepted_pairs"] != PROVIDER_SPECS
            or PROVIDERS["compiled_proof_providers"] != expected[12:]
            or PROVIDERS["native_inline_providers"] != [] or PROVIDERS["donors"] != []
            or PROVIDERS["authorities"] != CURRENT_PROVIDER_AUTHORITY_PINS
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in expected]
            or PROVIDERS["required_union"] != 23 or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["current17_original_evidence"] != CURRENT17_PROOF_EVIDENCE_PINS
            or PROVIDERS["generic_original_checker_evidence"] != STAGE33_GENERIC_EVIDENCE_PINS
            or PROVIDERS["words_original_evidence"] != WORDS_EVIDENCE_PINS
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in expected)):
        raise RuntimeError("Only the exact twenty-three qualified and physically available copies are selected")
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
    edges, topological = [], set()
    for provider in expected:
        module = provider["module"]
        if module in topological:
            raise RuntimeError("Duplicate selected copied module")
        for imported in provider["imports"]:
            if imported.startswith("P196."):
                if imported not in topological:
                    raise RuntimeError("The twenty-three-provider import order is not closed")
                edges.append({"module": module, "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external copied import")
        topological.add(module)
    if (available != topological or len(available) != 23 or len(edges) != 27
            or PROVIDERS["project_edges"] != edges or PROVIDERS["standard_roots"] != ["Std"]):
        raise RuntimeError("The exact twenty-three-provider project graph differs")
    return available

def hydrate_providers():
    validate_legacy_copy_catalog()
    original17, _ = pinned_json(CURRENT_PROVIDER_AUTHORITY_PINS["original17_catalog"],
                                "Complete original qualification for copied-context evidence")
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
                "kind": "EXACT_STAGE33_ORIGINAL_THREE_GATE_PASS_COPY",
                "qualified_receipt": provider["qualified_receipt"],
                "root_adoption": provider["root_adoption"],
                "original_native_invocations": 1, "original_separate_official_checker": True,
                "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
                "retained_transport": transport, "no_compile": True, "no_replay": True}
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"], evidence))
    if len(PROVIDER_PINS) != 23 or len(INITIAL_PROVIDER_MODULES) != 23:
        raise RuntimeError("The exact twenty-three copied providers are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "P196_STAGE33_TWENTY_THREE_COPY_CONTEXT_V1",
        "accepted": 12, "owned_actual_PASS": 11, "native_inline_only": 0, "installed": restoration,
        "original_authorities": CURRENT_PROVIDER_AUTHORITY_PINS, "archive_donor_downloads": 0,
        "weighted_native_evidence": WEIGHTED_NATIVE_EVIDENCE_PINS,
        "weighted_transport_evidence": WEIGHTED_TRANSPORT_EVIDENCE_PINS,
        "accepted_factor_evidence": FACTOR_EVIDENCE_PINS,
        "collision_native_evidence": COLLISION_EVIDENCE_PINS,
        "collision_transport_evidence": COLLISION_TRANSPORT_EVIDENCE_PINS,
        "current17_original_evidence": CURRENT17_PROOF_EVIDENCE_PINS,
        "accepted_generic_pair_evidence": GENERIC_EVIDENCE_PINS,
        "generic_checker_original_evidence": STAGE33_GENERIC_EVIDENCE_PINS,
        "words_original_evidence": WORDS_EVIDENCE_PINS,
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
    if (M["unentered_original_admissions"] != ZERO_ENTRY_POLICY["source_contracts"] or tuple(M["excluded_prior_source_ids"]) != EXCLUDED_PRIOR_SOURCES
            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX
            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX
            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY
            or M["prior_source_current_disposition"] != "ONE_FRESH_COMPACT_REPAIR_FOUR_ORIGINAL_ZERO_ENTRY_CONTINUATIONS_WORDS_COPIED_NO_REPLAY"):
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact stage33 one-repair four-continuation source catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact twenty-three original qualified copy catalog")
    if CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 5 or len(TARGET_SPECS) != 5:
        raise RuntimeError("Exactly one fresh repair and four unchanged held stage33 sources are selected")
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
                or target["full_topological_sequence"] != index):
            raise RuntimeError("Exact fresh source/audit/scope/order changed")
        continued = source["git_blob"] in CONTINUED_SOURCES
        if continued:
            contracts = [c for c in ZERO_ENTRY_POLICY["source_contracts"] if c["source"] == source]
            if (len(contracts) != 1 or index not in (2, 3, 4, 5)
                    or contracts[0]["current_target_index"] != index
                    or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                    or target["original_zero_entry"]["original_target_index"] != contracts[0]["original_target_index"]
                    or target["original_zero_entry"]["original_global_binding"]["identity"] != contracts[0]["original_binding_identity"]):
                raise RuntimeError("Original unchanged continuation source/index/identity differs")
        elif index != 1 or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION":
            raise RuntimeError("Fresh measured repair was given an unreviewed entry kind")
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
    expected_edges = json.loads("[{\"consumer_index\":2,\"provider_index\":1,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactMachine\",\"source\":{\"bytes\":78507,\"sha256\":\"14db71135da9334facc89310a95a8ff811e795d9ac3551758fb110eea33349ed\",\"git_blob\":\"994a7e69a80cafe30ba2e1c873d86e76fa3ee70b\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":3,\"provider_index\":2,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCompactExecution\",\"source\":{\"bytes\":95023,\"sha256\":\"a770946ebe4ec8951b51c34a292a2e75e1f2f083808cb9ebb947b085fd3a1121\",\"git_blob\":\"deefa852a33bb36b3453898fae41bbe482581f65\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":4,\"provider_index\":3,\"module\":\"P196.OriginalCountObserver.StageThirtyThreePrefixFamily\",\"source\":{\"bytes\":9605,\"sha256\":\"1eb441b156def117a25440946073b9493b8761460746b903a0e658fbeb40e853\",\"git_blob\":\"81c24ad8b1b0c5de670a61e5593f8c045ab45866\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":5,\"provider_index\":4,\"module\":\"P196.OriginalCountObserver.StageThirtyThreeCertificateSupport\",\"source\":{\"bytes\":7511,\"sha256\":\"944fb7bcd4c4018c703ac17948203e7dae25c10067fca5aac7cf2f89ec2560d9\",\"git_blob\":\"eb6427cbfece9037750ae3695212b676c13b1303\"},\"required_status\":\"REQUIRE_FULL_PASS\"}]")
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [13, 6, 7, 6, 0]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact four selected edges or ordered audit vector differs")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    validate_zero_entry_evidence()
    for target in TARGETS:
        if target["source"]["git_blob"] in CONTINUED_SOURCES:
            read_original_zero_entry_authority(target)
    assert_continuation_paths_absent()
    configure_deadline()
    SUMMARY["original_zero_entry_terminal_adoption"] = ZERO_ENTRY_POLICY["pins"]["adoption"]
    SUMMARY["original_zero_entry_run_id"] = ZERO_ENTRY_POLICY["original_run_id"]
    SUMMARY["continued_source_ids"] = list(CONTINUED_SOURCES)
    SUMMARY["original_global_source_files_preserved"] = True
    SUMMARY["recursive_continuation"] = False
    write_json("input_identity.json", {
        "manifest": manifest_identity, "controller": ident(Path(__file__).read_bytes()),
        "source_catalog": ident(catalog_bytes), "provider_catalog": ident(provider_bytes),
        "source_commit": HEAD, "targets": 5, "inline_audits": 32, "imported_audits": 32,
        "accepted": 12, "owned_PASS": 11, "native_inline_only": 0,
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
    name = "original196-stage33-machine-repair-four-continuations-current23-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_GENERIC_TWO_ORIGINAL_FULL_PASS_COPY_ONLY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 0, "original_FULL_PASS_providers": 2,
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
        raise RuntimeError("Root admission must match the exact typed eight-field manifest and zero-entry-adoption template")
    if (block.get("schema") != ZERO_ENTRY_POLICY["current_admission_schema"]
            or block.get("repository") != REPO or block.get("run_id") != RUN
            or block.get("run_attempt") != 1 or block.get("head") != HEAD
            or block.get("manifest") != ident(MANIFEST_PATH.read_bytes())
            or block.get("zero_entry_adoption") != ZERO_ENTRY_POLICY["pins"]["adoption"]):
        raise RuntimeError("Root creation admission belongs to a different original run")
    entries = block.get("entries", [])
    ids = [entry.get("source_git_blob") for entry in entries]
    if len(ids) > 5 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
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
    if len(INITIAL_PROVIDER_MODULES) != 23:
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
        CONTROL_STAGE = "EXACT_TWENTY_THREE_QUALIFIED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_FIVE_ONE_REPAIR_FOUR_HELD_STAGE33_SOURCE_CHECK"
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
