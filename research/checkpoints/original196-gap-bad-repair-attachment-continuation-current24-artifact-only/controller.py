#!/usr/bin/env python3
"""Four exact history obstruction sources over twenty-three exact copied providers.
INERT_PREPARATION_REQUIRES_DISTINCT_ROOT_CONTROL. Root alone freezes, activates and creates authority.
Accepted sources and objects are copied only; old unentered drafts remain unselected.
All four complete source-author public-type and axiom drivers are retained literally.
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
PREFIX = "research/checkpoints/original196-gap-bad-repair-attachment-continuation-current24-artifact-only"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("original196-gap-bad-repair-attachment-continuation-current24-artifact-only-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8302706624
CLAIM_MARKER = "ORIGINAL196_GAP_BAD_REPAIR_ATTACHMENT_CONTINUATION_CURRENT24_HOSTED_RESERVED"
TARGET_SOURCES = ("08a08efcb18dd68cc75d03d783bac603433e2f53", "f66276ad5134aef8292251d85c426f079b8e161d", "b832173d2245d747840f2706c2589c1295170d18", "b87bf2295d6699bb25c02b38ec8797bf7e65a0c7")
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

EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a", "5e2690f4d5ac765f84b5578a0d911d3c63446b63", "e33c5eae38a767f07dbd76def9d70eb6f9bba27a", "9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25", "6893e564a826aae08160435adfd2130a7749592d", "2cffb794c905141f3e024d8eb01f609cd78bfebb", "9eefec72cefb59ca0534f13de3f5c9e8bef6f370", "147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d", "655218248ad33ec242e6a6f0cc72a6d23299c80c", "4443e48af386eb948f5a6e3596f19b62d08392ff", "7da21f9d993fc67bafc394900485cd9b4d4ad5a8", "125d21dbedb34c9d374cc6467b3356550a6fbfa9", "afdf35ebdf45c94d29092524c9004a8cb8564aa6", "ac572f0702bf1c8f493ee6e390a96b5261d9134b", "6fec82011646e3f36fb2736223d71f4885a35d3a", "c34f4431e20b6fd8317e84627e6cb54fd2835b16", "e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0", "6215c4ecd3827f5098d7760004873120e2dc1b5f", "12d241d49009082da68ddba379f77fc3619f8815", "d8e103ea84dc14469ed4da6e7e3c9b411d525930", "a335a1750fbddf2290e806f30ce25993c86c6fba", "fc758e0917bd09ebc663a9e4c98ffd59c744b717", "976e2a254bce51bed7458ce1b19d361be5be35d3", "eda288f1cf28904757933e589eddf70b394b3e1c", "b91d4bd5bd5048472b83c27d15ff5de813f6dd21", "b4a587b62b82d7d9be2a5722b186f88a88a0a709", "887c3fdae0863a22aeff4f4e41b19fc2b456e048", "7ae489486ab705da3a8ddc2c6649c19d976b81bb", "798722ed5828721f3a38bc7a512e04758ad6189e", "a86b89a9be75d3c620624b26d973d9fb963d2d40", "a374e33c8388147f47f32129a546e54163b4c873", "3dbe89ab07367ea3c55847ff4ea8734701437a5d", "80fbbf89fed554fe03c393066c3ccd897e66b9bf", "2e86b5f3502cae346edf047b015b4e2142486c10", "6e8571eaacb2bfce33a9d62ea94c3b50c970e591", "ca8e01f13bafeb6153f5aa2045a540ed6bb4c977", "a19644906bf08a267956e5a8df2dbac809db615c", "611f364930a4b8b319cbba1a44d47bf9cc68a246", "0abe849e07db2c64a6d00143376e28ca54f1e756", "18213be9fe89f5fa504f82cda65dc20b7deefa74", "76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d", "f493f640ff10c43a87e3fde5edd769f46df2f35c", "896b0be0900cd9a17aa0764c73b23d8c14a330e0", "b242d60be936dd26116f250e40fdfb49a1bcb58b", "782e258924b989674cfe9332626598c2c1c4a127", "a3197e4a9a57fd55daa0bdf69f124b1f0edea88b", "29cc2b34c1ddad556d3caef3fb08fd9c606c43d6", "cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874", "983a109f248b29c2a413f43c7f82ce6d494dc65c", "f428557eb582dfdbc6925dd60b281e16791852d4", "f4da57dd3f157386d559979369b7f1ec22c5ba13", "db9991b7f5898cd3869e6697e744ae22635cd38c", "b7fa539eaaad1e67d0dfd500c713b48029038e6a", "3667aec4de29253410bc98892ee6e2a26e7dd7e7", "eb39640d04a0918135fbc1d82389f1fba92dd109", "f6f0e25e69a4c00faef20b25cbc2997270bf0a37", "89e95cff67fb524738997c174733d2666ea25b79", "0eb4271719492802d0a05c5959af91a69dd622fb", "98144c761168f883ca7e32da6e266153fd18fa22", "ec1fe3f57f184ee91e675a67507b5f4646e52309", "62732d4dc2747c7e706d85d4aedfa82963fabb49", "39bb799a00da6c113ebffb1054a754d23b058c5d", "e26605e4a6c4a81b7fbfea31b56ca80252861ad8", "d507f7a1e13c9d7fb59714e99ba0b05ea2999c70", "82ec308d5a8e45e74486e22dfa674fcbba7b15e9", "4dee19e50d833bfd96ce5d23646a37465c659c4e", "d789dc2bdbbac5519006679c2927121971c64155", "5e2514f514845c401c01a59118ed5ff14c3d8d89", "967a4bef1173586b5349f590443d64dd1c1464d3", "2005d037b228ef846acfcfee73f7d4f341829b48", "f8c9f4a6f6dc608a5df609099ae41438cf03322a", "9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a", "63c62139734f4a57aaf8603ff912e3fc17e3ec13", "fef79df9be0408a4ab27ca94cd7c70deb785cfd8", "bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7", "108f198d498187e01db13d67bf91decf2c48dd23", "bae048b057b3655f308d70a3a2714025bee2b5f5", "5672a02bac9dea8ea9fe4846911528f4b3a2b061", "0c4b6526071993436dc4ce8a02ecd40369d16b7a", "32a001ea3bd0359a9048f374b4a99787d29f9026", "f59fc1765be6c0044d8ab6d819de33277d1dd780", "e4e5c850e31995ac2998284429e5b4d3ce8bd53a", "e73756bf350397a471c4c2c1646daddc21aa0edb", "b3f4f43713dab0b9855c15be8c1a9e39f71d5881", "55015bb61c0e4da67908e27eaa22d0f9727e49b1", "a4931074a18c17680e1f7e5f7ffc569292c3e70c", "b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f", "9a24550d2de2a7721d012966a395d3d244a88d6b", "f45d1b6ca5cabe9b817a59caeab27f319796bee2", "da9eff3b22736311c3ce335633a875bfdb211e65", "1da8e621ef4539a14761c2170cda665835745d38", "eda26e97646a6d1f77c2c2c3af0a0022a7d1461b", "358afe43829f10bb0a64179c2eb3875e44a39f61", "d27f9d79fb4526557efda01c6de45736e71461f2", "4574ec3d8d3a86efc5210b19c3714c761f57d780", "52a20d0ab91c4eaf509007603a416f1876ab014e", "19bfc1854a431c69ebbdcf9b2ad136c38cacedc4", "595341b060a99fa758a1d9ccd1f08f0e79ccc003", "8610cc84df29e818dbf7169ff52bf5093696adf1", "bb74ce90df3360b483ac3db167bcdabd4175ba3e", "ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df", "f3a427d6ce67df47a97ba017262a57f2b4ae0703", "11f662e83c3c16df27b27e6f4b54f593f7ec8532", "e8a024aa48c4b31741c0ecfbd69d05a3580af427", "2d9ffa9ee27f4d9b3e86cbec3471f25ca21f672a", "8caeee1750a4a215143583713f785010618b5e02", "8cc71805ad7009bd698a8f78d9960bd8eceff325", "ee5198cc2dae7b14bb2b6075bf717bf83cae8238")
ROOT_BINDINGS = {}
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0

TARGET_SPECS = json.loads("[{\"module\":\"P196.OriginalCountObserver.FixedHistoryBackwardGap\",\"source\":{\"bytes\":3911,\"sha256\":\"28a54e563acb159bba4db835948b4f76ce5c455c83402e091c4670ebee380812\",\"git_blob\":\"08a08efcb18dd68cc75d03d783bac603433e2f53\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"audits\":[\"P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\"],\"imported_audits\":[\"P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\"],\"type_checks\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"For each fixed history depth, some word in the full history language lacks a same-depth predecessor under original stepWord. No literal196, paired-signature lifting, or safety conclusion is asserted.\",\"predecessor\":{\"source\":{\"bytes\":3850,\"sha256\":\"6794eb223f7d326ef9860da3ea948c8e6268d6c02033532cfe331effcd3fd166\",\"git_blob\":\"8caeee1750a4a215143583713f785010618b5e02\"},\"original_status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"original_invocations\":1,\"original_run\":\"53272308018\",\"original_job\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_receipt\":{\"bytes\":28254,\"sha256\":\"59313c45a8f4880424a4de3e2ef450b67b371b6430162e6e4b6c5183c772d1e6\",\"git_blob\":\"dfae17557d0aec1fad3bf9380a81a524703ac94e\"},\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"repair_delta\":{\"bytes\":2141,\"sha256\":\"81a721c771e7bbc15defbefc71ddb8ce968480fc1fba6a72a1889a764ccc8c57\",\"git_blob\":\"e872723728424beb26ae88a46d04f1f64ad0b70e\"},\"historical_source_basis\":null},\"entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\",\"command\":\"import P196.OriginalCountObserver.FixedHistoryBackwardGap\\n\\nopen Agent107.FoldedTransducer\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine\\n\\nexample : ∀ n : Nat, ∃ w : Word, ModElevenHistory n w ∧\\n    ∀ p : Word, ModElevenHistory n p → stepWord p ≠ w :=\\n  @P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\\n\\n#print axioms P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\\n\",\"kind\":\"COMPLETE_EXAMPLE_IN_LITERAL_DRIVER\"}],\"imported_driver\":{\"bytes\":500,\"sha256\":\"3ca4d29790a00a63e08002365bd73d56086929e764a7146bfdc9cee8a51badcd\",\"git_blob\":\"0f2b51bf3b1f9a97eb5d716f373a08538324afc6\"},\"diagnostic_directives\":[]},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"imports\":[\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton\"],\"imported_audits\":[\"bad_target_ready\",\"bad_target_width\",\"bad_target_mod_nine\",\"bad_target_bad\",\"bad_target_full_fibre_singleton\",\"bad_target_history\",\"bad_target_coordinates\",\"bad_target_canonical_realization\",\"h10_bad_singleton_width_seventeen\",\"not_h10_singleton_safety_at_width_seventeen\",\"bad_target_base_fibre_singleton\"],\"type_checks\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"A Ready width17 original BadWord has genuine H10 ancestry and a singleton complete fullRawSignature fibre among Ready words. This refutes the stated width17 H10 singleton-to-safety bridge, with no literal196 or first-hit claim.\",\"predecessor\":{\"source\":{\"bytes\":56965,\"sha256\":\"06a5e62f18d964f07f02b7d42ba02688274da11cf624195900ba5cb2510fa5d0\",\"git_blob\":\"8cc71805ad7009bd698a8f78d9960bd8eceff325\"},\"original_status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"original_invocations\":1,\"original_run\":\"53272308018\",\"original_job\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_receipt\":{\"bytes\":88705,\"sha256\":\"8fe6646e622651c36b61611ba808c0a78ed91695957f41733db2d72faf551735\",\"git_blob\":\"006636b8977e727d828479455bf16692eb250c9d\"},\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"repair_delta\":{\"bytes\":7346,\"sha256\":\"9ff4ca673772748f8a65424d9cffbc322f94728575acb3b5f453b86bd34c1c0e\",\"git_blob\":\"239e8ce2ef36b242075d8abc77d21ce49c1d4501\"},\"historical_source_basis\":null},\"entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"header\":\"theorem bad_target_ready : Ready badTarget\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"header\":\"theorem bad_target_width : width badTarget = 17\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"header\":\"theorem bad_target_mod_nine : V badTarget % 9 = 1\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"header\":\"theorem bad_target_bad : BadWord (width badTarget) (columns badTarget)\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"header\":\"theorem bad_target_full_fibre_singleton (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature badTarget) :\\n    w = badTarget\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"header\":\"theorem bad_target_history : ModElevenHistory 10 badTarget\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"header\":\"theorem bad_target_coordinates :\\n    badTarget.pairs.length = 8 ∧ badTarget.center = some 0\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"header\":\"theorem bad_target_canonical_realization :\\n    ∃ (n : Nat) (d : Nat → Nat), Canonical n d 17 ∧\\n      ∀ i, i < 17 → columnSum d 17 i = columns badTarget i\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"header\":\"theorem h10_bad_singleton_width_seventeen :\\n    ∃ w : Word, ModElevenHistory 10 w ∧\\n      width w = 17 ∧ BadWord (width w) (columns w) ∧\\n      w.pairs.length = 8 ∧ w.center = some 0 ∧\\n      ∀ v : Word, Ready v →\\n        fullRawSignature v = fullRawSignature w → v = w\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\",\"header\":\"theorem not_h10_singleton_safety_at_width_seventeen :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → width w = 17 →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w))\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton\",\"header\":\"theorem bad_target_base_fibre_singleton (w : Word) (hw : Ready w)\\n    (hn : w.pairs.length = 8)\\n    (hb : observation fullBase w = observation fullBase badTarget) :\\n    w = badTarget\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"}],\"imported_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"},\"diagnostic_directives\":[]},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\",\"source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"imports\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"P196.OriginalCountObserver.HistoryTenBadSingleton\"],\"audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe\",\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad\"],\"imported_audits\":[\"literal196_target_last_five_not_all_safe\",\"literal196_full_class_not_first_bad\"],\"type_checks\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"The fixed singleton full-signature class cannot be a first Bad coefficient word of the literal196 orbit at clock k >= 10. The same actual last five predecessor words and their mod11 qualification are retained; no all-class safety claim.\",\"predecessor\":{\"original_source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"original_status\":\"UNENTERED_BLOCKED\",\"original_invocations\":0,\"original_entry\":null,\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_catalog_sequence\":4,\"historical_source_basis\":null},\"entry_kind\":\"ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION\",\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe\",\"header\":\"theorem literal196_target_last_five_not_all_safe\\n    (k : Nat) (hk : 10 ≤ k)\\n    (he : foldPrefix (iterPairs seed196Columns 3 k).1\\n      (iterPairs seed196Columns 3 k).2 = target) :\\n    ¬ (∀ j : Nat, k - 5 ≤ j → j < k →\\n      ¬ BadWord (iterPairs seed196Columns 3 j).1\\n        (iterPairs seed196Columns 3 j).2)\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad\",\"header\":\"theorem literal196_full_class_not_first_bad\\n    (k : Nat) (hk : 10 ≤ k)\\n    (he : fullRawSignature\\n      (foldPrefix (iterPairs seed196Columns 3 k).1\\n        (iterPairs seed196Columns 3 k).2) = fullRawSignature badTarget) :\\n    ¬ (BadWord (iterPairs seed196Columns 3 k).1\\n        (iterPairs seed196Columns 3 k).2 ∧\\n      ∀ j : Nat, j < k →\\n        ¬ BadWord (iterPairs seed196Columns 3 j).1\\n          (iterPairs seed196Columns 3 j).2)\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"}],\"imported_driver\":{\"bytes\":1879,\"sha256\":\"0f09ba08bdcd8ea2e98e38075a2fb4fb7925d769779b777ace1160437a28a8ea\",\"git_blob\":\"ddc21d18e27adee0769fec3fae0db8f00c07bf91\"},\"diagnostic_directives\":[\"#check reconstructed_full\",\"#check reconstructed_width\",\"#check reconstructed_columns\",\"#check folded_bad_is_original\",\"#check literal196_target_last_five_not_all_safe\",\"#check literal196_full_class_not_first_bad\"]},{\"module\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary\",\"source\":{\"bytes\":9215,\"sha256\":\"d78a1b7cbadd11d7d0d8f35fc87b2755a45e9c8a7539da593662f68b8cf56800\",\"git_blob\":\"b87bf2295d6699bb25c02b38ec8797bf7e65a0c7\"},\"imports\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton\"],\"audits\":[\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.keyed_same_count_predecessor\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.full_raw_parent_observation\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.counted_singleton_step\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_first_full_fibre_singleton\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_second_full_fibre_singleton\"],\"imported_audits\":[\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.keyed_same_count_predecessor\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.full_raw_parent_observation\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.counted_singleton_step\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.bad_first_full_fibre_singleton\",\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.bad_second_full_fibre_singleton\"],\"type_checks\":[],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"The six exact public types establish count-preserving keyed predecessor transfer, a conditional counted-singleton step, and the first two full-raw successor fibres of the specified badTarget. Uniform propagation and original196 all-time safety remain open.\",\"predecessor\":null,\"entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"full_imported_type_assertions\":[{\"name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.keyed_same_count_predecessor\",\"header\":\"theorem keyed_same_count_predecessor {B P : Nat} {K : Type}\\n    (A : DFA B) (M : DFA P) (key : Fin P → K)\\n    (v w p : Word)\\n    (hc : v.pairs.length = w.pairs.length)\\n    (he : keyedPrefixObservation A M key v =\\n      keyedPrefixObservation A M key w)\\n    (hp : Ready p) (hv : v = stepWord p) :\\n    ∃ q : Word, Ready q ∧ w = stepWord q ∧\\n      q.pairs.length = p.pairs.length ∧\\n      key (M.run M.start q.pairs) = key (M.run M.start p.pairs) ∧\\n      q.center = p.center\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.full_raw_parent_observation\",\"header\":\"theorem full_raw_parent_observation (p v : Word) (hp : Ready p)\\n    (he : fullRawSignature v = fullRawSignature (stepWord p)) :\\n    ∃ q : Word, Ready q ∧ v = stepWord q ∧\\n      q.pairs.length = p.pairs.length ∧\\n      observation inner q = observation inner p\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.CountedReadySingleton\",\"header\":\"def CountedReadySingleton {N : Nat} (M : DFA N) (w : Word) : Prop\",\"kind\":\"COMPLETE_DEFINITION_ASSERTION_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.counted_singleton_step\",\"header\":\"theorem counted_singleton_step {B P : Nat}\\n    (A : DFA B) (M : DFA P) (p : Word)\\n    (hp : Ready p) (hs : CountedReadySingleton M p) :\\n    CountedReadySingleton (observer A M) (stepWord p)\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_first_full_fibre_singleton\",\"header\":\"theorem bad_first_full_fibre_singleton (v : Word) (hv : Ready v)\\n    (he : fullRawSignature v = fullRawSignature (stepWord badTarget)) :\\n    v = stepWord badTarget\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"},{\"name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_second_full_fibre_singleton\",\"header\":\"theorem bad_second_full_fibre_singleton (v : Word) (hv : Ready v)\\n    (he : fullRawSignature v =\\n      fullRawSignature (stepWord (stepWord badTarget))) :\\n    v = stepWord (stepWord badTarget)\",\"kind\":\"COMPLETE_NAMED_WRAPPER_IN_LITERAL_DRIVER\"}],\"imported_driver\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"},\"diagnostic_directives\":[]}]")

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

SELECTED_DEPENDENCY_EDGES = json.loads("[{\"consumer_index\":3,\"provider_index\":2,\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":4,\"provider_index\":2,\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"required_status\":\"REQUIRE_FULL_PASS\"}]")
SOURCE_DIAGNOSTICS = json.loads("{\"schema\":\"P196_GAP_BAD_ATTACHMENT_KEYED_FOUR_CURRENT24_EXACT_DIAGNOSTICS_V1\",\"source_manifest\":{\"bytes\":142039,\"sha256\":\"fb15147a42383f97c8333c56bbfa262c09af213305cba7aa91e3faf73de602ab\",\"git_blob\":\"73732765c2f26df1d3c19362dc1c4c5b4eb345df\"},\"allowed_commands\":[\"check\"],\"excluded_commands\":[\"eval\",\"reduce\"],\"sources\":[{\"source\":{\"bytes\":3911,\"sha256\":\"28a54e563acb159bba4db835948b4f76ce5c455c83402e091c4670ebee380812\",\"git_blob\":\"08a08efcb18dd68cc75d03d783bac603433e2f53\"},\"lines\":[],\"positions\":[]},{\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"lines\":[],\"positions\":[]},{\"source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"lines\":[\"#check reconstructed_full\",\"#check reconstructed_width\",\"#check reconstructed_columns\",\"#check folded_bad_is_original\",\"#check literal196_target_last_five_not_all_safe\",\"#check literal196_full_class_not_first_bad\"],\"positions\":[{\"line\":68,\"text\":\"#check reconstructed_full\"},{\"line\":75,\"text\":\"#check reconstructed_width\"},{\"line\":84,\"text\":\"#check reconstructed_columns\"},{\"line\":105,\"text\":\"#check folded_bad_is_original\"},{\"line\":163,\"text\":\"#check literal196_target_last_five_not_all_safe\"},{\"line\":194,\"text\":\"#check literal196_full_class_not_first_bad\"}]},{\"source\":{\"bytes\":9215,\"sha256\":\"d78a1b7cbadd11d7d0d8f35fc87b2755a45e9c8a7539da593662f68b8cf56800\",\"git_blob\":\"b87bf2295d6699bb25c02b38ec8797bf7e65a0c7\"},\"lines\":[],\"positions\":[]}]}")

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
CURRENT17_CONSUMED_TIMEOUT_SPEC = json.loads("{\"source\":{\"bytes\":92630,\"sha256\":\"1ee7499b4c4c336fb2ac3c4c06220c55920f276cbfb2d8432210b5b7c1219742\",\"git_blob\":\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\"},\"receipt\":{\"bytes\":192435,\"sha256\":\"1ded4e10a793a5ac2c1f53cb9662c460542dda23bca3bb69efd667b8e8302fa6\",\"git_blob\":\"0122fd5253bc5cb6041d81fd6e6b982ec12a3e12\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"invocations\":1,\"wall_timeout\":true,\"elapsed_seconds\":1200.0291354600001,\"exit_code\":-9,\"stdout_identity\":{\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\"},\"stderr_identity\":{\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\"},\"accepted_object\":false,\"proof_site_location\":\"UNLOCATED_EMPTY_ORIGINAL_STREAMS\",\"original_global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json\",\"consumed_current_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/bb74ce90df3360b483ac3db167bcdabd4175ba3e.json\",\"unchanged_source_reentry\":false,\"subsequent_consumed_repair\":{\"source\":{\"bytes\":117421,\"sha256\":\"18b237c805d79bf3ccd27a47698603fa75a1983e29de06f9f483419e18ac0c19\",\"git_blob\":\"ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df\"},\"receipt\":{\"bytes\":150229,\"sha256\":\"91720d6457842b071fd36421198014570bd55ba9802c4a71f355102d7fae1592\",\"git_blob\":\"e5e7613db09351373f8b88d46df9ba0b1d99c3f6\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"invocations\":1,\"wall_timeout\":true,\"elapsed_seconds\":1200.037799206,\"exit_code\":-9,\"stdout_identity\":{\"bytes\":4096,\"sha256\":\"3b6bc05e857ef37c799716b34ace43fea8c938b87a1bdee37d9dbd9832cbc3ff\",\"git_blob\":\"fb7a759034c54f403d498807a24391ffde452539\"},\"stderr_identity\":{\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\",\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\"},\"accepted_object\":false,\"proof_site_location\":\"MEASURED_ONE_0_16_1740_60_UNSOLVED_FALSE_DISJUNCTION_PARTIAL_4096_BYTE_STREAM\",\"original_global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df.json\",\"consumed_current_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df.json\",\"unchanged_source_reentry\":false}}")
TYPED_DRIVER_SPECS = json.loads("{\"P196.OriginalCountObserver.FixedHistoryBackwardGap\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\",\"qualified_name\":\"P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\",\"source_directive\":\"#print axioms fixed_depth_missing_parent\",\"type_check_command\":\"#check @P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\",\"literal_typed_driver\":{\"bytes\":500,\"sha256\":\"3ca4d29790a00a63e08002365bd73d56086929e764a7146bfdc9cee8a51badcd\",\"git_blob\":\"0f2b51bf3b1f9a97eb5d716f373a08538324afc6\"}}],\"text\":\"import P196.OriginalCountObserver.FixedHistoryBackwardGap\\n\\nopen Agent107.FoldedTransducer\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine\\n\\nexample : ∀ n : Nat, ∃ w : Word, ModElevenHistory n w ∧\\n    ∀ p : Word, ModElevenHistory n p → stepWord p ≠ w :=\\n  @P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\\n\\n#print axioms P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\\n\",\"identity\":{\"bytes\":500,\"sha256\":\"3ca4d29790a00a63e08002365bd73d56086929e764a7146bfdc9cee8a51badcd\",\"git_blob\":\"0f2b51bf3b1f9a97eb5d716f373a08538324afc6\"}},\"P196.OriginalCountObserver.HistoryTenBadSingleton\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"qualified_name\":\"bad_target_ready\",\"source_directive\":\"#print axioms bad_target_ready\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"imported_wrapper_qualified_name\":\"bad_target_ready\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"qualified_name\":\"bad_target_width\",\"source_directive\":\"#print axioms bad_target_width\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"imported_wrapper_qualified_name\":\"bad_target_width\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"qualified_name\":\"bad_target_mod_nine\",\"source_directive\":\"#print axioms bad_target_mod_nine\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"imported_wrapper_qualified_name\":\"bad_target_mod_nine\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"qualified_name\":\"bad_target_bad\",\"source_directive\":\"#print axioms bad_target_bad\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"imported_wrapper_qualified_name\":\"bad_target_bad\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"qualified_name\":\"bad_target_full_fibre_singleton\",\"source_directive\":\"#print axioms bad_target_full_fibre_singleton\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"imported_wrapper_qualified_name\":\"bad_target_full_fibre_singleton\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"qualified_name\":\"bad_target_history\",\"source_directive\":\"#print axioms bad_target_history\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"imported_wrapper_qualified_name\":\"bad_target_history\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"qualified_name\":\"bad_target_coordinates\",\"source_directive\":\"#print axioms bad_target_coordinates\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"imported_wrapper_qualified_name\":\"bad_target_coordinates\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"qualified_name\":\"bad_target_canonical_realization\",\"source_directive\":\"#print axioms bad_target_canonical_realization\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"imported_wrapper_qualified_name\":\"bad_target_canonical_realization\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"qualified_name\":\"h10_bad_singleton_width_seventeen\",\"source_directive\":\"#print axioms h10_bad_singleton_width_seventeen\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"imported_wrapper_qualified_name\":\"h10_bad_singleton_width_seventeen\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\",\"qualified_name\":\"not_h10_singleton_safety_at_width_seventeen\",\"source_directive\":\"#print axioms not_h10_singleton_safety_at_width_seventeen\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\",\"imported_wrapper_qualified_name\":\"not_h10_singleton_safety_at_width_seventeen\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton\",\"qualified_name\":\"bad_target_base_fibre_singleton\",\"source_directive\":\"#print axioms bad_target_base_fibre_singleton\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton\",\"imported_wrapper_qualified_name\":\"bad_target_base_fibre_singleton\",\"literal_typed_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}}],\"text\":\"import P196.OriginalCountObserver.HistoryTenBadSingleton\\n\\nnamespace P196.OriginalCountObserver.HistoryTenBadSingletonAudit\\n\\nopen DecimalDigits FoldedDecimal\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalCountObserver.CorrelatedPredecessors\\nopen P196.OriginalCountObserver.RawPrefixProjection\\nopen P196.OriginalCountObserver.FixedDepthTwoBase\\nopen P196.OriginalCountObserver.FixedDepthTwoImageProjection\\nopen P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine\\nopen P196.OriginalArithmeticGuard (V)\\n\\n\\nopen P196.OriginalCountObserver.HistoryTenBadSingleton\\n\\ntheorem bad_target_ready : Ready badTarget := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\\n\\ntheorem bad_target_width : width badTarget = 17 := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\\n\\ntheorem bad_target_mod_nine : V badTarget % 9 = 1 := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\\n\\ntheorem bad_target_bad : BadWord (width badTarget) (columns badTarget) := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\\n\\ntheorem bad_target_full_fibre_singleton (w : Word) (hw : Ready w)\\n    (he : fullRawSignature w = fullRawSignature badTarget) :\\n    w = badTarget := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton w hw he\\n\\ntheorem bad_target_history : ModElevenHistory 10 badTarget := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\\n\\ntheorem bad_target_coordinates :\\n    badTarget.pairs.length = 8 ∧ badTarget.center = some 0 := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\\n\\ntheorem bad_target_canonical_realization :\\n    ∃ (n : Nat) (d : Nat → Nat), Canonical n d 17 ∧\\n      ∀ i, i < 17 → columnSum d 17 i = columns badTarget i := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\\n\\ntheorem h10_bad_singleton_width_seventeen :\\n    ∃ w : Word, ModElevenHistory 10 w ∧\\n      width w = 17 ∧ BadWord (width w) (columns w) ∧\\n      w.pairs.length = 8 ∧ w.center = some 0 ∧\\n      ∀ v : Word, Ready v →\\n        fullRawSignature v = fullRawSignature w → v = w := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\\n\\ntheorem not_h10_singleton_safety_at_width_seventeen :\\n    ¬ (∀ w : Word, ModElevenHistory 10 w → width w = 17 →\\n      (∀ v : Word, ModElevenHistory 10 v →\\n        fullRawSignature v = fullRawSignature w → v = w) →\\n      ¬ BadWord (width w) (columns w)) := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\\n\\ntheorem bad_target_base_fibre_singleton (w : Word) (hw : Ready w)\\n    (hn : w.pairs.length = 8)\\n    (hb : observation fullBase w = observation fullBase badTarget) :\\n    w = badTarget := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton w hw hn hb\\n\\n#print axioms bad_target_ready\\n#print axioms bad_target_width\\n#print axioms bad_target_mod_nine\\n#print axioms bad_target_bad\\n#print axioms bad_target_full_fibre_singleton\\n#print axioms bad_target_history\\n#print axioms bad_target_coordinates\\n#print axioms bad_target_canonical_realization\\n#print axioms h10_bad_singleton_width_seventeen\\n#print axioms not_h10_singleton_safety_at_width_seventeen\\n#print axioms bad_target_base_fibre_singleton\\n\\nend P196.OriginalCountObserver.HistoryTenBadSingletonAudit\\n\",\"identity\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"}},\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe\",\"qualified_name\":\"literal196_target_last_five_not_all_safe\",\"source_directive\":\"#print axioms literal196_target_last_five_not_all_safe\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe\",\"imported_wrapper_qualified_name\":\"literal196_target_last_five_not_all_safe\",\"literal_typed_driver\":{\"bytes\":1879,\"sha256\":\"0f09ba08bdcd8ea2e98e38075a2fb4fb7925d769779b777ace1160437a28a8ea\",\"git_blob\":\"ddc21d18e27adee0769fec3fae0db8f00c07bf91\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad\",\"qualified_name\":\"literal196_full_class_not_first_bad\",\"source_directive\":\"#print axioms literal196_full_class_not_first_bad\",\"type_check_command\":\"#check @P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad\",\"imported_wrapper_qualified_name\":\"literal196_full_class_not_first_bad\",\"literal_typed_driver\":{\"bytes\":1879,\"sha256\":\"0f09ba08bdcd8ea2e98e38075a2fb4fb7925d769779b777ace1160437a28a8ea\",\"git_blob\":\"ddc21d18e27adee0769fec3fae0db8f00c07bf91\"}}],\"text\":\"import P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\\n\\nnamespace P196.OriginalCountObserver.HistoryTenBadSingletonFirstHitAudit\\n\\nopen DecimalDigits FoldedDecimal OverflowCarryNormalization\\nopen Agent107.FoldedTransducer\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen Agent107.FoldedTransducer.FirstCountFourModEleven\\nopen P196.OriginalArithmeticGuard\\nopen P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine\\nopen P196.OriginalCountObserver.HistoryTenBadSafeAncestry\\nopen P196.OriginalCountObserver.HistoryTenBadSingleton\\nopen P196.OriginalCountObserver.FixedDepthTwoImageProjection\\nopen P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\\n\\nset_option autoImplicit false\\n\\ntheorem literal196_target_last_five_not_all_safe\\n    (k : Nat) (hk : 10 ≤ k)\\n    (he : foldPrefix (iterPairs seed196Columns 3 k).1\\n      (iterPairs seed196Columns 3 k).2 = target) :\\n    ¬ (∀ j : Nat, k - 5 ≤ j → j < k →\\n      ¬ BadWord (iterPairs seed196Columns 3 j).1\\n        (iterPairs seed196Columns 3 j).2) := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe k hk he\\n\\ntheorem literal196_full_class_not_first_bad\\n    (k : Nat) (hk : 10 ≤ k)\\n    (he : fullRawSignature\\n      (foldPrefix (iterPairs seed196Columns 3 k).1\\n        (iterPairs seed196Columns 3 k).2) = fullRawSignature badTarget) :\\n    ¬ (BadWord (iterPairs seed196Columns 3 k).1\\n        (iterPairs seed196Columns 3 k).2 ∧\\n      ∀ j : Nat, j < k →\\n        ¬ BadWord (iterPairs seed196Columns 3 j).1\\n          (iterPairs seed196Columns 3 j).2) := by\\n  exact P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad k hk he\\n\\n#print axioms literal196_target_last_five_not_all_safe\\n#print axioms literal196_full_class_not_first_bad\\n\\nend P196.OriginalCountObserver.HistoryTenBadSingletonFirstHitAudit\\n\",\"identity\":{\"bytes\":1879,\"sha256\":\"0f09ba08bdcd8ea2e98e38075a2fb4fb7925d769779b777ace1160437a28a8ea\",\"git_blob\":\"ddc21d18e27adee0769fec3fae0db8f00c07bf91\"}},\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary\":{\"bindings\":[{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.keyed_same_count_predecessor\",\"qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.keyed_same_count_predecessor\",\"source_directive\":\"#print axioms keyed_same_count_predecessor\",\"type_check_command\":\"#check @P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.keyed_same_count_predecessor\",\"literal_typed_driver\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.full_raw_parent_observation\",\"qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.full_raw_parent_observation\",\"source_directive\":\"#print axioms full_raw_parent_observation\",\"type_check_command\":\"#check @P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.full_raw_parent_observation\",\"literal_typed_driver\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.counted_singleton_step\",\"qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.counted_singleton_step\",\"source_directive\":\"#print axioms counted_singleton_step\",\"type_check_command\":\"#check @P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.counted_singleton_step\",\"literal_typed_driver\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_first_full_fibre_singleton\",\"qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.bad_first_full_fibre_singleton\",\"source_directive\":\"#print axioms bad_first_full_fibre_singleton\",\"type_check_command\":\"#check @P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.bad_first_full_fibre_singleton\",\"literal_typed_driver\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"}},{\"declaration_visibility\":\"public\",\"user_qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_second_full_fibre_singleton\",\"qualified_name\":\"P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.bad_second_full_fibre_singleton\",\"source_directive\":\"#print axioms bad_second_full_fibre_singleton\",\"type_check_command\":\"#check @P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit.bad_second_full_fibre_singleton\",\"literal_typed_driver\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"}}],\"text\":\"import P196.OriginalCountObserver.SingletonPropagationDepthBoundary\\n\\nnamespace P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit\\n\\nopen Agent107.FoldedTransducer Agent107.FoldedDFA\\nopen Agent104.DFASafety.FinitePrefixCertificate\\nopen P196.OriginalCountObserver.CorrelatedPredecessors\\nopen P196.OriginalCountObserver.CorrelatedPredecessorEquality\\nopen P196.OriginalCountObserver.RawPrefixProjection\\nopen P196.OriginalCountObserver.FixedDepthTwoBase\\nopen P196.OriginalCountObserver.FixedDepthTwoImageProjection\\nopen P196.OriginalCountObserver.HistoryTenBadSingleton\\nopen P196.OriginalCountObserver.SingletonPropagationDepthBoundary\\n\\nexample : ∀ {N : Nat}, DFA N → Word → Prop :=\\n  @P196.OriginalCountObserver.SingletonPropagationDepthBoundary.CountedReadySingleton\\n\\ntheorem keyed_same_count_predecessor {B P : Nat} {K : Type}\\n    (A : DFA B) (M : DFA P) (key : Fin P → K)\\n    (v w p : Word)\\n    (hc : v.pairs.length = w.pairs.length)\\n    (he : keyedPrefixObservation A M key v =\\n      keyedPrefixObservation A M key w)\\n    (hp : Ready p) (hv : v = stepWord p) :\\n    ∃ q : Word, Ready q ∧ w = stepWord q ∧\\n      q.pairs.length = p.pairs.length ∧\\n      key (M.run M.start q.pairs) = key (M.run M.start p.pairs) ∧\\n      q.center = p.center := by\\n  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.keyed_same_count_predecessor A M key v w p hc he hp hv\\n\\ntheorem full_raw_parent_observation (p v : Word) (hp : Ready p)\\n    (he : fullRawSignature v = fullRawSignature (stepWord p)) :\\n    ∃ q : Word, Ready q ∧ v = stepWord q ∧\\n      q.pairs.length = p.pairs.length ∧\\n      observation inner q = observation inner p := by\\n  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.full_raw_parent_observation p v hp he\\n\\ntheorem counted_singleton_step {B P : Nat}\\n    (A : DFA B) (M : DFA P) (p : Word)\\n    (hp : Ready p) (hs : CountedReadySingleton M p) :\\n    CountedReadySingleton (observer A M) (stepWord p) := by\\n  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.counted_singleton_step A M p hp hs\\n\\ntheorem bad_first_full_fibre_singleton (v : Word) (hv : Ready v)\\n    (he : fullRawSignature v = fullRawSignature (stepWord badTarget)) :\\n    v = stepWord badTarget := by\\n  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_first_full_fibre_singleton v hv he\\n\\ntheorem bad_second_full_fibre_singleton (v : Word) (hv : Ready v)\\n    (he : fullRawSignature v =\\n      fullRawSignature (stepWord (stepWord badTarget))) :\\n    v = stepWord (stepWord badTarget) := by\\n  exact P196.OriginalCountObserver.SingletonPropagationDepthBoundary.bad_second_full_fibre_singleton v hv he\\n\\n#print axioms keyed_same_count_predecessor\\n#print axioms full_raw_parent_observation\\n#print axioms counted_singleton_step\\n#print axioms bad_first_full_fibre_singleton\\n#print axioms bad_second_full_fibre_singleton\\n\\nend P196.OriginalCountObserver.SingletonPropagationDepthBoundaryAudit\\n\",\"identity\":{\"bytes\":2953,\"sha256\":\"778ff2542cbf6583f85283239760fdebfd3c8743cd54cfb71b8ac93625477b76\",\"git_blob\":\"e3e9283942e563722c0d1d174e8d87324a315e2c\"}}}")
MOD11_COPY_VALIDATED = False
HISTORY_COPY_VALIDATED = False
D434_COPY_VALIDATED = False
PART01_COPY_VALIDATED = False
PART02_COPY_VALIDATED = False
PART03_COPY_VALIDATED = False
SAFE_PROVIDER_SPEC = json.loads("{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"object\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"},\"imports\":[\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\"],\"transport\":{\"kind\":\"RAW_GIT\",\"payload\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"}},\"status\":\"EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_COPY\",\"qualified_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_run\":\"53272308018\",\"original_job\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_target_index\":3,\"original_entry_kind\":\"FRESH_ORIGINAL_FIRST_COMPILATION\",\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_names\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"imported_full_type_driver\":{\"bytes\":1910,\"sha256\":\"569c3a8775050daaef551a80aaa02ed86327445643dc61a44471ffc0345bb335\",\"git_blob\":\"7d7874b8316e0837673e6b764a835dd6f57dbb30\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"original_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"original_binding\":{\"bytes\":10423,\"sha256\":\"62488eb2ed77fa27f479341065b909131c29bbc0978606ede728755d995f6d66\",\"git_blob\":\"ef24614320f104e52445576f1821a153a50849a0\"},\"original_binding_commit\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\",\"physical_copy_available\":true,\"transport_receipt\":{\"bytes\":4837,\"sha256\":\"4902a90235a7135c21facbe7dac5e6facbb0386e13680b8976ba8b8f16a7bd32\",\"git_blob\":\"442a9e15d77f5a55c328acbdf5b488f4917fe529\"},\"physical_readback\":{\"bytes\":1099261,\"sha256\":\"9ba7b4217df98b05ce65a569ed931ca5d2e052af5cc68a51460a9d0a8fe37e53\",\"git_blob\":\"488f728554720f5afba657f8f2971dd8752d2ca8\"},\"materialization\":{\"bytes\":9113,\"sha256\":\"f417dd2c78fb5eada4cda508b7bf04d7450246f8ee5fbdfedae4c27d49eef42e\",\"git_blob\":\"c399f96cb8007aee9752285bcbd0697fcc5655d0\"},\"physical_path\":\"research/checkpoints/original196-safe-ancestry-object-once-transport01/object/P196/OriginalCountObserver/HistoryTenBadSafeAncestry.olean\",\"physical_commit\":\"7ccffe993210b95114e8db7dbed0472a6383fc24\",\"original_transport_manifest\":{\"bytes\":2913,\"sha256\":\"d4e5e045c0a75e724a9825df5371f1143a33fe78fbb21da23b433c0077bc6262\",\"git_blob\":\"ad2431171f0d2227edb2e7fedc9b794b58acb53f\"},\"compiler_invocations_in_current_context\":0,\"checker_replays_in_current_context\":0}")
SAFE_EVIDENCE_PINS = json.loads("{\"original_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"terminal_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"terminal_metadata\":{\"bytes\":50500,\"sha256\":\"2ebab78bcb0881d879d2a5d83da1fd9cc822c4ab5b947b142fa2472724d6065c\",\"git_blob\":\"37042ffbcd81bfb0fd2db6b41a7c1fcb20fce9d6\"},\"transport\":{\"bytes\":4837,\"sha256\":\"4902a90235a7135c21facbe7dac5e6facbb0386e13680b8976ba8b8f16a7bd32\",\"git_blob\":\"442a9e15d77f5a55c328acbdf5b488f4917fe529\"},\"transport_manifest\":{\"bytes\":2913,\"sha256\":\"d4e5e045c0a75e724a9825df5371f1143a33fe78fbb21da23b433c0077bc6262\",\"git_blob\":\"ad2431171f0d2227edb2e7fedc9b794b58acb53f\"},\"reconstruction\":{\"bytes\":9113,\"sha256\":\"f417dd2c78fb5eada4cda508b7bf04d7450246f8ee5fbdfedae4c27d49eef42e\",\"git_blob\":\"c399f96cb8007aee9752285bcbd0697fcc5655d0\"},\"physical\":{\"bytes\":1099261,\"sha256\":\"9ba7b4217df98b05ce65a569ed931ca5d2e052af5cc68a51460a9d0a8fe37e53\",\"git_blob\":\"488f728554720f5afba657f8f2971dd8752d2ca8\"}}")
SAFE_COPY_VALIDATED = False
ZERO_ENTRY_POLICY_PIN = json.loads("{\"bytes\":91125,\"sha256\":\"d6cd8d642f569bf108280ba748f5ab202d82515e15231b95e7884598c381dfe1\",\"git_blob\":\"578963c9f260ad28c4ee9e72454efb728b37a827\"}")
H10_UTF8_CACHE = {}
COMPILED_PROVIDER_SPECS = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1] + CURRENT17_COPIED_PROVIDERS[1:] + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC] + [SAFE_PROVIDER_SPEC]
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
IMPORTED_CONTRACT_ASSERTION = ""
CONTINUED_SOURCES = ("b832173d2245d747840f2706c2589c1295170d18",)
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
CONTINUATION_ENTRY_PREFIX = CONTINUATION_PREFIX
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_CONTROLLER_BYTES = None
ZERO_ENTRY_POLICY = json.loads("{\"schema\":\"P196_GAP_BAD_ATTACHMENT_CURRENT24_ZERO_ENTRY_POLICY_V1\",\"status\":\"PREPARED_FIRST_CONTINUATION_DISTINCT_ROOT_REVIEW_REQUIRED\",\"original_run_id\":\"53272308018\",\"original_job_id\":164975615276,\"original_head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"original_workflow_id\":477595565,\"original_workflow_path\":\".github/workflows/original196-history-obstructions-four-source-current23-artifact-only.yml\",\"original_job_name\":\"Original196 four history sources current23 artifact-only\",\"original_owner_anchor\":8297535583,\"original_claim_marker\":\"ORIGINAL196_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_HOSTED_RESERVED\",\"original_binding_schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"current_binding_schema\":\"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1\",\"current_admission_schema\":\"FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1\",\"continuation_entry_schema\":\"FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1\",\"continuation_receipt_schema\":\"FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1\",\"maximum_continuation_claims_per_source\":1,\"maximum_total_compiler_entries_per_source\":1,\"recursive_continuation\":false,\"old_run_retry\":false,\"old_global_file_overwrites\":false,\"global_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries\",\"continuation_entry_prefix\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations\",\"per_native_guard_metadata_seconds\":60,\"original_probe_artifact\":18455755424,\"original_context_artifact\":18455342986,\"original_admission_accepted\":true,\"original_admission_failure\":null,\"original_admission_schema\":\"FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1\",\"original_admission_begin\":\"<!-- FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1 -->\",\"original_admission_end\":\"<!-- /FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1 -->\",\"pins\":{\"original_controller\":{\"bytes\":640590,\"sha256\":\"666f7ca9ea027de6323dc80b4e0f5229c1c1e2251530096d0071a66af969e75c\",\"git_blob\":\"734938219c1d96ce1403bb09c28edca1ec1dd1a9\"},\"original_manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"original_source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"original_provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"terminal_summary\":{\"bytes\":66280,\"sha256\":\"fff87c0c55175dda790b1c899519cfea8c69db1fe8391f7e78e023c18efecf74\",\"git_blob\":\"3ed7f87ab0de2e1e012a9da7282c784b15a4bd28\"},\"adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"terminal_metadata\":{\"bytes\":50500,\"sha256\":\"2ebab78bcb0881d879d2a5d83da1fd9cc822c4ab5b947b142fa2472724d6065c\",\"git_blob\":\"37042ffbcd81bfb0fd2db6b41a7c1fcb20fce9d6\"},\"original_actual_authority\":{\"bytes\":3722947,\"sha256\":\"0bb161e11c87c1bf6bf9849616a86dca33388d61361d184c958a58db9b10c055\",\"git_blob\":\"f58cabb6e73bc43119690e591d42f4edea71035e\"},\"original_gap_receipt\":{\"bytes\":28254,\"sha256\":\"59313c45a8f4880424a4de3e2ef450b67b371b6430162e6e4b6c5183c772d1e6\",\"git_blob\":\"dfae17557d0aec1fad3bf9380a81a524703ac94e\"},\"original_parent_receipt\":{\"bytes\":88705,\"sha256\":\"8fe6646e622651c36b61611ba808c0a78ed91695957f41733db2d72faf551735\",\"git_blob\":\"006636b8977e727d828479455bf16692eb250c9d\"},\"original_safe_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"original_creation_custody_4\":{\"bytes\":97947,\"sha256\":\"d95b20e88df736f7abe47c2f79febb7da8d2cf26b2c65aed4ed283bcb6578533\",\"git_blob\":\"c8d43a873ad5cd9ff1fd6a234d5a9df61a7ec8e1\"},\"original_binding_4\":{\"bytes\":12163,\"sha256\":\"d0796b4862abeaa0fdc036f19b56998971beeba76f1c9fd41d9b55a4d1832eed\",\"git_blob\":\"8f2126c13260bf7af63c50f051214b3d02222e25\"},\"original_raw_admission\":{\"bytes\":3773,\"sha256\":\"afa4b8e843994ee6c42ce316b31164c0e7ea1be7aea0f808f5604a3717ada176\",\"git_blob\":\"9c376ae8b29001b2fb3c7e23be879eba27e7db5c\"},\"original_admission_parsed\":{\"bytes\":3635,\"sha256\":\"5d42e8ea33cde66832c70f263e396f4aea05d64edb4a80b2905f03d82d2b68eb\",\"git_blob\":\"772b9e1f8d1c3002478fdc17a4e357e2dd2378f0\"},\"parent_repair_delta\":{\"bytes\":7346,\"sha256\":\"9ff4ca673772748f8a65424d9cffbc322f94728575acb3b5f453b86bd34c1c0e\",\"git_blob\":\"239e8ce2ef36b242075d8abc77d21ce49c1d4501\"},\"gap_repair_delta\":{\"bytes\":2141,\"sha256\":\"81a721c771e7bbc15defbefc71ddb8ce968480fc1fba6a72a1889a764ccc8c57\",\"git_blob\":\"e872723728424beb26ae88a46d04f1f64ad0b70e\"},\"parent_repair_peer\":{\"bytes\":4340,\"sha256\":\"573ff0df9963a2c829b1a5e3c30ceb187f46e9d6944f4e9f3948fc16a9e348c9\",\"git_blob\":\"ed1667a47a5cbf599426508e7462c4c957e10a3e\"},\"gap_repair_peer\":{\"bytes\":4772,\"sha256\":\"88cfa73c7cf434f6444f25363836f7c9674d9b934529cf8fc7b83c7d1465b338\",\"git_blob\":\"e18726dd68f1c672461d3cba1bea63aa1e42322f\"}},\"original_entry_invariant_functions\":{\"main\":{\"identity\":{\"bytes\":3720,\"sha256\":\"90c4866c664512bb2aaa69a803c4eb223789ebbdee54b586fe6f055ccf0f8727\",\"git_blob\":\"865cf065be0d187bb792315bb402063229e25137\"},\"text\":\"def main():\\n    global CONTROL_STAGE\\n    signal.signal(signal.SIGTERM, request_stop)\\n    signal.signal(signal.SIGINT, request_stop)\\n    final_carrier = None\\n    try:\\n        CONTROL_STAGE = \\\"READ_ONLY_PREFLIGHT\\\"\\n        preflight()\\n        CONTROL_STAGE = \\\"PINNED_RUNTIME_AND_OFFICIAL_CHECKER_SETUP\\\"\\n        lean, checker, env = setup_runtime()\\n        CONTROL_STAGE = \\\"OFFICIAL_ARTIFACT_RUNTIME_SETUP\\\"\\n        setup_uploader()\\n        CONTROL_STAGE = \\\"NONPROJECT_PRIVATE_AUDIT_PROBE\\\"\\n        audit_bridge_probe(lean, env)\\n        CONTROL_STAGE = \\\"EXACT_TWENTY_THREE_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION\\\"\\n        hydrate_providers()\\n        CONTROL_STAGE = \\\"INITIAL_CONTEXT_METADATA_ARTIFACT\\\"\\n        preserve_initial_context()\\n        CONTROL_STAGE = \\\"WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS\\\"\\n        await_root_bindings()\\n        CONTROL_STAGE = \\\"ORIGINAL_FOUR_FRESH_HISTORY_OBSTRUCTION_CHECKS\\\"\\n        SUMMARY[\\\"status\\\"] = \\\"RUNNING_NEW_TOPOLOGICAL_SOURCES\\\"\\n        run_cohort(lean, checker, env)\\n    except Exception as exc:\\n        if ACTIVE_PROCESS is not None:\\n            request_stop(signal.SIGTERM, None)\\n            try:\\n                ACTIVE_PROCESS.wait(timeout=30)\\n            except subprocess.TimeoutExpired:\\n                pass\\n        SUMMARY[\\\"status\\\"] = \\\"INCOMPLETE\\\"\\n        SUMMARY[\\\"exception\\\"] = public_exception(exc)\\n        SUMMARY[\\\"exception_stage\\\"] = CONTROL_STAGE\\n        print(\\\"FFBA_CONTROLLER_EXCEPTION \\\" + json.dumps({\\n            \\\"stage\\\": CONTROL_STAGE, \\\"exception\\\": SUMMARY[\\\"exception\\\"]}), flush=True)\\n        try:\\n            collect_incomplete_target(exc)\\n        except Exception as collection_error:\\n            SUMMARY[\\\"collection_error\\\"] = public_exception(collection_error)\\n        finish_unentered(\\\"UNENTERED_INFRASTRUCTURE_STOP\\\")\\n    finally:\\n        CONTROL_STAGE = \\\"FINAL_ORIGINAL_EVIDENCE\\\"\\n        write_json(\\\"summary.json\\\", current_summary())\\n        public_frame(\\\"cohort/summary-before-final-artifact.json\\\", (EVIDENCE / \\\"summary.json\\\").read_bytes())\\n        if UPLOADER is not None and NETWORK_BLOCKED is None:\\n            try:\\n                final_carrier = final_evidence_artifact()\\n            except Exception as preservation_error:\\n                SUMMARY[\\\"final_preservation_error\\\"] = public_exception(preservation_error)\\n                print(\\\"FFBA_FINAL_PRESERVATION_ERROR \\\" + json.dumps(\\n                    SUMMARY[\\\"final_preservation_error\\\"]), flush=True)\\n                write_json(\\\"final_preservation_error.json\\\", SUMMARY[\\\"final_preservation_error\\\"])\\n        elif NETWORK_BLOCKED is not None:\\n            SUMMARY[\\\"final_transport_status\\\"] = \\\"STOPPED_AFTER_OBSERVED_DENIAL_NO_RETRY\\\"\\n        else:\\n            SUMMARY[\\\"final_transport_status\\\"] = \\\"OFFICIAL_UPLOADER_NOT_INITIALIZED\\\"\\n        write_json(\\\"summary.json\\\", current_summary())\\n        public_frame(\\\"cohort/final-summary.json\\\", (EVIDENCE / \\\"summary.json\\\").read_bytes())\\n    print(\\\"FFBA_ORIGINAL_COHORT_OUTCOME \\\" + json.dumps({\\n        \\\"status\\\": SUMMARY[\\\"status\\\"], \\\"selected_sources\\\": list(TARGET_SOURCES),\\n        \\\"fully_checked_passes\\\": sum(r.get(\\\"verification_status\\\") == PASS for r in OUTCOMES.values()),\\n        \\\"artifact_verified_passes\\\": sum(r[\\\"status\\\"] == PASS for r in OUTCOMES.values()),\\n        \\\"unentered\\\": sum(r[\\\"status\\\"].startswith(\\\"UNENTERED\\\") for r in OUTCOMES.values()),\\n        \\\"rest_requests\\\": API_REQUESTS, \\\"repository_api_mutations\\\": 0,\\n        \\\"artifacts\\\": len(ARTIFACT_HISTORY), \\\"final_carrier\\\": final_carrier,\\n        \\\"prior_sources_excluded_from_this_cohort\\\": list(EXCLUDED_PRIOR_SOURCES),\\n        \\\"p196_impossibility_claims\\\": 0}), flush=True)\\n    return 0 if SUMMARY[\\\"status\\\"] == \\\"PASS\\\" and final_carrier is not None else 1\\n\\n\\nif __name__ == \\\"__main__\\\":\\n    sys.exit(main())\\n\"},\"run_cohort\":{\"identity\":{\"bytes\":797,\"sha256\":\"1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866\",\"git_blob\":\"2015e9d3f24a379edb6ccc87081b0f9ec7931538\"},\"text\":\"def run_cohort(lean, checker, env):\\n    for index, target in enumerate(TARGETS, 1):\\n        if STOP_SIGNAL is not None:\\n            finish_unentered(\\\"UNENTERED_CANCELED\\\")\\n            break\\n        if time.time() >= ENTRY_CUTOFF or API_REQUESTS + 150 > 750:\\n            finish_unentered(\\\"UNENTERED_TIME_OR_TRANSPORT_BUDGET\\\")\\n            break\\n        blockers = [i for i in target[\\\"imports\\\"] if i.startswith(\\\"P196.\\\") and i not in PROVIDER_PINS]\\n        if blockers:\\n            record_unentered(index, target, \\\"UNENTERED_BLOCKED\\\", blockers)\\n            continue\\n        check_target(index, target, lean, checker, env)\\n    statuses = [OUTCOMES[t[\\\"module\\\"]][\\\"status\\\"] for t in TARGETS]\\n    SUMMARY[\\\"status\\\"] = \\\"PASS\\\" if all(s == PASS for s in statuses) else \\\"COMPLETE_WITH_REJECTIONS_OR_UNENTERED\\\"\\n\\n\\n\"},\"check_target\":{\"identity\":{\"bytes\":9204,\"sha256\":\"27ecaa612d8f4c201676b02c45980ffe2df510ae47fdab151a89249f29107c5f\",\"git_blob\":\"cef67a7f6fd55df2ce4f1e4aba487936ec7ff1ca\"},\"text\":\"def check_target(index, target, lean, checker, env):\\n    global CURRENT_RECORD, CURRENT_INDEX\\n    name = \\\"target\\\" + str(index).zfill(3)\\n    sp, op = module_path(target[\\\"module\\\"], \\\".lean\\\"), module_path(target[\\\"module\\\"], \\\".olean\\\")\\n    if sp.exists() or op.exists():\\n        raise RuntimeError(\\\"Target destination already exists\\\")\\n    assert_provider_integrity()\\n    live_claim()\\n    record = {\\\"schema\\\": (ZERO_ENTRY_POLICY[\\\"continuation_receipt_schema\\\"] if target[\\\"source\\\"][\\\"git_blob\\\"] in CONTINUED_SOURCES\\n                         else \\\"FFBA_ROOT361_ORIGINAL_TARGET_V1\\\"), \\\"module\\\": target[\\\"module\\\"],\\n              \\\"source\\\": target[\\\"source\\\"], \\\"exact_source_utf8\\\": target[\\\"source_utf8\\\"],\\n              \\\"verification_scope\\\": target[\\\"verification_scope\\\"], \\\"proof_claim\\\": target[\\\"proof_claim\\\"],\\n              \\\"expected_public_theorem_audits\\\": len(target[\\\"audits\\\"]),\\n              \\\"expected_imported_axiom_reports\\\": len(target[\\\"imported_audits\\\"]),\\n              \\\"expected_existing_api_type_checks\\\": target[\\\"imported_type_check_names\\\"],\\n              \\\"canonical_new_mathematics_credit\\\": 0,\\n              \\\"source_catalog\\\": M[\\\"source_catalog\\\"], \\\"source_catalog_index\\\": index - 1,\\n              \\\"input_manifest\\\": ident(MANIFEST_PATH.read_bytes()), \\\"source_commit\\\": HEAD,\\n              \\\"original_catalog_sequence\\\": target[\\\"original_catalog_sequence\\\"],\\n              \\\"runtime_integrity_before\\\": assert_runtime_integrity(),\\n              \\\"record_path\\\": \\\"targets/\\\" + name + \\\".json\\\", \\\"imports\\\": target[\\\"imports\\\"],\\n              \\\"status\\\": \\\"UNENTERED\\\", \\\"stages\\\": {}, \\\"invocations\\\": 0,\\n              \\\"accepted_provider_compiles\\\": 0, \\\"accepted_provider_replays\\\": 0}\\n    CURRENT_RECORD, CURRENT_INDEX = record, index\\n    OUTCOMES[target[\\\"module\\\"]] = record\\n\\n\\n    sp.parent.mkdir(parents=True, exist_ok=True)\\n    sp.write_bytes(SOURCE_BYTES[target[\\\"module\\\"]])\\n    record[\\\"source_entry_claim_created\\\"] = False\\n    continued = target[\\\"source\\\"][\\\"git_blob\\\"] in CONTINUED_SOURCES\\n    record[\\\"entry_kind\\\"] = target[\\\"entry_kind\\\"]\\n    record[\\\"root_original_binding_exists\\\"] = (target[\\\"source\\\"][\\\"git_blob\\\"] in ZERO_ENTRY_AUTHORITIES\\n                                               if continued else target[\\\"source\\\"][\\\"git_blob\\\"] in ROOT_BINDINGS)\\n    record[\\\"root_current_binding_exists\\\"] = target[\\\"source\\\"][\\\"git_blob\\\"] in ROOT_BINDINGS\\n    if continued:\\n        record[\\\"intended_continuation_file\\\"] = current_entry_path(target)\\n        record[\\\"original_zero_entry_adoption\\\"] = ZERO_ENTRY_POLICY[\\\"pins\\\"][\\\"adoption\\\"]\\n        record[\\\"original_run_id\\\"] = ZERO_ENTRY_POLICY[\\\"original_run_id\\\"]\\n        record[\\\"original_run_source_native_entries\\\"] = 0\\n        record[\\\"maximum_total_selected_source_native_entries\\\"] = 1\\n        record[\\\"recursive_continuation\\\"] = False\\n    record[\\\"intended_source_entry_file\\\"] = GLOBAL_ENTRY_PREFIX + \\\"/\\\" + target[\\\"source\\\"][\\\"git_blob\\\"] + \\\".json\\\"\\n    record[\\\"original_entry\\\"] = reserve_original(target)\\n    record[\\\"source_entry_claim_created\\\"] = True\\n    record[\\\"source_entry_claim_created_by_runner\\\"] = False\\n    record[\\\"source_entry_claim_creation_authority\\\"] = (\\\"ROOT_CONTINUATION_CREATE_FILE_RESPONSE_PRESERVING_ORIGINAL_ZERO_ENTRY_AUTHORITY\\\"\\n                                                        if continued else \\\"ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT\\\")\\n    record[\\\"root_original_binding_validated\\\"] = True\\n    record[\\\"local_exclusive_intent_created\\\"] = True\\n    record[\\\"status\\\"] = (\\\"FIRST_NATIVE_ENTRY_CONTINUATION_CLAIMED_RESULT_UNCOLLECTED\\\"\\n                        if continued else \\\"ORIGINAL_ENTRY_CLAIMED_RESULT_UNCOLLECTED\\\")\\n    write_json(name + \\\".json\\\", record)\\n    revalidate_continuation_before_process(target, record, name + \\\"-compile\\\", \\\"compile\\\")\\n    result = run_process(name + \\\"-compile\\\", [lean, \\\"-j1\\\", \\\"-o\\\", op, sp.relative_to(CONTEXT)], CONTEXT, env)\\n    record[\\\"invocations\\\"] = 1\\n    record[\\\"stages\\\"][\\\"compile\\\"] = result\\n    record[\\\"inline_axiom_audit\\\"] = audit_output(result, target[\\\"audits\\\"])\\n    record[\\\"source_after\\\"] = file_identity(sp)\\n    emitted = capture_emitted_object(record, op, \\\"compile\\\")\\n    if emitted is not None:\\n        record[\\\"object\\\"] = emitted[\\\"identity\\\"]\\n    clean_source = record[\\\"source_after\\\"] == target[\\\"source\\\"]\\n    compile_ok = (result[\\\"exit_code\\\"] == 0 and not result[\\\"wall_timeout\\\"] and clean_source\\n                  and emitted is not None and record[\\\"inline_axiom_audit\\\"][\\\"passed\\\"])\\n    record[\\\"status\\\"] = \\\"COMPILE_COLLECTED_AWAITING_CHECKS\\\" if compile_ok else \\\"COMPILE_OR_INLINE_AUDIT_REJECTED\\\"\\n    if not compile_ok:\\n        op.unlink(missing_ok=True)\\n    capture_path = Path(emitted[\\\"path\\\"]) if emitted else ROOT / \\\"no-emitted-object\\\"\\n    record[\\\"compile_carrier\\\"] = preserve_compile_stage(index, record, sp, capture_path)\\n    record[\\\"compile_preserved_before_checker\\\"] = True\\n    write_json(name + \\\".json\\\", record)\\n    if compile_ok and STOP_SIGNAL is None:\\n        revalidate_continuation_before_process(target, record, name + \\\"-official-checker\\\", \\\"official_checker\\\")\\n        kr = run_process(name + \\\"-official-checker\\\", [checker, \\\"-v\\\", target[\\\"module\\\"]], CONTEXT, env)\\n        record[\\\"stages\\\"][\\\"official_checker\\\"] = kr\\n        after_checker = capture_emitted_object(record, op, \\\"after-checker\\\")\\n        object_same = after_checker is not None and after_checker[\\\"identity\\\"] == record[\\\"object\\\"]\\n        record[\\\"status\\\"] = \\\"OFFICIAL_CHECKER_REJECTED\\\"\\n        checker_ok = (kr[\\\"exit_code\\\"] == 0 and not kr[\\\"wall_timeout\\\"] and object_same\\n                      and (\\\"replaying \\\" + target[\\\"module\\\"]) in kr[\\\"stdout\\\"])\\n\\n\\n        if checker_ok and STOP_SIGNAL is None:\\n            audit_text = build_imported_audit(target)\\n            audit_path = ROOT / (\\\"Audit\\\" + str(index) + \\\".lean\\\")\\n            audit_path.write_text(audit_text)\\n            record[\\\"imported_audit_path\\\"] = str(audit_path)\\n            record[\\\"imported_audit_source_utf8\\\"] = audit_text\\n            revalidate_continuation_before_process(target, record, name + \\\"-imported-audit\\\", \\\"imported_audit\\\")\\n            ar = run_process(name + \\\"-imported-audit\\\", [lean, \\\"-j1\\\", audit_path], CONTEXT, env)\\n            record[\\\"stages\\\"][\\\"imported_axiom_audit\\\"] = ar\\n            record[\\\"imported_axiom_audit\\\"] = audit_output(ar, target[\\\"imported_audits\\\"])\\n            record[\\\"imported_api_type_checks\\\"] = {\\n                \\\"names\\\": target[\\\"imported_type_check_names\\\"],\\n                \\\"command_template\\\": \\\"LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS\\\",\\n                \\\"passed\\\": ar[\\\"exit_code\\\"] == 0 and not ar[\\\"wall_timeout\\\"],\\n                \\\"source\\\": ident(audit_text.encode())}\\n            after_audit = capture_emitted_object(record, op, \\\"after-imported-audit\\\")\\n            same = after_audit is not None and after_audit[\\\"identity\\\"] == record[\\\"object\\\"]\\n            record[\\\"status\\\"] = PASS if same and record[\\\"imported_axiom_audit\\\"][\\\"passed\\\"] else \\\"IMPORTED_AXIOM_AUDIT_REJECTED\\\"\\n    if STOP_SIGNAL is not None and record[\\\"status\\\"] != PASS:\\n        record[\\\"status\\\"] = \\\"INTERRUPTED_AFTER_ORIGINAL_ENTRY\\\"\\n    if file_identity(sp) != target[\\\"source\\\"]:\\n        record[\\\"status\\\"] = \\\"SOURCE_IDENTITY_CHANGED_REJECTED\\\"\\n    assert_provider_integrity()\\n    record[\\\"provider_source_objects_unchanged\\\"] = True\\n    record[\\\"runtime_integrity_after\\\"] = assert_runtime_integrity()\\n    record[\\\"verification_status\\\"] = record[\\\"status\\\"]\\n    if record[\\\"status\\\"] != PASS:\\n        op.unlink(missing_ok=True)\\n    record[\\\"final_carrier\\\"] = preserve_final_stage(index, record)\\n    record[\\\"transport_status\\\"] = \\\"ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED\\\"\\n    if record[\\\"status\\\"] == PASS:\\n        PROVIDER_PINS[target[\\\"module\\\"]] = {\\n            \\\"source\\\": target[\\\"source\\\"], \\\"object\\\": record[\\\"object\\\"], \\\"imports\\\": target[\\\"imports\\\"],\\n            \\\"origin\\\": {\\\"kind\\\": \\\"PRIOR_FULLY_CHECKED_PASS_THIS_COHORT\\\",\\n                       \\\"verification_scope\\\": target[\\\"verification_scope\\\"],\\n                       \\\"source_inline_audits\\\": len(target[\\\"audits\\\"]),\\n                       \\\"imported_api_type_checks\\\": target[\\\"imported_type_check_names\\\"],\\n                       \\\"canonical_new_mathematics_credit\\\": 0,\\n                       \\\"root_binding_commit\\\": record[\\\"original_entry\\\"][\\\"commit\\\"],\\n                       \\\"compile_carrier\\\": record[\\\"compile_carrier\\\"][\\\"artifact_id\\\"],\\n                       \\\"final_carrier\\\": record[\\\"final_carrier\\\"][\\\"artifact_id\\\"]}}\\n        if continued:\\n            PROVIDER_PINS[target[\\\"module\\\"]][\\\"origin\\\"].update({\\n                \\\"entry_schema\\\": ZERO_ENTRY_POLICY[\\\"continuation_entry_schema\\\"],\\n                \\\"original_binding_commit\\\": record[\\\"original_entry\\\"][\\\"original_run_authority\\\"][\\\"original_binding_commit\\\"],\\n                \\\"original_zero_entry_adoption\\\": ZERO_ENTRY_POLICY[\\\"pins\\\"][\\\"adoption\\\"]})\\n    write_json(name + \\\".json\\\", record)\\n    emit_target_evidence(name + \\\"-complete\\\", record)\\n    print(\\\"FFBA_ORIGINAL_TARGET_OUTCOME \\\" + json.dumps({\\n        \\\"run_id\\\": RUN, \\\"module\\\": target[\\\"module\\\"], \\\"source\\\": target[\\\"source\\\"],\\n        \\\"verification_status\\\": record[\\\"verification_status\\\"], \\\"transport_status\\\": record[\\\"transport_status\\\"],\\n        \\\"invocations\\\": record[\\\"invocations\\\"], \\\"object\\\": record.get(\\\"object\\\"),\\n        \\\"compile_artifact\\\": record[\\\"compile_carrier\\\"], \\\"result_artifact\\\": record[\\\"final_carrier\\\"]}), flush=True)\\n    CURRENT_RECORD = None\\n    CURRENT_INDEX = None\\n\\n\\n\"},\"reserve_original\":{\"identity\":{\"bytes\":1714,\"sha256\":\"c876ef279f5a8df71650acf7032cd2b56735be65243a864326ae251519ee283a\",\"git_blob\":\"09dc1781b477e9ce743e9d41c3e3f4304907f40d\"},\"text\":\"def reserve_original(target):\\n    require_entry_budget()\\n    source = target[\\\"source\\\"][\\\"git_blob\\\"]\\n    if source not in ROOT_BINDINGS or source in EXCLUDED_PRIOR_SOURCES:\\n        raise RuntimeError(\\\"No exact current Root first-entry binding exists\\\")\\n    original = read_original_zero_entry_authority(target) if source in CONTINUED_SOURCES else None\\n    binding = read_root_binding(target)\\n    resolved = resolve_direct_dependencies(target)\\n    if original is not None:\\n        if (binding[\\\"original_run_authority\\\"] != original\\n                or binding[\\\"binding\\\"][\\\"direct_project_dependency_plan\\\"] != original[\\\"current_dependency_plan\\\"]):\\n            raise RuntimeError(\\\"Current continuation does not preserve the exact original authority and reviewed dependency overlay\\\")\\n    require_entry_budget()\\n    path = EVIDENCE / \\\"local_source_entries\\\" / (source + \\\".json\\\")\\n    path.parent.mkdir(parents=True, exist_ok=True)\\n    entry = {**binding, \\\"local_status\\\": \\\"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN\\\",\\n             \\\"source_invocations\\\": 0, \\\"repository_write_by_runner\\\": False,\\n             \\\"resolved_project_providers_before_entry\\\": resolved,\\n             \\\"once_only_claim_remains_held_on_any_failure\\\": True}\\n    if original is not None:\\n        entry.update(schema=ZERO_ENTRY_POLICY[\\\"continuation_entry_schema\\\"], readback_schema=binding[\\\"schema\\\"],\\n                     original_run_source_invocations=0, maximum_total_selected_source_native_entries=1,\\n                     recursive_continuation=False)\\n    with path.open(\\\"xb\\\") as stream:\\n        stream.write((json.dumps(entry, ensure_ascii=False, indent=2) + \\\"\\\\n\\\").encode())\\n    public_frame(\\\"source-entry/\\\" + source + \\\".json\\\", path.read_bytes())\\n    return entry\\n\\n\\n\"},\"record_unentered\":{\"identity\":{\"bytes\":1323,\"sha256\":\"3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948\",\"git_blob\":\"dbcba05f4ca36efc9955988a46ad30e3947e9929\"},\"text\":\"def record_unentered(index, target, status, blockers=()):\\n    module = target[\\\"module\\\"]\\n    source = target.get(\\\"source\\\", target[\\\"source_identity\\\"])\\n    roots = set()\\n    for name in blockers:\\n        prior = OUTCOMES.get(name, {})\\n        roots.update(prior.get(\\\"blocking_roots\\\") or [name])\\n    record = {\\\"module\\\": module, \\\"source\\\": source, \\\"status\\\": status, \\\"invocations\\\": 0,\\n              \\\"verification_scope\\\": target[\\\"verification_scope\\\"], \\\"proof_claim\\\": target[\\\"proof_claim\\\"],\\n              \\\"expected_public_theorem_audits\\\": target[\\\"expected_audit_count\\\"],\\n              \\\"expected_imported_axiom_reports\\\": target[\\\"expected_imported_audit_count\\\"],\\n              \\\"expected_existing_api_type_checks\\\": target[\\\"imported_type_check_names\\\"],\\n              \\\"canonical_new_mathematics_credit\\\": 0,\\n              \\\"source_entry_claim_created\\\": False,\\n              \\\"root_original_binding_exists\\\": source[\\\"git_blob\\\"] in ROOT_BINDINGS,\\n              \\\"root_binding_disposition\\\": \\\"HELD_ONCE_BOUND_NO_REENTRY\\\" if source[\\\"git_blob\\\"] in ROOT_BINDINGS else \\\"NOT_OBSERVED\\\",\\n              \\\"blocked_by\\\": list(blockers),\\n              \\\"blocking_roots\\\": sorted(roots),\\n              \\\"record_path\\\": \\\"targets/target\\\" + str(index).zfill(3) + \\\".json\\\"}\\n    OUTCOMES[module] = record\\n    write_json(record[\\\"record_path\\\"], record)\\n    return record\\n\\n\"},\"finish_unentered\":{\"identity\":{\"bytes\":434,\"sha256\":\"c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b\",\"git_blob\":\"38b5e14681b1760926633283d3ded66beb532ca1\"},\"text\":\"def finish_unentered(reason):\\n    records = []\\n    for index, target in enumerate(TARGETS, 1):\\n        if target[\\\"module\\\"] in OUTCOMES:\\n            continue\\n        blockers = [i for i in target[\\\"imports\\\"]\\n                    if i.startswith(\\\"P196.\\\") and i not in PROVIDER_PINS]\\n        status = \\\"UNENTERED_BLOCKED\\\" if blockers else reason\\n        records.append(record_unentered(index, target, status, blockers))\\n    return records\\n\\n\"},\"await_root_bindings\":{\"identity\":{\"bytes\":1858,\"sha256\":\"5ff23a5cb54c15eec688c910b858e1dedf52361442ec20f856860758a25f2d50\",\"git_blob\":\"12579aa78bedf7b0759b5c52ddd316203d57b3f9\"},\"text\":\"def await_root_bindings():\\n    global HTTP_METADATA_DEADLINE\\n    if SUMMARY.get(\\\"audit_probe\\\", {}).get(\\\"status\\\") != \\\"PROBE_PASS_NO_P196_CREDIT\\\":\\n        raise RuntimeError(\\\"Root source-binding wait requires a validated nonproject probe\\\")\\n    if len(INITIAL_PROVIDER_MODULES) != 23:\\n        raise RuntimeError(\\\"Root source-binding wait requires the exact copied context\\\")\\n    deadline = min(time.monotonic() + 600,\\n                   time.monotonic() + max(0, ENTRY_CUTOFF - time.time()))\\n    requests = {t[\\\"source\\\"][\\\"git_blob\\\"]: root_binding_expected(t) for t in TARGETS}\\n    write_json(\\\"root_reservation_requests.json\\\", requests)\\n    print(\\\"FFBA_ROOT_RESERVATION_REQUESTS \\\" + json.dumps(requests, sort_keys=True), flush=True)\\n    HTTP_METADATA_DEADLINE = deadline\\n    try:\\n        for poll in range(20):\\n            require_entry_budget()\\n            live_claim()\\n            for target in TARGETS:\\n                source = target[\\\"source\\\"][\\\"git_blob\\\"]\\n                if source in ROOT_BINDINGS:\\n                    continue\\n                result = read_root_binding(target, allow_absent=True)\\n                if result is not None:\\n                    ROOT_BINDINGS[source] = result\\n            if len(ROOT_BINDINGS) == len(TARGETS):\\n                print(\\\"FFBA_ROOT_BINDINGS_VALIDATED \\\" + json.dumps({\\n                    \\\"run_id\\\": RUN, \\\"attempt\\\": 1, \\\"head\\\": HEAD,\\n                    \\\"source_commits\\\": {key: value[\\\"commit\\\"] for key, value in ROOT_BINDINGS.items()}}), flush=True)\\n                return\\n            remaining = deadline - time.monotonic()\\n            if poll == 19 or remaining <= 15:\\n                break\\n            time.sleep(min(15, remaining))\\n    finally:\\n        HTTP_METADATA_DEADLINE = None\\n    raise EntryBudgetReached(\\\"No project process: exact Root original-run source bindings were not available within the finite wait\\\")\\n\\n\"}},\"source_contracts\":[{\"source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\",\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe\",\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad\"],\"imported_type_names\":[\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe\",\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad\"],\"imported_type_driver\":{\"bytes\":1879,\"sha256\":\"0f09ba08bdcd8ea2e98e38075a2fb4fb7925d769779b777ace1160437a28a8ea\",\"git_blob\":\"ddc21d18e27adee0769fec3fae0db8f00c07bf91\"},\"original_target_index\":4,\"current_target_index\":3,\"original_status\":\"UNENTERED_BLOCKED\",\"original_native_entries\":0,\"original_entry\":null,\"original_global_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/b832173d2245d747840f2706c2589c1295170d18.json\",\"current_continuation_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/b832173d2245d747840f2706c2589c1295170d18.json\",\"original_binding_identity\":{\"bytes\":12163,\"sha256\":\"d0796b4862abeaa0fdc036f19b56998971beeba76f1c9fd41d9b55a4d1832eed\",\"git_blob\":\"8f2126c13260bf7af63c50f051214b3d02222e25\"},\"original_binding_commit\":\"b96cd8b5e09d62aad31c81ea3c72f84ced79b0a1\",\"original_summary_record\":{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\",\"source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"status\":\"UNENTERED_BLOCKED\",\"verification_status\":null,\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"The fixed singleton full-signature class cannot be a first Bad coefficient word of the literal196 orbit at clock k >= 10. The same actual last five predecessor words and their mod11 qualification are retained; no all-class safety claim.\",\"expected_public_theorem_audits\":2,\"expected_imported_axiom_reports\":2,\"expected_existing_api_type_checks\":[],\"invocations\":0,\"record_path\":\"targets/target004.json\",\"blocked_by\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton\"],\"original_entry\":null},\"Root_adoption_outcome\":{\"index\":4,\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\",\"source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry\":null,\"global_binding\":{\"bytes\":12163,\"sha256\":\"d0796b4862abeaa0fdc036f19b56998971beeba76f1c9fd41d9b55a4d1832eed\",\"git_blob\":\"8f2126c13260bf7af63c50f051214b3d02222e25\"},\"global_binding_commit\":\"b96cd8b5e09d62aad31c81ea3c72f84ced79b0a1\",\"global_binding_custody\":{\"bytes\":97947,\"sha256\":\"d95b20e88df736f7abe47c2f79febb7da8d2cf26b2c65aed4ed283bcb6578533\",\"git_blob\":\"c8d43a873ad5cd9ff1fd6a234d5a9df61a7ec8e1\"},\"first_entry_continuation\":\"NOT_YET_AUTHORIZED_REQUIRES_NEW_REVIEWED_CONTROL\"},\"original_dependency_plan\":[{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"target_index\":3,\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"},{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":56965,\"sha256\":\"06a5e62f18d964f07f02b7d42ba02688274da11cf624195900ba5cb2510fa5d0\",\"git_blob\":\"8cc71805ad7009bd698a8f78d9960bd8eceff325\"},\"target_index\":2,\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"current_dependency_plan\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"object\":{\"bytes\":795552,\"sha256\":\"4ab2115ab19d4adfd2d53984855fefb3746fa336d94fb97636869831706f300f\",\"git_blob\":\"b87b556f227d5a9213502209f94bcab5c0989b15\"}},{\"kind\":\"PLANNED_EARLIER_FRESH_TARGET\",\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"target_index\":2,\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"required_status\":\"REQUIRE_FULL_PASS\",\"object_resolution\":\"CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY\"}],\"original_blocked_by\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton\"],\"current_parent_is_continued\":false,\"copied_safe_parent\":{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"original_target_index\":3,\"original_receipt\":{\"bytes\":118338,\"sha256\":\"5cf22d408d899010a2321e08be2c3c8c06688261f31f9a4fbd9f07c6136af219\",\"git_blob\":\"9ff398c2b665b000d0969907168f45d5ab30a161\"},\"Root_adoption\":{\"bytes\":11805,\"sha256\":\"7ecf9a2ec7e2d48984eb740df6bfde4da9c2e5aa5493cda392e0e199032ccae2\",\"git_blob\":\"69c80399793194087257039d8ea6f1391e42446d\"},\"current_provider\":{\"bytes\":5145,\"sha256\":\"007dc30caac2d41121b71ca49d969b40c336764d0ade21f179bc5a544e85d6c6\",\"git_blob\":\"36bcf0382dc24d3cd3f948b65ee5ef776e72fdf6\"},\"status\":\"ORIGINAL_FULL_PASS_NOW_EXACT_PHYSICAL_COPY\"},\"ancestor_repair\":{\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"old_rejected_source\":{\"bytes\":56965,\"sha256\":\"06a5e62f18d964f07f02b7d42ba02688274da11cf624195900ba5cb2510fa5d0\",\"git_blob\":\"8cc71805ad7009bd698a8f78d9960bd8eceff325\"},\"original_failed_receipt\":{\"bytes\":88705,\"sha256\":\"8fe6646e622651c36b61611ba808c0a78ed91695957f41733db2d72faf551735\",\"git_blob\":\"006636b8977e727d828479455bf16692eb250c9d\"},\"delta\":{\"bytes\":7346,\"sha256\":\"9ff4ca673772748f8a65424d9cffbc322f94728575acb3b5f453b86bd34c1c0e\",\"git_blob\":\"239e8ce2ef36b242075d8abc77d21ce49c1d4501\"},\"repair_peer\":{\"bytes\":4340,\"sha256\":\"573ff0df9963a2c829b1a5e3c30ceb187f46e9d6944f4e9f3948fc16a9e348c9\",\"git_blob\":\"ed1667a47a5cbf599426508e7462c4c957e10a3e\"},\"original_driver\":{\"bytes\":3226,\"sha256\":\"9e6ca1567a0c1f0f196bb39e693c7e58e8363152fdf998daddac4b6bb8a4ba79\",\"git_blob\":\"f038589719a3200f075af8af645430e6aee77a97\"},\"current_driver\":{\"bytes\":3563,\"sha256\":\"ef295bcf0d410062c324effcf1e1936c291bd48e515dfd0a2cb4265d03bff8d8\",\"git_blob\":\"fdf87d62b0356d1ab865f1c2d24f847b5286cbbb\"},\"retained_original_public_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\"],\"added_public_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton\"],\"old_public_types_retained\":true,\"imports_retained\":true}}],\"current_source_catalog\":{\"bytes\":142039,\"sha256\":\"fb15147a42383f97c8333c56bbfa262c09af213305cba7aa91e3faf73de602ab\",\"git_blob\":\"73732765c2f26df1d3c19362dc1c4c5b4eb345df\"},\"current_copy_base\":{\"bytes\":1336017,\"sha256\":\"0b343e587e9ecf0d1e01d9e02ebb055eaeaeafbca1c16495f4a76fdbd7287cf9\",\"git_blob\":\"1396745ad15e58cefc98de2f6c03781c8828291d\"},\"current_context_count\":24,\"current_required_count\":24,\"current_unused_count\":0,\"current_donor_count\":0,\"current_same_run_edges\":[{\"consumer_index\":3,\"provider_index\":2,\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"required_status\":\"REQUIRE_FULL_PASS\"},{\"consumer_index\":4,\"provider_index\":2,\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":57447,\"sha256\":\"b62275674b41d0de9649d748e560e5d1c1f19d6f9d4ff3437fd3a1edc4b3ce88\",\"git_blob\":\"f66276ad5134aef8292251d85c426f079b8e161d\"},\"required_status\":\"REQUIRE_FULL_PASS\"}],\"continued_target_indices\":[3],\"fresh_target_indices\":[1,2,4],\"current_paths_absence\":\"NOT_CHECKED_OR_CLAIMED_BY_PREPARATION\",\"no_new_native_authority\":true,\"original_terminal_statuses\":[\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"UNENTERED_BLOCKED\"],\"original_original_source_outcomes\":[{\"module\":\"P196.OriginalCountObserver.FixedHistoryBackwardGap\",\"source\":{\"bytes\":3850,\"sha256\":\"6794eb223f7d326ef9860da3ea948c8e6268d6c02033532cfe331effcd3fd166\",\"git_blob\":\"8caeee1750a4a215143583713f785010618b5e02\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"invocations\":1,\"original_entry\":{\"commit\":\"e2a9dbc3a4c9ede5896b45044e2045eb6184b654\",\"binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/8caeee1750a4a215143583713f785010618b5e02.json\",\"binding_identity\":{\"bytes\":9914,\"sha256\":\"5c40d35a193ef53d8ea0e54fe75d3801959438daa33fe6aa782db2e6d2610252\",\"git_blob\":\"ff7293ef6090447ae2bc6f907a4e4e45b362660f\"},\"binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53272308018\",\"run_attempt\":1,\"head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"workflow_id\":477595565,\"workflow_path\":\".github/workflows/original196-history-obstructions-four-source-current23-artifact-only.yml\",\"job_id\":164975615276,\"job_name\":\"Original196 four history sources current23 artifact-only\",\"owner_anchor\":8297535583,\"claim_marker\":\"ORIGINAL196_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_HOSTED_RESERVED\",\"manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"controller\":{\"bytes\":640590,\"sha256\":\"666f7ca9ea027de6323dc80b4e0f5229c1c1e2251530096d0071a66af969e75c\",\"git_blob\":\"734938219c1d96ce1403bb09c28edca1ec1dd1a9\"},\"source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"module\":\"P196.OriginalCountObserver.FixedHistoryBackwardGap\",\"source\":{\"bytes\":3850,\"sha256\":\"6794eb223f7d326ef9860da3ea948c8e6268d6c02033532cfe331effcd3fd166\",\"git_blob\":\"8caeee1750a4a215143583713f785010618b5e02\"},\"ordered_audits\":[\"P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"For each fixed history depth, some word in the full history language lacks a same-depth predecessor under original stepWord. No literal196, paired-signature lifting, or safety conclusion is asserted.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18455755424,\"initial_context_artifact\":18455342986,\"direct_project_dependency_plan\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df\",\"f3a427d6ce67df47a97ba017262a57f2b4ae0703\",\"11f662e83c3c16df27b27e6f4b54f593f7ec8532\",\"e8a024aa48c4b31741c0ecfbd69d05a3580af427\",\"2d9ffa9ee27f4d9b3e86cbec3471f25ca21f672a\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/8caeee1750a4a215143583713f785010618b5e02.json\"},\"creation_authority\":{\"original_connector_record\":{\"source_git_blob\":\"8caeee1750a4a215143583713f785010618b5e02\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/8caeee1750a4a215143583713f785010618b5e02.json\",\"content_identity\":{\"bytes\":9914,\"sha256\":\"5c40d35a193ef53d8ea0e54fe75d3801959438daa33fe6aa782db2e6d2610252\",\"git_blob\":\"ff7293ef6090447ae2bc6f907a4e4e45b362660f\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"e2a9dbc3a4c9ede5896b45044e2045eb6184b654\"}},\"commit\":\"e2a9dbc3a4c9ede5896b45044e2045eb6184b654\",\"single_added_file_commit_verified\":true,\"creation_method_authority\":\"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE\",\"HTTP_status_not_exposed_by_connector\":true},\"created_by_this_controller\":false,\"readback_complete\":true,\"observed_ref\":\"main\",\"local_status\":\"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN\",\"source_invocations\":0,\"repository_write_by_runner\":false,\"resolved_project_providers_before_entry\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"resolution\":\"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED\"}],\"once_only_claim_remains_held_on_any_failure\":true}},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":56965,\"sha256\":\"06a5e62f18d964f07f02b7d42ba02688274da11cf624195900ba5cb2510fa5d0\",\"git_blob\":\"8cc71805ad7009bd698a8f78d9960bd8eceff325\"},\"status\":\"COMPILE_OR_INLINE_AUDIT_REJECTED\",\"invocations\":1,\"original_entry\":{\"commit\":\"35d439c0b87cdfe34d61fc19e9e532a8e5d345ef\",\"binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/8cc71805ad7009bd698a8f78d9960bd8eceff325.json\",\"binding_identity\":{\"bytes\":11209,\"sha256\":\"84a2178858cfa4204846a1a3cc98ff9f9fbe845185d61c2a3a54593e70db312a\",\"git_blob\":\"ff49347ed5617c23d16c12fd6d436eed815de9a8\"},\"binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53272308018\",\"run_attempt\":1,\"head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"workflow_id\":477595565,\"workflow_path\":\".github/workflows/original196-history-obstructions-four-source-current23-artifact-only.yml\",\"job_id\":164975615276,\"job_name\":\"Original196 four history sources current23 artifact-only\",\"owner_anchor\":8297535583,\"claim_marker\":\"ORIGINAL196_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_HOSTED_RESERVED\",\"manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"controller\":{\"bytes\":640590,\"sha256\":\"666f7ca9ea027de6323dc80b4e0f5229c1c1e2251530096d0071a66af969e75c\",\"git_blob\":\"734938219c1d96ce1403bb09c28edca1ec1dd1a9\"},\"source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingleton\",\"source\":{\"bytes\":56965,\"sha256\":\"06a5e62f18d964f07f02b7d42ba02688274da11cf624195900ba5cb2510fa5d0\",\"git_blob\":\"8cc71805ad7009bd698a8f78d9960bd8eceff325\"},\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen\",\"P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"A Ready width17 original BadWord has genuine H10 ancestry and a singleton complete fullRawSignature fibre among Ready words. This refutes the stated width17 H10 singleton-to-safety bridge, with no literal196 or first-hit claim.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18455755424,\"initial_context_artifact\":18455342986,\"direct_project_dependency_plan\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"source\":{\"bytes\":48078,\"sha256\":\"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\"git_blob\":\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"},\"object\":{\"bytes\":5414912,\"sha256\":\"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\"git_blob\":\"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"}},{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df\",\"f3a427d6ce67df47a97ba017262a57f2b4ae0703\",\"11f662e83c3c16df27b27e6f4b54f593f7ec8532\",\"e8a024aa48c4b31741c0ecfbd69d05a3580af427\",\"2d9ffa9ee27f4d9b3e86cbec3471f25ca21f672a\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/8cc71805ad7009bd698a8f78d9960bd8eceff325.json\"},\"creation_authority\":{\"original_connector_record\":{\"source_git_blob\":\"8cc71805ad7009bd698a8f78d9960bd8eceff325\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/8cc71805ad7009bd698a8f78d9960bd8eceff325.json\",\"content_identity\":{\"bytes\":11209,\"sha256\":\"84a2178858cfa4204846a1a3cc98ff9f9fbe845185d61c2a3a54593e70db312a\",\"git_blob\":\"ff49347ed5617c23d16c12fd6d436eed815de9a8\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"35d439c0b87cdfe34d61fc19e9e532a8e5d345ef\"}},\"commit\":\"35d439c0b87cdfe34d61fc19e9e532a8e5d345ef\",\"single_added_file_commit_verified\":true,\"creation_method_authority\":\"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE\",\"HTTP_status_not_exposed_by_connector\":true},\"created_by_this_controller\":false,\"readback_complete\":true,\"observed_ref\":\"main\",\"local_status\":\"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN\",\"source_invocations\":0,\"repository_write_by_runner\":false,\"resolved_project_providers_before_entry\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.FixedDepthTwoImageProjection\",\"source\":{\"bytes\":48078,\"sha256\":\"4987fb0f3ba469db4781cea7733de8c9160632135d197d04530fb845ce5bf396\",\"git_blob\":\"fffd0ec2ccf4cd7a1f355b3835f894c74507c34c\"},\"object\":{\"bytes\":5414912,\"sha256\":\"5ebfceeff2d26da450815bf86d009b4cf68220b178af1e1bae73e9b52155f57c\",\"git_blob\":\"6f58b3790f5d7a147b1df9a3f41e0e582dbc81fb\"},\"resolution\":\"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED\"},{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"resolution\":\"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED\"}],\"once_only_claim_remains_held_on_any_failure\":true}},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"status\":\"PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS\",\"invocations\":1,\"original_entry\":{\"commit\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\",\"binding_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ee5198cc2dae7b14bb2b6075bf717bf83cae8238.json\",\"binding_identity\":{\"bytes\":10423,\"sha256\":\"62488eb2ed77fa27f479341065b909131c29bbc0978606ede728755d995f6d66\",\"git_blob\":\"ef24614320f104e52445576f1821a153a50849a0\"},\"binding\":{\"schema\":\"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2\",\"status\":\"ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT\",\"repository\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"run_id\":\"53272308018\",\"run_attempt\":1,\"head\":\"88ef18c4f8116e131a5104be00f0c0854aeef00a\",\"workflow_id\":477595565,\"workflow_path\":\".github/workflows/original196-history-obstructions-four-source-current23-artifact-only.yml\",\"job_id\":164975615276,\"job_name\":\"Original196 four history sources current23 artifact-only\",\"owner_anchor\":8297535583,\"claim_marker\":\"ORIGINAL196_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_HOSTED_RESERVED\",\"manifest\":{\"bytes\":100026,\"sha256\":\"d3bf39231098d0f53f5489cd8419c03d929257d07e78e0495ebae1d2637f0391\",\"git_blob\":\"8af92349c249ce2ffdb8f53dc6bfa7308a995662\"},\"controller\":{\"bytes\":640590,\"sha256\":\"666f7ca9ea027de6323dc80b4e0f5229c1c1e2251530096d0071a66af969e75c\",\"git_blob\":\"734938219c1d96ce1403bb09c28edca1ec1dd1a9\"},\"source_catalog\":{\"bytes\":189688,\"sha256\":\"5964eec217e21ffeb69247a1f2fc785c6f25dcdf556ac51b84bbf30705bc8b2c\",\"git_blob\":\"7c526c18aea60b0f57d830f37251846118b85e32\"},\"provider_catalog\":{\"bytes\":1322422,\"sha256\":\"7ef5bee48da852af06b2e594440ec98a72a9a81f50b191953148091e7b968eb0\",\"git_blob\":\"6b09e32103c9dd9839cd39e0657eba72729c74ba\"},\"module\":\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry\",\"source\":{\"bytes\":44999,\"sha256\":\"f3248fd301d8540ac8c0810a1b92e336f58c3bc0410ec9ebfcd5270d39b1da50\",\"git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\"},\"ordered_audits\":[\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four\",\"P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact\"],\"verification_scope\":\"FRESH_REVIEWED_ORIGINAL196_MATHEMATICS\",\"proof_claim\":\"The fixed width17 target has a genuine safe predecessor history of length4 and no such history of length5; the complete original predecessor relation and same-word witnesses are retained. No literal196 reachability or global safety claim.\",\"max_original_compiler_entries\":1,\"probe_artifact\":18455755424,\"initial_context_artifact\":18455342986,\"direct_project_dependency_plan\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"}}],\"fresh_dependency_policy\":\"REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN\",\"excluded_prior_sources\":[\"ff757ba480beff4a76ad03a2d6b368e235f6de9e\",\"fa94213c3d10530f50330b157349c529443bee13\",\"47b6f6b82d4592663ee8cc3f77b71cac7a3880d3\",\"6ab2122ed38cae13d168bf7dceae145031444ab2\",\"8fb982b7b529e596c9efcbb042e1ebdc06c38f2a\",\"fe56594243e8da4d78bed368abf4e62a2c21c65b\",\"819d42ea27ccca785917dab9d58b7ce9973a7a41\",\"332ee5edce5b6a054738fc04c453872647254d3a\",\"dbe843ed77be6b1cf5a6aa39140c39296903728d\",\"14f2f968569289ecee9c3d7423af3b1202bdf4fe\",\"7698d0102016762e108876bf461522e678d01196\",\"b4308dea1e8d7f2cb9670c5a7fd265fa1108179b\",\"73569257c839bbec34b0392efc60f2dc3aa2ffc9\",\"9670e96b77b167c676142e515e626a68fd6b5786\",\"eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a\",\"bcdf157c85229fc2f93a9371c5d486a067c04837\",\"4244ed58705cab7c03e24a925dfb15fed7eb4abb\",\"e2e5036fcf38e72a14695630be909e2f9d610c3c\",\"737a86354873ae494fc0e5ee69defa255f7d1359\",\"d9a5d7fac25cf2d4aebade2faa835c77773fa02a\",\"304395ef5adab529319ebdc8ffaa0dccfe9497ea\",\"b6801715aaa302bda2ee833019933f91a83f0810\",\"6d2f8ab57a4ade820b9c3834fbdb592385b6d021\",\"aaac7deb63d005a9235316c82f2adcf680439c60\",\"dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3\",\"c16149178a2a264ba17b444c96318e295481724e\",\"6e00d0a1bd535bd72147559d2204b67092647eba\",\"eb4d972dfdb2f22741bf7ad45c9206db0a9c860b\",\"47a59a2b37cc479eb0ec30cf37f416baad8759e7\",\"dfd49c523e2e5d0107f48fcbcd4050a67768ba7f\",\"eca14304955da1a39155a9e24ccc9684818708a3\",\"4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c\",\"edcce14e0af076c2d5d8c876a9251729c6516537\",\"d94580f2fe56d20132962fc08a72745f004ffe13\",\"6fed135d1314f574562b7ccf6e09a63568a85221\",\"5110fb8ccc79ad18f9d7c4007be689e5e12021e2\",\"3a45701c54ebb8201a4501f3983a273109fb53cd\",\"b4e956ef58b3f8b66156ba3dfb539782f4efdc1a\",\"5e2690f4d5ac765f84b5578a0d911d3c63446b63\",\"e33c5eae38a767f07dbd76def9d70eb6f9bba27a\",\"9648606eb8b8b0db4d1427f39ac3c5e7c55f8a25\",\"6893e564a826aae08160435adfd2130a7749592d\",\"2cffb794c905141f3e024d8eb01f609cd78bfebb\",\"9eefec72cefb59ca0534f13de3f5c9e8bef6f370\",\"147afd0bc2e3a3d7dbd47b2066c3b6cd4d14bd7d\",\"655218248ad33ec242e6a6f0cc72a6d23299c80c\",\"4443e48af386eb948f5a6e3596f19b62d08392ff\",\"7da21f9d993fc67bafc394900485cd9b4d4ad5a8\",\"125d21dbedb34c9d374cc6467b3356550a6fbfa9\",\"afdf35ebdf45c94d29092524c9004a8cb8564aa6\",\"ac572f0702bf1c8f493ee6e390a96b5261d9134b\",\"6fec82011646e3f36fb2736223d71f4885a35d3a\",\"c34f4431e20b6fd8317e84627e6cb54fd2835b16\",\"e4693c2ae8e70c2f63cdb057f517dbdf4895c0b0\",\"6215c4ecd3827f5098d7760004873120e2dc1b5f\",\"12d241d49009082da68ddba379f77fc3619f8815\",\"d8e103ea84dc14469ed4da6e7e3c9b411d525930\",\"a335a1750fbddf2290e806f30ce25993c86c6fba\",\"fc758e0917bd09ebc663a9e4c98ffd59c744b717\",\"976e2a254bce51bed7458ce1b19d361be5be35d3\",\"eda288f1cf28904757933e589eddf70b394b3e1c\",\"b91d4bd5bd5048472b83c27d15ff5de813f6dd21\",\"b4a587b62b82d7d9be2a5722b186f88a88a0a709\",\"887c3fdae0863a22aeff4f4e41b19fc2b456e048\",\"7ae489486ab705da3a8ddc2c6649c19d976b81bb\",\"798722ed5828721f3a38bc7a512e04758ad6189e\",\"a86b89a9be75d3c620624b26d973d9fb963d2d40\",\"a374e33c8388147f47f32129a546e54163b4c873\",\"3dbe89ab07367ea3c55847ff4ea8734701437a5d\",\"80fbbf89fed554fe03c393066c3ccd897e66b9bf\",\"2e86b5f3502cae346edf047b015b4e2142486c10\",\"6e8571eaacb2bfce33a9d62ea94c3b50c970e591\",\"ca8e01f13bafeb6153f5aa2045a540ed6bb4c977\",\"a19644906bf08a267956e5a8df2dbac809db615c\",\"611f364930a4b8b319cbba1a44d47bf9cc68a246\",\"0abe849e07db2c64a6d00143376e28ca54f1e756\",\"18213be9fe89f5fa504f82cda65dc20b7deefa74\",\"76669dafcf1b3b9b7fabba0c3b34012e6ea8dd8d\",\"f493f640ff10c43a87e3fde5edd769f46df2f35c\",\"896b0be0900cd9a17aa0764c73b23d8c14a330e0\",\"b242d60be936dd26116f250e40fdfb49a1bcb58b\",\"782e258924b989674cfe9332626598c2c1c4a127\",\"a3197e4a9a57fd55daa0bdf69f124b1f0edea88b\",\"29cc2b34c1ddad556d3caef3fb08fd9c606c43d6\",\"cac1510ac2ec1ebdbb0e26b79e7dd9a202e29874\",\"983a109f248b29c2a413f43c7f82ce6d494dc65c\",\"f428557eb582dfdbc6925dd60b281e16791852d4\",\"f4da57dd3f157386d559979369b7f1ec22c5ba13\",\"db9991b7f5898cd3869e6697e744ae22635cd38c\",\"b7fa539eaaad1e67d0dfd500c713b48029038e6a\",\"3667aec4de29253410bc98892ee6e2a26e7dd7e7\",\"eb39640d04a0918135fbc1d82389f1fba92dd109\",\"f6f0e25e69a4c00faef20b25cbc2997270bf0a37\",\"89e95cff67fb524738997c174733d2666ea25b79\",\"0eb4271719492802d0a05c5959af91a69dd622fb\",\"98144c761168f883ca7e32da6e266153fd18fa22\",\"ec1fe3f57f184ee91e675a67507b5f4646e52309\",\"62732d4dc2747c7e706d85d4aedfa82963fabb49\",\"39bb799a00da6c113ebffb1054a754d23b058c5d\",\"e26605e4a6c4a81b7fbfea31b56ca80252861ad8\",\"d507f7a1e13c9d7fb59714e99ba0b05ea2999c70\",\"82ec308d5a8e45e74486e22dfa674fcbba7b15e9\",\"4dee19e50d833bfd96ce5d23646a37465c659c4e\",\"d789dc2bdbbac5519006679c2927121971c64155\",\"5e2514f514845c401c01a59118ed5ff14c3d8d89\",\"967a4bef1173586b5349f590443d64dd1c1464d3\",\"2005d037b228ef846acfcfee73f7d4f341829b48\",\"f8c9f4a6f6dc608a5df609099ae41438cf03322a\",\"9fe5f0cd32f5977d407d249fa5b76c1c0a74d97a\",\"63c62139734f4a57aaf8603ff912e3fc17e3ec13\",\"fef79df9be0408a4ab27ca94cd7c70deb785cfd8\",\"bf24275f6d49c41fba8a518ee4f1a8a39bd60ea7\",\"108f198d498187e01db13d67bf91decf2c48dd23\",\"bae048b057b3655f308d70a3a2714025bee2b5f5\",\"5672a02bac9dea8ea9fe4846911528f4b3a2b061\",\"0c4b6526071993436dc4ce8a02ecd40369d16b7a\",\"32a001ea3bd0359a9048f374b4a99787d29f9026\",\"f59fc1765be6c0044d8ab6d819de33277d1dd780\",\"e4e5c850e31995ac2998284429e5b4d3ce8bd53a\",\"e73756bf350397a471c4c2c1646daddc21aa0edb\",\"b3f4f43713dab0b9855c15be8c1a9e39f71d5881\",\"55015bb61c0e4da67908e27eaa22d0f9727e49b1\",\"a4931074a18c17680e1f7e5f7ffc569292c3e70c\",\"b25ee586d8a243a1c3e2e0cabf5a2a091c4f390f\",\"9a24550d2de2a7721d012966a395d3d244a88d6b\",\"f45d1b6ca5cabe9b817a59caeab27f319796bee2\",\"da9eff3b22736311c3ce335633a875bfdb211e65\",\"1da8e621ef4539a14761c2170cda665835745d38\",\"eda26e97646a6d1f77c2c2c3af0a0022a7d1461b\",\"358afe43829f10bb0a64179c2eb3875e44a39f61\",\"d27f9d79fb4526557efda01c6de45736e71461f2\",\"4574ec3d8d3a86efc5210b19c3714c761f57d780\",\"52a20d0ab91c4eaf509007603a416f1876ab014e\",\"19bfc1854a431c69ebbdcf9b2ad136c38cacedc4\",\"595341b060a99fa758a1d9ccd1f08f0e79ccc003\",\"8610cc84df29e818dbf7169ff52bf5093696adf1\",\"bb74ce90df3360b483ac3db167bcdabd4175ba3e\",\"ca2bc2ba5d45e0abe14dbc5e2faecd9f9dfc78df\",\"f3a427d6ce67df47a97ba017262a57f2b4ae0703\",\"11f662e83c3c16df27b27e6f4b54f593f7ec8532\",\"e8a024aa48c4b31741c0ecfbd69d05a3580af427\",\"2d9ffa9ee27f4d9b3e86cbec3471f25ca21f672a\"],\"prior_http403_not_resolved_or_retried\":true,\"root_create_only_file_required\":true,\"global_entry_path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ee5198cc2dae7b14bb2b6075bf717bf83cae8238.json\"},\"creation_authority\":{\"original_connector_record\":{\"source_git_blob\":\"ee5198cc2dae7b14bb2b6075bf717bf83cae8238\",\"tool\":\"mcp__codex_apps__github_create_file\",\"request\":{\"repository_full_name\":\"taco-jpg/p196-algorithm\",\"branch\":\"main\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/original_source_entries/ee5198cc2dae7b14bb2b6075bf717bf83cae8238.json\",\"content_identity\":{\"bytes\":10423,\"sha256\":\"62488eb2ed77fa27f479341065b909131c29bbc0978606ede728755d995f6d66\",\"git_blob\":\"ef24614320f104e52445576f1821a153a50849a0\"},\"sha_argument_supplied\":false},\"response_disposition\":\"ORIGINAL_SUCCESS_RESULT_COLLECTED\",\"response\":{\"commit_sha\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\"}},\"commit\":\"bcbb20a060b43a9e7f15316b9814671ecc2b779e\",\"single_added_file_commit_verified\":true,\"creation_method_authority\":\"ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE\",\"HTTP_status_not_exposed_by_connector\":true},\"created_by_this_controller\":false,\"readback_complete\":true,\"observed_ref\":\"main\",\"local_status\":\"EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN\",\"source_invocations\":0,\"repository_write_by_runner\":false,\"resolved_project_providers_before_entry\":[{\"kind\":\"COPIED_EXACT_PROVIDER\",\"module\":\"P196.OriginalCountObserver.ThirdModElevenFibreThirtyNinePart02\",\"source\":{\"bytes\":26000,\"sha256\":\"ca9753097fcedcbd5f025f7203b4edb7f7b3b8bc6dd82116f81cb7827e3e233b\",\"git_blob\":\"0c6439f9430276197b75b7cc83476517cce30a10\"},\"object\":{\"bytes\":550272,\"sha256\":\"86731215c056dae9810bb931a0e090e57e9cd52960b0d06315bca5e05d6303a5\",\"git_blob\":\"347e2162798598b8389b97f178a3c7505173d5ea\"},\"resolution\":\"EXACT_COPIED_SOURCE_AND_OBJECT_REVALIDATED\"}],\"once_only_claim_remains_held_on_any_failure\":true}},{\"module\":\"P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit\",\"source\":{\"bytes\":8215,\"sha256\":\"d4b3baafed8a9108a6b1dae0933abfba550abec4a9ea6c49f5b25b4dda12807b\",\"git_blob\":\"b832173d2245d747840f2706c2589c1295170d18\"},\"status\":\"UNENTERED_BLOCKED\",\"invocations\":0,\"original_entry\":null}],\"qualification\":\"Original target4 remains unchanged, blocked with zero entries and its original global binding held. Its accepted Safe parent is copied exactly; only Bad is a same-run fresh repaired parent. Gap is an independent fresh repair. One separately reviewed create-only first-continuation path may reserve attachment target3. Both failed originals and accepted Safe are excluded from fresh re-entry. Original owner8297535583 remains literal; live owner8302706624 is separate. Separately reviewed keyed transfer is fresh current target4, with one same-run dependency on repaired Bad2 and no new copied context or held authority.\",\"runtime_evidence_names\":[\"original_manifest\",\"original_source_catalog\",\"original_provider_catalog\",\"terminal_summary\",\"adoption\",\"terminal_metadata\",\"original_actual_authority\",\"original_gap_receipt\",\"original_parent_receipt\",\"original_safe_receipt\",\"original_creation_custody_4\",\"original_admission_parsed\",\"parent_repair_delta\",\"gap_repair_delta\",\"parent_repair_peer\",\"gap_repair_peer\"]}")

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
    rows = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS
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
            raise RuntimeError("History FOUR held attachment: " + message)
    policy = ZERO_ENTRY_POLICY
    require(ZERO_ENTRY_POLICY_PIN == {"bytes": 91125, "sha256": "d6cd8d642f569bf108280ba748f5ab202d82515e15231b95e7884598c381dfe1", "git_blob": "578963c9f260ad28c4ee9e72454efb728b37a827"},
            "selected policy identity changed")
    reviewed, _ = pinned_json(ZERO_ENTRY_POLICY_PIN, "Reviewed held attachment policy")
    require(same(policy, reviewed) and same(policy, M["zero_entry_continuation_policy"]),
            "complete reviewed policy changed")
    pins = policy["pins"]
    require(set(pins) == {"original_controller", "original_manifest", "original_source_catalog",
        "original_provider_catalog", "terminal_summary", "adoption", "terminal_metadata",
        "original_actual_authority", "original_gap_receipt", "original_parent_receipt",
        "original_safe_receipt", "original_creation_custody_4", "original_binding_4",
        "original_raw_admission", "original_admission_parsed", "parent_repair_delta",
        "gap_repair_delta", "parent_repair_peer", "gap_repair_peer"},
        "all nineteen original inputs are mandatory")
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
            value, raw = pinned_json(pin, "Original held attachment " + name)
            values[name] = value
        raw_values[name] = raw
    old_run, old_job, old_head = "53272308018", 164975615276, "88ef18c4f8116e131a5104be00f0c0854aeef00a"
    source_ids = ("08a08efcb18dd68cc75d03d783bac603433e2f53",
        "f66276ad5134aef8292251d85c426f079b8e161d",
        "b832173d2245d747840f2706c2589c1295170d18",
        "b87bf2295d6699bb25c02b38ec8797bf7e65a0c7")
    old_ids = ("8caeee1750a4a215143583713f785010618b5e02",
        "8cc71805ad7009bd698a8f78d9960bd8eceff325",
        "ee5198cc2dae7b14bb2b6075bf717bf83cae8238", source_ids[2])
    require(type(policy["original_run_id"]) is str and policy["original_run_id"] == old_run
        and type(policy["original_job_id"]) is int and policy["original_job_id"] == old_job
        and policy["original_head"] == old_head
        and tuple(TARGET_SOURCES) == source_ids
        and tuple(CONTINUED_SOURCES) == (source_ids[2],)
        and len(TARGETS) == len(TARGET_SPECS) == len(CATALOG["sources"]) == 4
        and len(policy["source_contracts"]) == 1, "exact four-target selection changed")
    require(policy["maximum_continuation_claims_per_source"] == 1
        and policy["maximum_total_compiler_entries_per_source"] == 1
        and policy["recursive_continuation"] is False and policy["old_run_retry"] is False
        and policy["old_global_file_overwrites"] == 0
        and policy["original_admission_accepted"] is True
        and policy["original_admission_failure"] is None
        and policy["fresh_target_indices"] == [1, 2, 4]
        and policy["continued_target_indices"] == [3]
        and policy["no_new_native_authority"] is True, "one-time continuation boundary changed")
    require(GLOBAL_ENTRY_PREFIX == policy["global_entry_prefix"]
        and CONTINUATION_PREFIX == CONTINUATION_ENTRY_PREFIX == policy["continuation_entry_prefix"],
        "global or continuation path prefix changed")
    original, old_catalog = values["original_manifest"], values["original_source_catalog"]
    old_providers, summary = values["original_provider_catalog"], values["terminal_summary"]
    terminal, adoption = values["terminal_metadata"], values["adoption"]
    actual, admission = values["original_actual_authority"], values["original_admission_parsed"]
    require(original["status"] == "ROOT_FROZEN_FOR_ONE_EXECUTION"
        and same(original["controller_identity"], pins["original_controller"])
        and same(original["source_catalog"], pins["original_source_catalog"])
        and same(original["provider_catalog"], pins["original_provider_catalog"])
        and same(original["runtime"], M["runtime"])
        and same(original["checker"], M["checker"])
        and same(original["limits"], PINNED_LIMITS) and same(PINNED_LIMITS, M["limits"])
        and same(PINNED_LIMITS, {"address_space_bytes": 8589934592, "per_process_seconds": 1200, "threads": 1})
        and same(original["standard_object_catalog"], M["standard_object_catalog"])
        and original["workflow_path"] == policy["original_workflow_path"]
        and original["workflow_job_name"] == policy["original_job_name"]
        and original["owner_anchor"] == policy["original_owner_anchor"] == 8297535583
        and M["owner_anchor"] == 8302706624
        and original["claim_marker"] == policy["original_claim_marker"]
        and old_catalog["source_count"] == len(old_catalog["sources"]) == 4,
        "original frozen runtime or historical owner changed")
    require(same(M["source_catalog"], policy["current_source_catalog"])
        and same(M["provider_catalog"], policy["current_copy_base"])
        and CATALOG["source_count"] == 4 and CATALOG["copied_context_count"] == 24
        and CATALOG["actual_selected_required_union"] == 24
        and CATALOG["retained_unused_providers"] == 0
        and CATALOG["audit_vector"] == [1, 11, 2, 5]
        and policy["current_context_count"] == policy["current_required_count"] == 24
        and policy["current_unused_count"] == policy["current_donor_count"] == 0
        and same(CATALOG["selected_target_dependencies"], policy["current_same_run_edges"])
        and [(e["consumer_index"], e["provider_index"]) for e in policy["current_same_run_edges"]] == [(3, 2), (4, 2)]
        and all(e["source"]["git_blob"] == source_ids[1] and e["required_status"] == "REQUIRE_FULL_PASS"
                for e in policy["current_same_run_edges"]), "current four-source graph changed")
    old_rows = old_providers["accepted_pairs"] + old_providers["compiled_proof_providers"] + old_providers["native_inline_providers"]
    rows = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"] + PROVIDERS["native_inline_providers"]
    contract = policy["source_contracts"][0]
    safe = rows[-1]
    require(SAFE_COPY_VALIDATED is True and old_providers["count"] == len(old_rows) == 23
        and PROVIDERS["count"] == len(rows) == 24 and same(rows[:23], old_rows)
        and PROVIDERS["donors"] == [] and PROVIDERS["native_inline_providers"] == []
        and safe["module"] == "P196.OriginalCountObserver.HistoryTenBadSafeAncestry"
        and same(safe["source"], contract["copied_safe_parent"]["source"])
        and same(safe["qualified_receipt"], pins["original_safe_receipt"])
        and same(safe["root_adoption"], pins["adoption"])
        and same(safe["source"], values["original_safe_receipt"]["source"])
        and same(safe["object"], values["original_safe_receipt"]["object"])
        and same(safe["imports"], values["original_safe_receipt"]["imports"]),
        "copied Safe parent must already pass its separate exact qualification")
    for index, (target, row) in enumerate(zip(TARGETS, CATALOG["sources"]), 1):
        require(target["module"] == row["module"]
            and same(target["source"], row["source_identity"])
            and target["source"]["git_blob"] == source_ids[index - 1]
            and target["source_utf8"] == row["full_source_utf8"]
            and target["imports"] == row["imports"] and target["audits"] == row["exact_ordered_audit_names"]
            and target["imported_audits"] == row["exact_ordered_imported_audit_names"]
            and target["imported_type_check_names"] == row["imported_type_check_names"]
            and target["entry_kind"] == row["entry_kind"]
            and target["entry_kind"] == ("ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION" if index == 3 else "FRESH_ORIGINAL_FIRST_COMPILATION"),
            "current target/catalogue join changed")
        checked(target["source_utf8"].encode(), target["source"], "Current exact source")
        checked(row["imported_audit_source_utf8"].encode(), row["imported_audit_source_identity"], "Current exact typed driver")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    require(set(policy["original_entry_invariant_functions"]) == {
        "main", "run_cohort", "check_target", "reserve_original", "record_unentered",
        "finish_unentered", "await_root_bindings"}, "original control witness set changed")
    for name, witness in policy["original_entry_invariant_functions"].items():
        fragment = witness["text"]
        checked(fragment.encode(), witness["identity"], "Original source entry control " + name)
        require(fragment.startswith("def " + name + "(") and text.count(fragment) == 1,
            "original complete function witness changed")
    require(text.count("        check_target(index, target, lean, checker, env)\n") == 1
        and text.count("        run_cohort(lean, checker, env)\n") == 1
        and text.count("        await_root_bindings()\n") == 1
        and text.index("        await_root_bindings()\n") < text.index("        run_cohort(lean, checker, env)\n")
        and 'record_unentered(index, target, "UNENTERED_BLOCKED", blockers)\n            continue\n        check_target(' in text,
        "original blocker precedes every source entry")
    unwrapped = {}
    for name in ("run", "jobs", "artifacts"):
        wrapped = terminal[name]
        require(wrapped.get("isError") is False and isinstance(wrapped.get("structuredContent"), dict)
            and isinstance(wrapped["structuredContent"].get("content"), str),
            "original terminal metadata wrapper changed")
        unwrapped[name] = json.loads(wrapped["structuredContent"]["content"])
    run, jobs, artifacts = unwrapped["run"], unwrapped["jobs"], unwrapped["artifacts"]
    require(type(run["id"]) is int and run["id"] == int(old_run) and run["run_attempt"] == 1
        and run["head_sha"] == old_head and run["head_branch"] == "main" and run["event"] == "push"
        and run["status"] == "completed" and run["conclusion"] == "failure"
        and run["workflow_id"] == policy["original_workflow_id"]
        and run["path"] == policy["original_workflow_path"]
        and jobs["total_count"] == len(jobs["jobs"]) == 1,
        "completed original run changed")
    job = jobs["jobs"][0]
    require(job["id"] == old_job and job["run_id"] == int(old_run) and job["head_sha"] == old_head
        and job["name"] == policy["original_job_name"] and job["status"] == "completed"
        and job["conclusion"] == "failure"
        and artifacts["total_count"] == len(artifacts["artifacts"]) == 10
        and all(a["workflow_run"]["id"] == int(old_run) and a["workflow_run"]["head_sha"] == old_head
                and "-target004-" not in a["name"] for a in artifacts["artifacts"]),
        "original job or absent held-source artifact boundary changed")
    statuses = ["COMPILE_OR_INLINE_AUDIT_REJECTED", "COMPILE_OR_INLINE_AUDIT_REJECTED",
        "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS", "UNENTERED_BLOCKED"]
    require(summary["run_id"] == old_run and summary["head"] == old_head
        and summary["status"] == "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
        and summary["accepted_provider_compiles"] == summary["accepted_provider_replays"] == 0
        and len(summary["targets"]) == 4
        and [r["source"]["git_blob"] for r in summary["targets"]] == list(old_ids)
        and [r["status"] for r in summary["targets"]] == statuses == policy["original_terminal_statuses"]
        and [r["invocations"] for r in summary["targets"]] == [1, 1, 1, 0]
        and same([{k: r[k] for k in ("module", "source", "status", "invocations", "original_entry")}
                  for r in summary["targets"]], policy["original_original_source_outcomes"]),
        "exact original per-source outcomes changed")
    require(type(adoption["run"]) is int and adoption["run"] == int(old_run)
        and adoption["job"] == old_job and adoption["head"] == old_head
        and adoption["status"] == "ONE_FULL_NATIVE_PASS_TWO_REJECTIONS_ONE_UNENTERED"
        and same(adoption["frozen_manifest"], pins["original_manifest"])
        and same(adoption["controller"], pins["original_controller"])
        and same(adoption["actual_authority"], pins["original_actual_authority"])
        and same(adoption["terminal_metadata"], pins["terminal_metadata"])
        and same(adoption["original_summary"], pins["terminal_summary"])
        and len(adoption["accepted_targets"]) == 1
        and [x["index"] for x in adoption["rejected_targets"]] == [1, 2]
        and adoption["accepted_targets"][0]["index"] == 3
        and same(adoption["accepted_targets"][0]["receipt"], pins["original_safe_receipt"])
        and same(adoption["held_target"], contract["Root_adoption_outcome"]),
        "Root mixed result and held-target adoption changed")
    for i, name in enumerate(("original_gap_receipt", "original_parent_receipt", "original_safe_receipt")):
        receipt, row = values[name], summary["targets"][i]
        require(receipt["module"] == row["module"] and same(receipt["source"], row["source"])
            and receipt["status"] == receipt["verification_status"] == row["status"]
            and receipt["invocations"] == row["invocations"] == 1
            and same(receipt["original_entry"], row["original_entry"])
            and same(receipt["input_manifest"], pins["original_manifest"])
            and same(receipt["source_catalog"], pins["original_source_catalog"])
            and receipt["source_commit"] == old_head
            and receipt["accepted_provider_compiles"] == receipt["accepted_provider_replays"] == 0,
            "original entered receipt and summary must match exactly")
    require(same(adoption["rejected_targets"][0]["receipt"], pins["original_gap_receipt"])
        and same(adoption["rejected_targets"][1]["receipt"], pins["original_parent_receipt"])
        and same(adoption["accepted_targets"][0]["source"], safe["source"])
        and same(adoption["accepted_targets"][0]["object"], safe["object"]),
        "original accepted/rejected receipt identities changed")
    raw_admission = raw_values["original_raw_admission"].decode("utf-8")
    begin, end = policy["original_admission_begin"], policy["original_admission_end"]
    require(raw_admission.count(begin) == raw_admission.count(end) == 1
        and raw_admission.index(begin) < raw_admission.index(end), "original admission delimiters changed")
    inner = raw_admission[raw_admission.index(begin) + len(begin):raw_admission.index(end)].strip()
    require(same(json.loads(inner), admission)
        and set(admission) == {"schema", "repository", "run_id", "run_attempt", "head", "manifest", "entries"}
        and admission["schema"] == policy["original_admission_schema"]
        and admission["repository"] == "taco-jpg/p196-algorithm"
        and type(admission["run_id"]) is str and admission["run_id"] == old_run
        and type(admission["run_attempt"]) is int and admission["run_attempt"] == 1
        and admission["head"] == old_head and same(admission["manifest"], pins["original_manifest"])
        and [e["source_git_blob"] for e in admission["entries"]] == list(old_ids),
        "complete accepted original four-success admission changed")
    render = actual["render_input"]
    require(same(actual["manifest"], pins["original_manifest"])
        and same(actual["controller"], pins["original_controller"])
        and same(render["manifest"], original) and same(render["manifest_identity"], pins["original_manifest"])
        and render["manifest_utf8"] == raw_values["original_manifest"].decode("utf-8")
        and same(render["catalog"], old_catalog)
        and render["catalog_utf8"] == raw_values["original_source_catalog"].decode("utf-8")
        and same(render["providers"], old_providers)
        and render["provider_catalog_utf8"] == raw_values["original_provider_catalog"].decode("utf-8")
        and same(render["original_successes"], actual["original_successes"])
        and same(actual["rendered"]["admission"], admission)
        and actual["rendered"]["raw_admission"] == raw_admission
        and actual["rendered"]["repository_mutations_performed"] == 0
        and actual["rendered"]["native_processes_performed"] == 0
        and len(actual["original_successes"]) == len(actual["rendered"]["files"]) == 4,
        "complete original render/create custody changed")
    require(actual["run"]["id"] == render["run"]["id"] == int(old_run)
        and actual["run"]["head_sha"] == render["run"]["head_sha"] == old_head
        and actual["jobs"]["jobs"][0]["id"] == render["jobs"]["jobs"][0]["id"] == old_job
        and render["probe"]["id"] == policy["original_probe_artifact"] == summary["audit_probe"]["carrier"]["artifact_id"]
        and render["context"]["id"] == policy["original_context_artifact"] == summary["initial_context_carrier"]["artifact_id"],
        "original activation/probe/context identity changed")
    for i, (success, file, entry, old_target) in enumerate(zip(actual["original_successes"],
            actual["rendered"]["files"], admission["entries"], old_catalog["sources"]), 1):
        args, response, commit = success["arguments"], success["original_response"], success["full_creation_commit"]
        binding = file["binding"]
        require(success["tool"] == "mcp__codex_apps__github_create_file"
            and success["source_git_blob"] == old_ids[i - 1]
            and set(args) == {"repository_full_name", "branch", "path", "message", "content"}
            and args["repository_full_name"] == "taco-jpg/p196-algorithm" and args["branch"] == "main"
            and file["target_index"] == i
            and args["path"] == file["path"] == GLOBAL_ENTRY_PREFIX + "/" + old_ids[i - 1] + ".json"
            and args["content"] == file["content_utf8"] and same(json.loads(args["content"]), binding)
            and len(binding) == 31 and same(binding["source"], old_target["source_identity"])
            and binding["module"] == old_target["module"]
            and binding["ordered_audits"] == old_target["exact_ordered_audit_names"],
            "original complete create-only source binding changed")
        checked(args["content"].encode(), file["content_identity"], "Original full binding bytes")
        require(response.get("isError") is False and set(response["structuredContent"]) == {"commit_sha"}
            and response["structuredContent"]["commit_sha"] == commit["sha"]
            and len(commit["parents"]) == 1 and len(commit["files"]) == 1
            and commit["files"][0]["filename"] == file["path"] and commit["files"][0]["status"] == "added"
            and commit["files"][0]["sha"] == file["content_identity"]["git_blob"]
            and summary["root_bindings"][old_ids[i - 1]] == commit["sha"]
            and entry["source_git_blob"] == old_ids[i - 1] and entry["tool"] == success["tool"]
            and same(entry["request"], {"repository_full_name": "taco-jpg/p196-algorithm", "branch": "main",
                "path": file["path"], "content_identity": file["content_identity"], "sha_argument_supplied": False})
            and entry["response_disposition"] == "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            and same(entry["response"], response["structuredContent"]),
            "original supported success/single-added commit/admission changed")
        require(binding["schema"] == policy["original_binding_schema"]
            and binding["status"] == "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            and binding["repository"] == "taco-jpg/p196-algorithm" and binding["branch"] == "main"
            and type(binding["run_id"]) is str and binding["run_id"] == old_run
            and type(binding["run_attempt"]) is int and binding["run_attempt"] == 1
            and binding["head"] == old_head and binding["job_id"] == old_job
            and binding["workflow_id"] == policy["original_workflow_id"]
            and binding["workflow_path"] == policy["original_workflow_path"]
            and binding["job_name"] == policy["original_job_name"]
            and binding["owner_anchor"] == policy["original_owner_anchor"]
            and binding["claim_marker"] == policy["original_claim_marker"]
            and same(binding["manifest"], pins["original_manifest"])
            and same(binding["controller"], pins["original_controller"])
            and same(binding["source_catalog"], pins["original_source_catalog"])
            and same(binding["provider_catalog"], pins["original_provider_catalog"])
            and binding["verification_scope"] == old_target["verification_scope"]
            and binding["proof_claim"] == old_target["proof_claim"]
            and binding["max_original_compiler_entries"] == 1
            and binding["probe_artifact"] == policy["original_probe_artifact"]
            and binding["initial_context_artifact"] == policy["original_context_artifact"]
            and binding["fresh_dependency_policy"] == original["fresh_dependency_policy"]
            and binding["excluded_prior_sources"] == original["excluded_prior_source_ids"]
            and binding["prior_http403_not_resolved_or_retried"] is True
            and binding["root_create_only_file_required"] is True
            and binding["global_entry_path"] == file["path"], "all original binding fields must retain old authority")
    target, current = TARGETS[2], CATALOG["sources"][2]
    old_target, row = old_catalog["sources"][3], summary["targets"][3]
    binding, custody = values["original_binding_4"], values["original_creation_custody_4"]
    adopted = adoption["held_target"]
    require(contract["source"]["git_blob"] == source_ids[2]
        and contract["original_target_index"] == 4 and contract["current_target_index"] == 3
        and contract["original_status"] == row["status"] == "UNENTERED_BLOCKED"
        and contract["original_native_entries"] == row["invocations"] == 0
        and type(row["invocations"]) is int and row["original_entry"] is None
        and contract["original_entry"] is None and row["verification_status"] is None
        and row["blocked_by"] == contract["original_blocked_by"] == [TARGETS[1]["module"]]
        and same(row, contract["original_summary_record"])
        and same(adopted, contract["Root_adoption_outcome"])
        and adopted["status"] == row["status"] and adopted["invocations"] == 0
        and adopted["original_entry"] is None
        and same(adopted["global_binding"], pins["original_binding_4"])
        and adopted["global_binding_commit"] == contract["original_binding_commit"]
        and same(adopted["global_binding_custody"], pins["original_creation_custody_4"]),
        "held-target zero row and distinct Root ledger record changed")
    for key in ("module", "full_source_utf8", "imports", "exact_ordered_audit_names",
        "imported_type_check_names", "imported_audit_source_utf8",
        "imported_audit_source_identity", "verification_scope", "proof_claim", "source_review"):
        require(same(current[key], old_target[key]), "unchanged held source scope/driver/review changed: " + key)
    require(current["exact_ordered_imported_audit_names"] ==
        [name.rsplit(".", 1)[-1] for name in old_target["exact_ordered_imported_audit_names"]],
        "held imported audit name normalization changed")
    require(same(current["source_identity"], old_target["source_identity"])
        and same(current["source_identity"], contract["source"])
        and current["native_entries_at_preparation"] == 0
        and contract["ordered_audits"] == target["audits"]
        and contract["imported_type_names"] == [x["name"] for x in current["full_imported_type_assertions"]]
        and same(contract["imported_type_driver"], current["imported_audit_source_identity"]),
        "held source identity or full typed driver changed")
    args, response, commit = custody["arguments"], custody["original_response"], custody["full_creation_commit"]
    readback = custody["full_file_readback"]
    require(custody["tool"] == "mcp__codex_apps__github_create_file"
        and custody["source_git_blob"] == source_ids[2]
        and same(custody["binding"], binding)
        and same(custody["binding_identity"], pins["original_binding_4"])
        and args["content"] == raw_values["original_binding_4"].decode("utf-8")
        and same(custody["binding_identity"], contract["original_binding_identity"])
        and same(actual["original_successes"][3], {k: custody[k] for k in
            ("tool", "source_git_blob", "arguments", "original_response", "full_creation_commit")})
        and same(actual["rendered"]["files"][3]["binding"], binding)
        and response["structuredContent"]["commit_sha"] == contract["original_binding_commit"] == commit["sha"]
        and commit["parents"][0]["sha"] == custody["absence_head"]
        and readback.get("isError") is False
        and readback["structuredContent"]["content"] == args["content"]
        and readback["structuredContent"]["sha"] == pins["original_binding_4"]["git_blob"]
        and custody["full_commit_response"].get("isError") is False
        and same(json.loads(custody["full_commit_response"]["structuredContent"]["content"]), commit),
        "whole held creation/readback custody changed")
    require(binding["global_entry_path"] == contract["original_global_path"]
        and contract["current_continuation_path"] == CONTINUATION_PREFIX + "/" + source_ids[2] + ".json"
        and same(binding["direct_project_dependency_plan"], contract["original_dependency_plan"])
        and len(contract["original_dependency_plan"]) == 2
        and [p["source"]["git_blob"] for p in contract["original_dependency_plan"]] == [old_ids[2], old_ids[1]]
        and [p["target_index"] for p in contract["original_dependency_plan"]] == [3, 2]
        and all(p["kind"] == "PLANNED_EARLIER_FRESH_TARGET" for p in contract["original_dependency_plan"]),
        "original Safe/Bad selected-parent plan changed")
    current_plan = direct_dependency_plan(target)
    require(same(current_plan, contract["current_dependency_plan"]) and len(current_plan) == 2
        and current_plan[0]["kind"] == "COPIED_EXACT_PROVIDER"
        and current_plan[0]["module"] == safe["module"]
        and same(current_plan[0]["source"], safe["source"]) and same(current_plan[0]["object"], safe["object"])
        and current_plan[1]["kind"] == "PLANNED_EARLIER_FRESH_TARGET"
        and current_plan[1]["module"] == TARGETS[1]["module"]
        and same(current_plan[1]["source"], TARGETS[1]["source"])
        and current_plan[1]["target_index"] == 2
        and current_plan[1]["ordered_audits"] == TARGETS[1]["audits"]
        and current_plan[1]["required_status"] == "REQUIRE_FULL_PASS"
        and current_plan[1]["object_resolution"] == "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY",
        "current copied-Safe then same-run-fresh-Bad plan changed")
    repair = contract["ancestor_repair"]
    pd, gd = values["parent_repair_delta"], values["gap_repair_delta"]
    pp, gp = values["parent_repair_peer"], values["gap_repair_peer"]
    require(same(repair["source"], TARGETS[1]["source"])
        and same(repair["old_rejected_source"], old_catalog["sources"][1]["source_identity"])
        and same(repair["original_failed_receipt"], pins["original_parent_receipt"])
        and same(repair["delta"], pins["parent_repair_delta"])
        and same(repair["repair_peer"], pins["parent_repair_peer"])
        and same(pd["old_identity"], repair["old_rejected_source"])
        and same(pd["new_identity"], repair["source"])
        and same(pp["source"], repair["source"]) and same(pp["delta"], pins["parent_repair_delta"])
        and pp["status"] == "CLOSED_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING"
        and same(gd["old_source"], old_catalog["sources"][0]["source_identity"])
        and same(gd["new_source"], TARGETS[0]["source"])
        and same(gp["source"], TARGETS[0]["source"]) and same(gp["delta"], pins["gap_repair_delta"])
        and gp["status"] == "CLOSED_NARROW_DISTINCT_SOURCE_REVIEW_NATIVE_PENDING",
        "exact fresh-repair lineage changed")
    require(repair["retained_original_public_audits"] == old_catalog["sources"][1]["exact_ordered_audit_names"]
        and TARGETS[1]["audits"] == repair["retained_original_public_audits"] + repair["added_public_audits"]
        and len(TARGETS[1]["audits"]) == 11
        and same(repair["original_driver"], old_catalog["sources"][1]["imported_audit_source_identity"])
        and same(repair["current_driver"], CATALOG["sources"][1]["imported_audit_source_identity"])
        and same(pd["driver"]["new_identity"], repair["current_driver"])
        and same(pp["driver"], repair["current_driver"])
        and CATALOG["sources"][1]["imports"] == old_catalog["sources"][1]["imports"],
        "Bad retains ten original types and adds exactly the selected eleventh type")
    for old_source, new_source, operations, position, sequential in (
        (old_catalog["sources"][1]["full_source_utf8"], CATALOG["sources"][1]["full_source_utf8"], pd["spans"], "old_start", False),
        (old_catalog["sources"][0]["full_source_utf8"], CATALOG["sources"][0]["full_source_utf8"], gd["operations"], "start_utf16", True)):
        # Bad offsets refer to the original source; Gap offsets refer to each successive text.
        # Both records use UTF16 code units, not Python code-point offsets.
        raw = old_source.encode("utf-16-le")
        ordered = operations if sequential else sorted(operations, key=lambda x: x[position], reverse=True)
        for edit in ordered:
            start = 2 * edit[position]
            before, after = edit["before"].encode("utf-16-le"), edit["after"].encode("utf-16-le")
            require(raw[start:start + len(before)] == before, "exact repair old span changed")
            raw = raw[:start] + after + raw[start + len(before):]
        require(raw.decode("utf-16-le") == new_source, "complete exact repaired source changed")
    authority = {
        "schema": "FFBA_PRESERVED_INFRASTRUCTURE_ZERO_ENTRY_AUTHORITY_V1",
        "source": target["source"], "module": target["module"], "ordered_audits": target["audits"],
        "original_run_id": old_run, "original_job_id": old_job, "original_head": old_head,
        "original_binding_path": contract["original_global_path"],
        "original_binding_identity": pins["original_binding_4"], "original_binding_commit": contract["original_binding_commit"],
        "original_binding": binding, "original_create_file_arguments": args, "original_create_file_response": response,
        "original_single_added_file_commit": {
            "sha": commit["sha"], "parents": [p["sha"] for p in commit["parents"]],
            "file": {k: commit["files"][0][k] for k in ("filename", "status", "sha")}},
        "original_commit_verification_provenance": {
            "kind": "ORIGINAL_COMPLETE_CREATE_FILE_COMMIT_CAPTURE", "container": pins["original_creation_custody_4"],
            "original_create_file_success_container": pins["original_creation_custody_4"]},
        "original_owner_admission": {"status": "ACCEPTED_ORIGINAL_FOUR_SOURCE_ADMISSION",
            "parsed_raw_block": admission, "original_actual_authority": pins["original_actual_authority"]},
        "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
        "original_native_entries": 0, "zero_entry_evidence": pins,
        "zero_entry_control_flow": "EXACT_ORIGINAL_BLOCKED_ROW_PRECEDES_CHECK_TARGET_RESERVATION_AND_POPEN",
        "original_binding_run_id_preserved_as_string": True, "original_failure_status_preserved": True,
        "current_dependency_plan": current_plan, "recursive_continuation": False}
    require(len(authority) == 25, "continuation authority shape changed")
    validated = {source_ids[2]: authority}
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
            or set(available) != {p["module"] for p in PROVIDER_SPECS + WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1]}):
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
    if (old["source"] != CURRENT17_CONSUMED_TIMEOUT_SPEC["source"]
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
            or old["original_entry"]["binding_path"] != CURRENT17_CONSUMED_TIMEOUT_SPEC["consumed_current_entry_path"]
            or old["original_entry"]["binding"]["original_global_entry_path"] != CURRENT17_CONSUMED_TIMEOUT_SPEC["original_global_entry_path"]):
        raise RuntimeError("Consumed original bb74 timeout custody differs")
    checked(old["exact_source_utf8"].encode(), old["source"], "Consumed original bb74 source")
    checked(failed["stdout"].encode(), failed["stdout_identity"], "Original empty timeout stdout")
    checked(failed["stderr"].encode(), failed["stderr_identity"], "Original empty timeout stderr")
    if len(local_available) != 19:
        raise RuntimeError("Current17 accepted-copy join is not the exact nineteen-record qualification closure")
    return decoded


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
            or PROVIDERS["original_FULL_PASS_authority"] != MOD11_COPY_POLICY_PIN
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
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
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS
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
    require(PROVIDERS["count"] == 24
            and PROVIDERS["accepted_pairs"] == PROVIDER_SPECS
            and PROVIDERS["compiled_proof_providers"] == COMPILED_PROVIDER_SPECS,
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
    need(PART01_PROVIDER_SPEC in PROVIDERS["compiled_proof_providers"]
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
    need(spec in PROVIDERS["compiled_proof_providers"]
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


def validate_part03_original_pass():
    """Qualify Part03 after its accepted Part02 copied parent."""
    global PART03_COPY_VALIDATED
    PART03_COPY_VALIDATED = False
    if PART02_COPY_VALIDATED is not True:
        raise RuntimeError("H10 Part03 copy requires qualified Part02")
    records = validate_h10_current14_original_records()
    origin = validate_h10_current14_physical_copy(1, records)
    PART03_COPY_VALIDATED = True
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
    need(PROVIDERS["count"] == 24 and PROVIDERS["required_union"] == 24 and PROVIDERS["unused_providers"] == 0
         and PROVIDERS["compiled_proof_providers"] == COMPILED_PROVIDER_SPECS
         and COMPILED_PROVIDER_SPECS[-1] == p
         and PROVIDERS["accepted_pairs"] == op["accepted_pairs"]
         and COMPILED_PROVIDER_SPECS[:-1] == op["compiled_proof_providers"]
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



def validate_legacy_copy_catalog():
    if (PROVIDERS["schema"] != "P196_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_EXACT_COPY_CONTEXT_V1"
            or PROVIDERS["count"] != 24 or PROVIDERS["accepted_pairs"] != PROVIDER_SPECS
            or PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS or PROVIDERS["native_inline_providers"] != []
            or PROVIDERS["donors"] != [] or PROVIDERS["authorities"] != COPY_AUTHORITIES
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS + COMPILED_PROVIDER_SPECS]
            or PROVIDERS["required_union"] != 24 or PROVIDERS["unused_providers"] != 0):
        raise RuntimeError("Only the exact current twelve plus twelve qualified copied pairs are selected")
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
    for provider in COLLISION_COPIED_PROVIDERS[:1]:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Original collision proof copies are not topologically closed")
        available.add(provider["module"])
    validate_accepted_current17_copies(available)
    for provider in CURRENT17_COPIED_PROVIDERS[1:]:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Current17 accepted copies are not topologically closed")
        available.add(provider["module"])
    for provider, validator in ((MOD11_PROVIDER_SPEC, validate_mod11_original_pass),
                                (HISTORY_PROVIDER_SPEC, validate_history_original_pass),
                                (D434_PROVIDER_SPEC, validate_d434_original_pass),
                                (PART01_PROVIDER_SPEC, validate_part01_original_pass),
                                (PART02_PROVIDER_SPEC, validate_part02_original_pass),
                                (SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)):
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Accepted history copies are not topologically closed")
        validator()
        available.add(provider["module"])
    proof_edges = [{"module": p["module"], "dependency": i}
                   for p in COMPILED_PROVIDER_SPECS
                   for i in p["imports"] if i.startswith("P196.")]
    if (len(available) != 24 or len(proof_edges) != 15
            or PROVIDERS["project_edges"] != edges + proof_edges):
        raise RuntimeError("Exact twenty-four-provider source/object closure differs")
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
    for provider in COLLISION_COPIED_PROVIDERS[:1]:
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
    for provider in CURRENT17_COPIED_PROVIDERS[1:]:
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
    for provider, validator in ((MOD11_PROVIDER_SPEC, validate_mod11_original_pass),
                                (HISTORY_PROVIDER_SPEC, validate_history_original_pass),
                                (D434_PROVIDER_SPEC, validate_d434_original_pass),
                                (PART01_PROVIDER_SPEC, validate_part01_original_pass),
                                (PART02_PROVIDER_SPEC, validate_part02_original_pass),
                                (SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)):
        source = blob(provider["source"]["git_blob"])
        obj = blob(provider["object"]["git_blob"])
        origin = validator()
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"], origin))
    if len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24:
        raise RuntimeError("Exact canonical twelve plus twelve accepted proof copies are incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "ORIGINAL196_GAP_BAD_ATTACHMENT_KEYED_CURRENT24_PROVIDER_CONTEXT_V1",
        "accepted": 12, "owned_actual_PASS": 12, "native_inline_only": 0, "installed": restoration,
        "original_authorities": COPY_AUTHORITIES, "archive_donor_downloads": 0,
        "weighted_native_evidence": WEIGHTED_NATIVE_EVIDENCE_PINS,
        "weighted_transport_evidence": WEIGHTED_TRANSPORT_EVIDENCE_PINS,
        "accepted_factor_evidence": FACTOR_EVIDENCE_PINS,
        "collision_native_evidence": COLLISION_EVIDENCE_PINS,
        "collision_transport_evidence": COLLISION_TRANSPORT_EVIDENCE_PINS,
        "current17_original_and_transport_evidence": CURRENT17_EVIDENCE_PINS,
        "safe_original_and_physical_evidence": SAFE_EVIDENCE_PINS,
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
    })
    return restoration

def build_imported_audit(target):
    matches = [s for s in TARGET_SPECS if s["module"] == target["module"]]
    if len(matches) != 1 or target["module"] not in TYPED_DRIVER_SPECS:
        raise RuntimeError("Unselected history source imported driver")
    specification = matches[0]
    driver = TYPED_DRIVER_SPECS[target["module"]]
    if (target["source_identity"] != specification["source"]
            or target["audit_bindings"] != driver["bindings"]
            or target["expected_audit_count"] != len(specification["audits"])
            or target["expected_imported_audit_count"] != len(specification["imported_audits"])
            or target["exact_ordered_audit_names"] != specification["audits"]
            or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]
            or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != []
            or target["imported_audit_source_utf8"] != driver["text"]
            or target["imported_audit_source_identity"] != driver["identity"]):
        raise RuntimeError("Exact source-author public-type driver differs")
    checked(driver["text"].encode(), driver["identity"], "Exact history public-type and axiom driver")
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
            or M["repository_api_mutations"] != 0 or M["maximum_artifacts"] != 16
            or M["root_binding_policy"] != "ROOT_CONNECTOR_CREATE_ONLY_FILE_ACTUAL_RUN_ATTEMPT_HEAD_JOB_MANIFEST_SOURCE"
            or M["root_binding_wait_seconds"] != 600 or M["root_binding_max_polls"] != 20):
        raise RuntimeError("Read-only source-entry/preservation policy differs")
    if (M["unentered_original_admissions"] != [] or tuple(M["excluded_prior_source_ids"]) != EXCLUDED_PRIOR_SOURCES
            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX
            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX
            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY
            or M["prior_source_current_disposition"] != "THREE_FRESH_SUBJECTS_ONE_ORIGINAL_HELD_ATTACHMENT_CURRENT24"):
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact Gap Bad held attachment and keyed catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact twenty-four-provider copy catalog")
    if CATALOG["schema"] != "P196_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 4 or len(TARGET_SPECS) != 4:
        raise RuntimeError("Exactly three fresh and one held history source are selected")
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
                or target["predecessor"] != specification["predecessor"]
                or target["full_imported_type_assertions"] != specification["full_imported_type_assertions"]
                or target["full_topological_sequence"] != index):
            raise RuntimeError("Exact fresh source/audit/scope/order changed")
        if source["git_blob"] in CONTINUED_SOURCES:
            if (index != 3 or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                    or target["original_catalog_sequence"] != 4 or target["native_entries_at_preparation"] != 0):
                raise RuntimeError("Only original target4 may use current target3 first-entry continuation")
        elif (index not in (1, 2, 4) or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"
                or target["original_catalog_sequence"] is not None or target["native_entries_at_preparation"] != 0):
            raise RuntimeError("Fresh Gap Bad or keyed source has an unreviewed entry kind")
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
        diagnostic_lines = [{"line": i + 1, "text": line}
                            for i, line in enumerate(target["full_source_utf8"].splitlines())
                            if re.match(r"^\s*#(?:eval|reduce|check)\b", line)]
        diagnostic = SOURCE_DIAGNOSTICS["sources"][index - 1]
        if (target["diagnostics"] != diagnostic or diagnostic["source"] != source
                or len(diagnostic["lines"]) != [0, 0, 6, 0][index - 1]
                or diagnostic_lines != diagnostic["positions"]
                or [row["text"] for row in diagnostic_lines] != diagnostic["lines"]
                or any(not line.startswith("#check ") for line in diagnostic["lines"])):
            raise RuntimeError("Only the exact six attachment diagnostic lines are permitted")
        target.update(source=source, source_utf8=target["full_source_utf8"],
                      audits=target["exact_ordered_audit_names"],
                      imported_audits=target["exact_ordered_imported_audit_names"],
                      max_original_compiler_entries=1)
        SOURCE_BYTES[module] = data
        seen_modules.add(module)
        seen_sources.add(source["git_blob"])
    if tuple(t["source"]["git_blob"] for t in TARGETS) != TARGET_SOURCES:
        raise RuntimeError("Exact selected source sequence differs")
    expected_edges = SELECTED_DEPENDENCY_EDGES
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [1, 11, 2, 5]
            or CATALOG["full_imported_type_vector"] != [1, 11, 2, 6]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact two-selected-edge policy or nineteen ordered audits differ")
    if not all(os.environ.get(k) for k in ("ACTIONS_RUNTIME_TOKEN", "ACTIONS_RESULTS_URL", "FFBA_NODE_BINARY")):
        raise RuntimeError("Reviewed Node-action artifact runtime is absent")
    if (CONTINUED_SOURCES != ("b832173d2245d747840f2706c2589c1295170d18",)
            or ZERO_ENTRY_POLICY["continued_target_indices"] != [3]
            or ZERO_ENTRY_POLICY["fresh_target_indices"] != [1, 2, 4]
            or M["zero_entry_continuation_policy_identity"] != ZERO_ENTRY_POLICY_PIN):
        raise RuntimeError("Only the exact reviewed held attachment continuation is selected")
    validate_zero_entry_evidence()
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
        "source_commit": HEAD, "targets": 4, "inline_audits": 19, "imported_audits": 19,
        "accepted": 12, "owned_PASS": 12, "native_inline_only": 0,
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
    name = "original196-gap-bad-repair-attachment-continuation-current24-artifact-only-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_CURRENT_TWELVE_PLUS_ELEVEN_HISTORY_OBSTRUCTION_COPY_ONLY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 12, "original_FULL_PASS_providers": 11,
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
        or path == "/contents/"+CONTINUATION_PREFIX+"/b832173d2245d747840f2706c2589c1295170d18.json?ref=main"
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
    if (block.get("schema") != "FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1"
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
    if len(INITIAL_PROVIDER_MODULES) != 24:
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
        CONTROL_STAGE = "EXACT_TWENTY_FOUR_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_EXACT_ORIGINAL_RUN_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "ORIGINAL_THREE_FRESH_AND_ONE_HELD_ATTACHMENT_CHECKS"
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
