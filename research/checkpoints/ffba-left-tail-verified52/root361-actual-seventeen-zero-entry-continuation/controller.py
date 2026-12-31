#!/usr/bin/env python3
"""One fresh actual17 collar and five exact zero-entry continuations with311 original accepted copies.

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
PREFIX = "research/checkpoints/ffba-left-tail-verified52/root361-actual-seventeen-zero-entry-continuation"
BRANCH = "main"
RUN = os.environ["GITHUB_RUN_ID"]
HEAD = os.environ["GITHUB_SHA"]
TOKEN = os.environ["GITHUB_TOKEN"]
ROOT = Path(os.environ["RUNNER_TEMP"]) / ("ffba-actual-seventeen-zero-entry-continuation-" + RUN)
EVIDENCE = ROOT / "evidence"
CONTEXT = ROOT / "context"
PACKAGES = ROOT / "artifact_packages"
METADATA = ROOT / "compact_metadata"
for directory in (EVIDENCE, CONTEXT, PACKAGES, METADATA):
    directory.mkdir(parents=True, exist_ok=False)
PASS = "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"
OWNER_ANCHOR = 8211901373
CLAIM_MARKER = "FFBA_ACTUAL_SEVENTEEN_ZERO_ENTRY_CONTINUATION_HOSTED_RESERVED"
TARGET_SOURCES = ("edcce14e0af076c2d5d8c876a9251729c6516537", "d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a")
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
)
EXCLUDED_PRIOR_SOURCES = ("ff757ba480beff4a76ad03a2d6b368e235f6de9e", "fa94213c3d10530f50330b157349c529443bee13", "47b6f6b82d4592663ee8cc3f77b71cac7a3880d3", "6ab2122ed38cae13d168bf7dceae145031444ab2", "8fb982b7b529e596c9efcbb042e1ebdc06c38f2a", "fe56594243e8da4d78bed368abf4e62a2c21c65b", "819d42ea27ccca785917dab9d58b7ce9973a7a41", "332ee5edce5b6a054738fc04c453872647254d3a", "dbe843ed77be6b1cf5a6aa39140c39296903728d", "14f2f968569289ecee9c3d7423af3b1202bdf4fe", "7698d0102016762e108876bf461522e678d01196", "b4308dea1e8d7f2cb9670c5a7fd265fa1108179b", "73569257c839bbec34b0392efc60f2dc3aa2ffc9", "9670e96b77b167c676142e515e626a68fd6b5786", "eb6a79ca2f6e12fbda09b97a0380e5ad55a7f49a", "bcdf157c85229fc2f93a9371c5d486a067c04837", "4244ed58705cab7c03e24a925dfb15fed7eb4abb", "e2e5036fcf38e72a14695630be909e2f9d610c3c", "737a86354873ae494fc0e5ee69defa255f7d1359", "d9a5d7fac25cf2d4aebade2faa835c77773fa02a", "304395ef5adab529319ebdc8ffaa0dccfe9497ea", "b6801715aaa302bda2ee833019933f91a83f0810", "6d2f8ab57a4ade820b9c3834fbdb592385b6d021", "aaac7deb63d005a9235316c82f2adcf680439c60", "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3", "c16149178a2a264ba17b444c96318e295481724e", "6e00d0a1bd535bd72147559d2204b67092647eba", "eb4d972dfdb2f22741bf7ad45c9206db0a9c860b", "47a59a2b37cc479eb0ec30cf37f416baad8759e7", "dfd49c523e2e5d0107f48fcbcd4050a67768ba7f", "eca14304955da1a39155a9e24ccc9684818708a3", "4b62b35d2a8b20324dfdd12865a4c901c5ed7f4c", "5e2690f4d5ac765f84b5578a0d911d3c63446b63")
ROOT_BINDINGS = {}
ZERO_ENTRY_AUTHORITIES = {}
ZERO_ENTRY_CONTROLLER_BYTES = None
CONTINUED_SOURCES = ("d94580f2fe56d20132962fc08a72745f004ffe13", "6fed135d1314f574562b7ccf6e09a63568a85221", "5110fb8ccc79ad18f9d7c4007be689e5e12021e2", "3a45701c54ebb8201a4501f3983a273109fb53cd", "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a")
CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"
GLOBAL_ENTRY_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entries"
ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"
ROOT_ADMISSION_END = "<!-- /FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"
LIVE_ANCHOR_BODY = ""
RUN_METADATA = None
ACTUAL_JOB = None
CONTROL_STAGE = "INITIALIZATION"
FRAME_BYTES = 0
TARGET_SPECS = [
{
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"source": {
"bytes": 53856,
"sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
"git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates"
],
"audits": [
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase64_phase68_forced_twelve",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_high_head_cases",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_eighteen_state_eight_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_phase64_returning_trace"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"predecessor": {
"bytes": 53373,
"git_blob": "5e2690f4d5ac765f84b5578a0d911d3c63446b63",
"sha256": "d740ddd93eaa78d68c087ce4644c66f878ad7d9a3d64411a92c0f340b26272be"
}
},
{
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
"source": {
"bytes": 16453,
"git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13",
"sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources"
],
"audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_zero_impossible",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_positive"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"predecessor": None
},
{
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
"source": {
"bytes": 20156,
"git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221",
"sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive"
],
"audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenLateRecurrence.phase53_seventeen_positive_late_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"predecessor": None
},
{
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
"source": {
"bytes": 2630,
"git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
"sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence"
],
"audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_recurrence_third_zero",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_four_row_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"predecessor": None
},
{
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenSecondPositive",
"source": {
"bytes": 8789,
"git_blob": "3a45701c54ebb8201a4501f3983a273109fb53cd",
"sha256": "19c570bfef4eba203f85929270f1564a4baa3a2f9f16584f460f6e18f91ffe49"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence"
],
"audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenSecondPositive.phase53_seventeen_recurrence_second_positive",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenSecondPositive.phase53_seventeen_two_row_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"predecessor": None
},
{
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree",
"source": {
"bytes": 10760,
"git_blob": "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a",
"sha256": "cb3ae5947fe3ae8862771aedf971b72f9bf891f8e0bd7d7c04b8131de54d19fb"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced"
],
"audits": [
"UniformCapLeftTailDynamics.PhaseSixtyOneThirteenStateThree.phase61_thirteen_state_three_reverse_one_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyOneThirteenStateThree.phase61_thirteen_state_three_reverse_zero"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"predecessor": None
}
]
ZERO_ENTRY_POLICY = {
"schema": "FFBA_ACTUAL17_FIVE_BLOCKED_FIRST_ENTRY_POLICY_V1",
"original_run_id": "53040876341",
"original_job_id": 164239728572,
"original_attempt": 1,
"original_head": "64c1960ec06751302d929fbed82a925be10776b8",
"original_workflow_id": 476101647,
"original_workflow_path": ".github/workflows/ffba-root361-actual-seventeen-six-source-artifact-only.yml",
"original_job_name": "FFBA actual-seventeen six-source artifact-only",
"original_owner_anchor": 8211901373,
"original_claim_marker": "FFBA_ACTUAL_SEVENTEEN_SIX_SOURCE_ARTIFACT_ONLY_HOSTED_RESERVED",
"original_checkpoint": "5300ed05e4633db5e495bdf8a6cfe5f2ce039e39",
"original_log": {
"bytes": 525630,
"sha256": "a7029b70554a24c1e37bac29374b339db41f413ff7a0f5bb09d752a7ebb1f559",
"git_blob": "c67a07d11154a72a8a0ea79d2d094c2e75cca0ac"
},
"original_binding_schema": "FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",
"original_admission_schema": "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1",
"original_admission_begin": "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->",
"original_admission_end": "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->",
"current_binding_schema": "FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1",
"current_admission_schema": "FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1",
"continuation_receipt_schema": "FFBA_ACTUAL17_ORIGINAL_ZERO_ENTRY_CONTINUATION_TARGET_V1",
"continuation_entry_schema": "FFBA_ROOT_CREATE_FILE_ACTUAL17_CONTINUATION_READBACK_V1",
"authority_rule": "ROOT_FROZEN_EXACT_CURRENT_POLICY_PLUS_DISTINCT_CREATE_ONLY_CURRENT_RUN_AUTHORITY; ORIGINAL_TERMINAL_ADOPTION_ALONE_DOES_NOT_AUTHORIZE_ENTRY",
"original_terminal_adoption_qualification": "No automatic continuation or modification of original authority is granted by this adoption. A separately reviewed exact-zero-entry first-compilation scope is being prepared under the user's current instruction; no such run is activated here.",
"pins": {
"original_manifest": {
"bytes": 55915,
"sha256": "075a83d974f531718818f67b07a0f012d2024e080edbdec6d4cec087eada7776",
"git_blob": "ffdc31fb5f62ffc2c36a86062d1438eafd0e714d"
},
"original_controller": {
"bytes": 141332,
"sha256": "f633d5c5bf867c60f4ac4fffaa366e5a439cb7cba40adb82b33b8041ee040c83",
"git_blob": "ea2ed397b1c16c8471f1ba1a18313ea99485f330"
},
"original_source_catalog": {
"bytes": 152913,
"sha256": "388f7e9d88d9fbe939c6446e2f96863bb47be2dec4f491b80182b92ccd3ebfb7",
"git_blob": "65b78c93f28da88739a81ddf0f3843c98f034afe"
},
"original_provider_catalog": {
"bytes": 333941,
"sha256": "91a93c9b0be0779f7f5ac8c0796591e4968bf2e7ea839b98748b80f8bd8312d2",
"git_blob": "9d985de81df57033117c4b56919c5ba1a19597bb"
},
"terminal_summary": {
"bytes": 23648,
"sha256": "09cd77e00a3150d14639daa31101b675142d3e699c3fd583ecd9c77dc8a21683",
"git_blob": "ee897e0eaa2db384fc8ecce09d8113cde33dd75c"
},
"terminal_metadata": {
"bytes": 68273,
"sha256": "3017e48b8575df1c67100501309ba55487f31650bbdfe61e3053002ae8a214a0",
"git_blob": "7d1960242ec89836361806d8befc97d12acb733e"
},
"original_custody": {
"bytes": 547219,
"sha256": "7adbe891eb63a28a7736a0991e5dbf4d5b0f9129cb2a8d5706a9605e5875b86a",
"git_blob": "2203a692d8ef21bdfdde875444db91c1802f1c2d"
},
"adoption": {
"bytes": 8568,
"sha256": "d9f7323692879571e9921baca7b345a0ebe2ee7574267b3700267804076bb7a6",
"git_blob": "ff889141751fe7c9b889d05b912db9fec290bdcd"
},
"frame_index": {
"bytes": 28630,
"sha256": "c784855b343cee644a918c64781dce0f1a59581081fee9b767703df6836157ed",
"git_blob": "ff3992ca03fd1ee8414e7b2c26d299f3be1b6b35"
},
"original_rejected_receipt": {
"bytes": 75648,
"sha256": "c088053683cb306b97ab86787d89b5d175a15e40122f8d82b91378345fb5c566",
"git_blob": "25c76206db2b737a445851cb8e7849e07f211e3d"
}
},
"source_contracts": [
{
"original_target_index": 2,
"current_target_index": 2,
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
"source": {
"bytes": 16453,
"git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13",
"sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources"
],
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_zero_impossible",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_positive"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"original_summary_row": {
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
"source": {
"bytes": 16453,
"git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13",
"sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358"
},
"status": "UNENTERED_BLOCKED",
"verification_status": None,
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"expected_public_theorem_audits": 2,
"expected_imported_axiom_reports": 2,
"expected_existing_api_type_checks": [

],
"invocations": 0,
"record_path": "targets/target002.json",
"blocked_by": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced"
],
"original_entry": None
},
"original_summary_record": {
"container": {
"bytes": 23648,
"sha256": "09cd77e00a3150d14639daa31101b675142d3e699c3fd583ecd9c77dc8a21683",
"git_blob": "ee897e0eaa2db384fc8ecce09d8113cde33dd75c"
},
"json_pointer": "/targets/1",
"kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"
},
"original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/d94580f2fe56d20132962fc08a72745f004ffe13.json",
"original_binding_identity": {
"bytes": 5591,
"sha256": "486c38db3303b669b61438a668c443d3b02195a76b358e8054490fd00666b79d",
"git_blob": "283f5336ef5fc5d717ce80c1ca07f4b50b678e28"
},
"original_binding_commit": "567c3a9e2c096e610275c3e114dfe3c7cbe85c71",
"original_binding_parent": "3b3f8bb0d6f04eb8c873876bd9c0f6753a4021a0",
"proposed_once_only_continuation_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/d94580f2fe56d20132962fc08a72745f004ffe13.json",
"original_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"source": {
"bytes": 53373,
"git_blob": "5e2690f4d5ac765f84b5578a0d911d3c63446b63",
"sha256": "d740ddd93eaa78d68c087ce4644c66f878ad7d9a3d64411a92c0f340b26272be"
},
"target_index": 1,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase64_phase68_forced_twelve",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_high_head_cases",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_eighteen_state_eight_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_phase64_returning_trace"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
},
{
"kind": "COPIED_EXACT_PROVIDER",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources",
"source": {
"bytes": 13530,
"git_blob": "953cb5938c737e0cbaf2b3f99dc378c74113659c",
"sha256": "f5b76cfe31967c5adb15e88245594a7103f6672c74313293b7962dac2d496740"
},
"object": {
"bytes": 6356176,
"git_blob": "01969c527c2956e09599ac489af104668d87d824",
"sha256": "3e6750c6ad8265545e5868a0532cc6fcbfce4bbfc8edc83b4d875467c996efad"
}
}
],
"current_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"source": {
"bytes": 53856,
"sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
"git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
},
"target_index": 1,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase64_phase68_forced_twelve",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_high_head_cases",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_eighteen_state_eight_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_phase64_returning_trace"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
},
{
"kind": "COPIED_EXACT_PROVIDER",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources",
"source": {
"bytes": 13530,
"git_blob": "953cb5938c737e0cbaf2b3f99dc378c74113659c",
"sha256": "f5b76cfe31967c5adb15e88245594a7103f6672c74313293b7962dac2d496740"
},
"object": {
"bytes": 6356176,
"git_blob": "01969c527c2956e09599ac489af104668d87d824",
"sha256": "3e6750c6ad8265545e5868a0532cc6fcbfce4bbfc8edc83b4d875467c996efad"
}
}
],
"original_native_entries": 0,
"maximum_total_source_native_entries": 1,
"recursive_continuation": False
},
{
"original_target_index": 3,
"current_target_index": 3,
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
"source": {
"bytes": 20156,
"git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221",
"sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive"
],
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenLateRecurrence.phase53_seventeen_positive_late_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"original_summary_row": {
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
"source": {
"bytes": 20156,
"git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221",
"sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5"
},
"status": "UNENTERED_BLOCKED",
"verification_status": None,
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"expected_public_theorem_audits": 1,
"expected_imported_axiom_reports": 1,
"expected_existing_api_type_checks": [

],
"invocations": 0,
"record_path": "targets/target003.json",
"blocked_by": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive"
],
"original_entry": None
},
"original_summary_record": {
"container": {
"bytes": 23648,
"sha256": "09cd77e00a3150d14639daa31101b675142d3e699c3fd583ecd9c77dc8a21683",
"git_blob": "ee897e0eaa2db384fc8ecce09d8113cde33dd75c"
},
"json_pointer": "/targets/2",
"kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"
},
"original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/6fed135d1314f574562b7ccf6e09a63568a85221.json",
"original_binding_identity": {
"bytes": 4795,
"sha256": "64379ff8d98d68b5bd1207bac64b60a98470ea781c146e3a43f1fcef5ea4f53b",
"git_blob": "ef36ae6d9cbc39fd51aa5f267ce979af589ce962"
},
"original_binding_commit": "76a369132b542cd063fc6b42825b04aa8d6f7b5f",
"original_binding_parent": "567c3a9e2c096e610275c3e114dfe3c7cbe85c71",
"proposed_once_only_continuation_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/6fed135d1314f574562b7ccf6e09a63568a85221.json",
"original_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
"source": {
"bytes": 16453,
"git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13",
"sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358"
},
"target_index": 2,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_zero_impossible",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_positive"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"current_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
"source": {
"bytes": 16453,
"git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13",
"sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358"
},
"target_index": 2,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_zero_impossible",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFollowingPositive.phase53_seventeen_following_positive"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"original_native_entries": 0,
"maximum_total_source_native_entries": 1,
"recursive_continuation": False
},
{
"original_target_index": 4,
"current_target_index": 4,
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
"source": {
"bytes": 2630,
"git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
"sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence"
],
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_recurrence_third_zero",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_four_row_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"original_summary_row": {
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
"source": {
"bytes": 2630,
"git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
"sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967"
},
"status": "UNENTERED_BLOCKED",
"verification_status": None,
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"expected_public_theorem_audits": 2,
"expected_imported_axiom_reports": 2,
"expected_existing_api_type_checks": [

],
"invocations": 0,
"record_path": "targets/target004.json",
"blocked_by": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence"
],
"original_entry": None
},
"original_summary_record": {
"container": {
"bytes": 23648,
"sha256": "09cd77e00a3150d14639daa31101b675142d3e699c3fd583ecd9c77dc8a21683",
"git_blob": "ee897e0eaa2db384fc8ecce09d8113cde33dd75c"
},
"json_pointer": "/targets/3",
"kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"
},
"original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/5110fb8ccc79ad18f9d7c4007be689e5e12021e2.json",
"original_binding_identity": {
"bytes": 4787,
"sha256": "228c9ee5aaeda32ba4089e10089d21ab1d1a5add93c13b5b6013d8b9238127c5",
"git_blob": "26cb204f255cfa90a26472464788aba527b8a1a3"
},
"original_binding_commit": "81308bb659f4d43840903c576355c13fec8367ba",
"original_binding_parent": "76a369132b542cd063fc6b42825b04aa8d6f7b5f",
"proposed_once_only_continuation_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/5110fb8ccc79ad18f9d7c4007be689e5e12021e2.json",
"original_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
"source": {
"bytes": 20156,
"git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221",
"sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5"
},
"target_index": 3,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenLateRecurrence.phase53_seventeen_positive_late_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"current_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
"source": {
"bytes": 20156,
"git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221",
"sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5"
},
"target_index": 3,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenLateRecurrence.phase53_seventeen_positive_late_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"original_native_entries": 0,
"maximum_total_source_native_entries": 1,
"recursive_continuation": False
},
{
"original_target_index": 5,
"current_target_index": 5,
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenSecondPositive",
"source": {
"bytes": 8789,
"git_blob": "3a45701c54ebb8201a4501f3983a273109fb53cd",
"sha256": "19c570bfef4eba203f85929270f1564a4baa3a2f9f16584f460f6e18f91ffe49"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence"
],
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenSecondPositive.phase53_seventeen_recurrence_second_positive",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenSecondPositive.phase53_seventeen_two_row_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"original_summary_row": {
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenSecondPositive",
"source": {
"bytes": 8789,
"git_blob": "3a45701c54ebb8201a4501f3983a273109fb53cd",
"sha256": "19c570bfef4eba203f85929270f1564a4baa3a2f9f16584f460f6e18f91ffe49"
},
"status": "UNENTERED_BLOCKED",
"verification_status": None,
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"expected_public_theorem_audits": 2,
"expected_imported_axiom_reports": 2,
"expected_existing_api_type_checks": [

],
"invocations": 0,
"record_path": "targets/target005.json",
"blocked_by": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence"
],
"original_entry": None
},
"original_summary_record": {
"container": {
"bytes": 23648,
"sha256": "09cd77e00a3150d14639daa31101b675142d3e699c3fd583ecd9c77dc8a21683",
"git_blob": "ee897e0eaa2db384fc8ecce09d8113cde33dd75c"
},
"json_pointer": "/targets/4",
"kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"
},
"original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/3a45701c54ebb8201a4501f3983a273109fb53cd.json",
"original_binding_identity": {
"bytes": 4902,
"sha256": "bf8399338178d6d7bc02c4fbf4b4f3462d573915359c4adb0e115407dca038aa",
"git_blob": "b5e8d4e465cbd0e19f2e221ab60c5e9e0388c6d9"
},
"original_binding_commit": "309f4cd83d27ca0075b79995e36fe2f8ee298c46",
"original_binding_parent": "81308bb659f4d43840903c576355c13fec8367ba",
"proposed_once_only_continuation_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/3a45701c54ebb8201a4501f3983a273109fb53cd.json",
"original_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
"source": {
"bytes": 2630,
"git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
"sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967"
},
"target_index": 4,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_recurrence_third_zero",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_four_row_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"current_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
"source": {
"bytes": 2630,
"git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2",
"sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967"
},
"target_index": 4,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_recurrence_third_zero",
"UniformCapLeftTailDynamics.PhaseFiftyThreeSeventeenFourRowRecurrence.phase53_seventeen_four_row_recurrence"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"original_native_entries": 0,
"maximum_total_source_native_entries": 1,
"recursive_continuation": False
},
{
"original_target_index": 6,
"current_target_index": 6,
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree",
"source": {
"bytes": 10760,
"git_blob": "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a",
"sha256": "cb3ae5947fe3ae8862771aedf971b72f9bf891f8e0bd7d7c04b8131de54d19fb"
},
"imports": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced"
],
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseSixtyOneThirteenStateThree.phase61_thirteen_state_three_reverse_one_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyOneThirteenStateThree.phase61_thirteen_state_three_reverse_zero"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"original_summary_row": {
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenStateThree",
"source": {
"bytes": 10760,
"git_blob": "b4e956ef58b3f8b66156ba3dfb539782f4efdc1a",
"sha256": "cb3ae5947fe3ae8862771aedf971b72f9bf891f8e0bd7d7c04b8131de54d19fb"
},
"status": "UNENTERED_BLOCKED",
"verification_status": None,
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"proof_claim": "EXACT_ORDERED_AUDITED_THEOREMS_ONLY",
"expected_public_theorem_audits": 2,
"expected_imported_axiom_reports": 2,
"expected_existing_api_type_checks": [

],
"invocations": 0,
"record_path": "targets/target006.json",
"blocked_by": [
"P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced"
],
"original_entry": None
},
"original_summary_record": {
"container": {
"bytes": 23648,
"sha256": "09cd77e00a3150d14639daa31101b675142d3e699c3fd583ecd9c77dc8a21683",
"git_blob": "ee897e0eaa2db384fc8ecce09d8113cde33dd75c"
},
"json_pointer": "/targets/5",
"kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"
},
"original_global_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/b4e956ef58b3f8b66156ba3dfb539782f4efdc1a.json",
"original_binding_identity": {
"bytes": 5028,
"sha256": "1e3b3e101851d0fd2b142678f583fbd744560972db66453f64cba01bdccad59f",
"git_blob": "d310ebb55759b726abb078e2665484dbb7b986da"
},
"original_binding_commit": "e0a27d8bd72d4f05205d315c6155c7d5eb8ca60a",
"original_binding_parent": "309f4cd83d27ca0075b79995e36fe2f8ee298c46",
"proposed_once_only_continuation_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/b4e956ef58b3f8b66156ba3dfb539782f4efdc1a.json",
"original_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"source": {
"bytes": 53373,
"git_blob": "5e2690f4d5ac765f84b5578a0d911d3c63446b63",
"sha256": "d740ddd93eaa78d68c087ce4644c66f878ad7d9a3d64411a92c0f340b26272be"
},
"target_index": 1,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase64_phase68_forced_twelve",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_high_head_cases",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_eighteen_state_eight_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_phase64_returning_trace"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"current_dependency_plan": [
{
"kind": "PLANNED_EARLIER_FRESH_TARGET",
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"source": {
"bytes": 53856,
"sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
"git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
},
"target_index": 1,
"ordered_audits": [
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase64_phase68_forced_twelve",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_high_head_cases",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_eighteen_state_eight_impossible",
"UniformCapLeftTailDynamics.PhaseSixtyFiveTwelveForced.phase61_phase64_returning_trace"
],
"verification_scope": "PUBLIC_THEOREM_AUDITS",
"required_status": "REQUIRE_FULL_PASS",
"object_resolution": "CAPTURED_AND_REVALIDATED_BEFORE_CONSUMER_LOCAL_ENTRY"
}
],
"original_native_entries": 0,
"maximum_total_source_native_entries": 1,
"recursive_continuation": False
}
],
"original_entry_invariant_functions": {
"run_cohort": {
"bytes": 797,
"sha256": "1db0ecca495a5eec371b8b920e98fb831190602ec2fd716907dcd57bdf5c0866",
"git_blob": "2015e9d3f24a379edb6ccc87081b0f9ec7931538"
},
"record_unentered": {
"bytes": 1323,
"sha256": "3a063b7488433f29ac7010c112612f92f73a7a0b22b37224711d1b69f80d2948",
"git_blob": "dbcba05f4ca36efc9955988a46ad30e3947e9929"
},
"finish_unentered": {
"bytes": 434,
"sha256": "c083e722f96e1ac4926cfa83a8c48065c3b920c7ae572aa6d7f1e1b0a22efb1b",
"git_blob": "38b5e14681b1760926633283d3ded66beb532ca1"
},
"check_target": {
"bytes": 7370,
"sha256": "3833ac043bb0f03b3926351dd18e493582930d74e4f2a906d7429eda376c0461",
"git_blob": "94ee712fe1f0215bfe0ec85a88837e5d5a4575e4"
},
"current_summary": {
"bytes": 2202,
"sha256": "75bd0e2221aa648c590a67be22be32f5deef994d508ca5269e6155a20f2b0fca",
"git_blob": "282a93c4625adf875977a4feebfded7968ab2318"
},
"run_process": {
"bytes": 1763,
"sha256": "03eda964344db33089347854b6352871e99150d80215efe92420cb6d3396897b",
"git_blob": "dd4b1e9e8da2daae67f60cedee3decfcb7a5946f"
},
"collect_incomplete_target": {
"bytes": 1935,
"sha256": "31312de92f2827c8819ce12533165ad1c4e1560ccea88b5fd3866099824eaed6",
"git_blob": "81e3a7e0fb05fe29a985f24b5f59263297569dd3"
},
"main": {
"bytes": 3630,
"sha256": "2ebaf0692a4f203b5def0ba4c6b23912af833170dd0f2e108cb0293bb59238a1",
"git_blob": "6d025401f82a97f5ad9dc3f7a407c0c0a9265e4c"
}
},
"fresh_collar": {
"module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"source": {
"bytes": 53856,
"sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
"git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
},
"predecessor": {
"bytes": 53373,
"git_blob": "5e2690f4d5ac765f84b5578a0d911d3c63446b63",
"sha256": "d740ddd93eaa78d68c087ce4644c66f878ad7d9a3d64411a92c0f340b26272be"
},
"independent_peer": {
"bytes": 7946,
"sha256": "a5fc869363b43b87ab23a1c47ea98fa4355e450a579e9479dd0e514008928284",
"git_blob": "925802db98122144bac734a4b13f52b27e8da2cf"
},
"source_api": {
"bytes": 744776,
"sha256": "dd514af05fc67e30499d7cdf710764797cfb37efc940ac865f8cf971e2a405bd",
"git_blob": "13a3d205f57be21f227ccf618dbcfc55a84533c3"
},
"source_delta": {
"bytes": 57558,
"sha256": "d2e8a405e373091c4293120c2f39a6c237e538fd33353d03b1bd30fb5430e46d",
"git_blob": "a4a5a9c1650d3d5d56dde38ca29c03e52b06aa7c"
},
"same_public_contracts": True,
"old_source_consumed_excluded": True
},
"selected_dependency_overlay": {
"old_source": {
"bytes": 53373,
"git_blob": "5e2690f4d5ac765f84b5578a0d911d3c63446b63",
"sha256": "d740ddd93eaa78d68c087ce4644c66f878ad7d9a3d64411a92c0f340b26272be"
},
"new_source": {
"bytes": 53856,
"sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
"git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
},
"only_direct_consumers": [
2,
6
],
"same_module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
"all_other_selected_sources_unchanged": True
},
"fresh_target_indices": [
1
],
"continued_target_indices": [
2,
3,
4,
5,
6
],
"copied_providers": 311,
"donors": 1,
"target_count": 6,
"total_ordered_audits": 13,
"accepted_provider_compiles": 0,
"accepted_provider_replays": 0,
"old_global_file_overwrites": 0,
"maximum_continuation_claims_per_source": 1,
"recursive_continuation": False,
"old_run_retry": False,
"per_native_guard_metadata_seconds": 60
}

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


def validate_root_file_owned_entry(provider, receipt, runtime):
    route, _ = pinned_json(provider["root_file_copy_route"], "Original V1 dd0 copy route")
    custody, _ = pinned_json(provider["root_creation_custody"], "Original Root V1 create-file custody")
    terminal, _ = pinned_json(provider["original_terminal_metadata"], "Original terminal run metadata")
    adoption, _ = pinned_json(provider["root_native_adoption"], "Original distinct Root result adoption")
    original_manifest, _ = pinned_json(provider["original_manifest"], "Original V1 frozen manifest")
    binding, binding_raw = pinned_json(provider["original_binding_identity"], "Original V1 binding bytes")
    if (route["schema"] != "FFBA_ROOT_BOUND_ORIGINAL_OBJECT_COPY_ROUTE_V1"
            or route["status"] != "ORIGINAL_THREE_GATE_PASS_COPY_ONLY_NO_REPLAY"
            or route["module"] != provider["module"] or route["imports"] != provider["imports"]
            or route["receipt"] != provider["receipt"] or route["source"] != provider["source"]
            or route["object"] != provider["object"] or route["original_entry"] != receipt["original_entry"]
            or route["compile_carrier"] != receipt["compile_carrier"]
            or route["result_carrier"] != receipt["final_carrier"]
            or route["runtime_integrity_before"] != receipt["runtime_integrity_before"]
            or route["runtime_integrity_after"] != receipt["runtime_integrity_after"]
            or route["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
            or route["inline_reports"] != provider["recorded_audit_reports"]
            or route["imported_reports"] != provider["recorded_imported_audit_reports"]
            or route["runtime_leaf"]["identity"] != provider["runtime_receipt"]
            or route["original_binding_file"]["identity"] != provider["original_binding_identity"]):
        raise RuntimeError("Original V1 dd0 source/object/receipt/copy route differs")
    original = route["original"]
    if (original["run_id"] != provider["original_run_id"] or original["attempt"] != 1
            or original["head"] != provider["original_head"]
            or original["job_id"] != provider["original_job_id"]
            or original["manifest"] != provider["original_manifest"]
            or original["controller"] != provider["original_controller"]
            or original["root_creation_custody"] != provider["root_creation_custody"]
            or original["root_terminal_metadata"] != provider["original_terminal_metadata"]
            or original["root_adoption"] != provider["root_native_adoption"]
            or original["run_status"] != "completed" or original["run_conclusion"] != "failure"
            or original["sole_job_status"] != "completed" or original["sole_job_conclusion"] != "failure"):
        raise RuntimeError("Original V1 dd0 run/custody or literal overall failure differs")
    if (original_manifest["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original_manifest["runtime"] != PINNED_RUNTIME
            or original_manifest["checker"] != PINNED_CHECKER
            or original_manifest["limits"] != PINNED_LIMITS
            or original_manifest["standard_object_catalog"] != M["standard_object_catalog"]
            or original_manifest["controller_identity"] != provider["original_controller"]
            or original_manifest["source_catalog"] != original["source_catalog"]
            or original_manifest["provider_catalog"] != original["provider_catalog"]):
        raise RuntimeError("Original V1 frozen runtime/controller/catalog contract differs")
    entry = receipt["original_entry"]
    path = GLOBAL_ENTRY_PREFIX + "/" + provider["source"]["git_blob"] + ".json"
    if (binding != entry["binding"] or entry["binding_identity"] != provider["original_binding_identity"]
            or entry["binding_path"] != path or entry["commit"] != provider["original_binding_commit"]
            or binding["schema"] != "FFBA_ROOT_CONNECTOR_ORIGINAL_SOURCE_FILE_BINDING_V1"
            or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
            or binding["repository"] != REPO or binding["branch"] != "main"
            or not isinstance(binding["run_id"], str) or binding["run_id"] != provider["original_run_id"]
            or binding["run_attempt"] != 1 or binding["head"] != provider["original_head"]
            or binding["job_id"] != provider["original_job_id"]
            or binding["workflow_id"] != original["workflow_id"]
            or binding["workflow_path"] != original["workflow_path"]
            or binding["job_name"] != original["workflow_job_name"]
            or binding["manifest"] != provider["original_manifest"]
            or binding["controller"] != provider["original_controller"]
            or binding["source_catalog"] != original["source_catalog"]
            or binding["provider_catalog"] != original["provider_catalog"]
            or binding["module"] != provider["module"] or binding["source"] != provider["source"]
            or binding["ordered_audits"] != provider["exact_ordered_audit_names"]
            or binding["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or binding["proof_claim"] != "EXACT_ORDERED_AUDITED_THEOREMS_ONLY"
            or binding["max_original_compiler_entries"] != 1 or binding["global_entry_path"] != path
            or binding["owner_anchor"] != 8211901373
            or binding["claim_marker"] != "FFBA_POSITIVE_HEADS_EIGHTEEN_HEAD_NINE_REPAIR_ARTIFACT_ONLY_HOSTED_RESERVED"
            or binding["root_create_only_file_required"] is not True
            or binding["prior_http403_not_resolved_or_retried"] is not True
            or binding["excluded_prior_sources"] != original_manifest["excluded_prior_source_ids"]):
        raise RuntimeError("Original V1 binding is not the exact original source/run authority")
    if (entry["created_by_this_controller"] is not False or entry["readback_complete"] is not True
            or entry["repository_write_by_runner"] is not False or entry["observed_ref"] != "main"
            or entry["local_status"] != "EXCLUSIVE_LOCAL_INTENT_BEFORE_POPEN"
            or entry["source_invocations"] != 0 or entry["once_only_claim_remains_held_on_any_failure"] is not True
            or receipt["root_original_binding_exists"] is not True
            or receipt["root_original_binding_validated"] is not True
            or receipt["local_exclusive_intent_created"] is not True
            or receipt["source_entry_claim_created_by_runner"] is not False
            or receipt["source_entry_claim_creation_authority"] != "ROOT_ORIGINAL_CREATE_FILE_RESPONSE_AND_SINGLE_ADDED_FILE_COMMIT"):
        raise RuntimeError("Original V1 local-entry and Root-only creation authority differs")
    def captured(result):
        if result.get("isError") is not False:
            raise RuntimeError("Original captured connector operation was not successful")
        value = result["structuredContent"]
        return json.loads(value["content"]) if isinstance(value.get("content"), str) else value
    def completed(result):
        if result.get("status") != "fulfilled":
            raise RuntimeError("Original connector response was not collected")
        return captured(result["value"])
    if (custody["schema"] != "FFBA_ROOT_ORIGINAL_NATIVE_CUSTODY_V1"
            or custody["repository"] != REPO or custody["run_id"] != int(provider["original_run_id"])
            or custody["run_attempt"] != 1 or custody["job_id"] != provider["original_job_id"]
            or custody["head"] != provider["original_head"]
            or custody["manifest"] != provider["original_manifest"] or custody["controller"] != provider["original_controller"]):
        raise RuntimeError("Original V1 Root custody has a different run binding")
    matches = [item for item in custody["bindings"]
               if item["identity"] == provider["original_binding_identity"]]
    if len(matches) != 1:
        raise RuntimeError("Original Root creation record is not unique")
    item = matches[0]
    args = item["original_tool_arguments"]
    response = item["original_success_response"]
    if (item["original_tool"] != "mcp__codex_apps__github_create_file"
            or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
            or args["repository_full_name"] != REPO or args["branch"] != "main" or args["path"] != path
            or args["content"].encode() != binding_raw or item["full_text"].encode() != binding_raw
            or item["complete_expected_binding"] != binding
            or item["full_precreation_expected_equality"] is not True
            or item["full_blob_readback_verified"] is not True
            or response.get("isError") is not False
            or response["structuredContent"] != {"commit_sha": provider["original_binding_commit"]}
            or completed(item["full_blob_readback"]) != binding):
        raise RuntimeError("Original missing-file create arguments/success response/bytes differ")
    commit = completed(item["creation_commit_readback"])
    files = commit.get("files", [])
    if (commit.get("sha") != provider["original_binding_commit"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path or files[0].get("status") != "added"
            or files[0].get("sha") != provider["original_binding_identity"]["git_blob"]):
        raise RuntimeError("Original creation commit is not the one exact added binding file")
    block = custody["admission"]["record"]
    if (block["schema"] != "FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1" or block["repository"] != REPO
            or not isinstance(block["run_id"], str) or block["run_id"] != provider["original_run_id"]
            or block["run_attempt"] != 1 or block["head"] != provider["original_head"]
            or block["manifest"] != provider["original_manifest"]):
        raise RuntimeError("Original V1 Root admission has a different source/run authority")
    admitted = [a for a in block["entries"] if a["source_git_blob"] == provider["source"]["git_blob"]]
    if len(admitted) != 1:
        raise RuntimeError("Original Root source admission is not unique")
    authority = entry["creation_authority"]
    expected_request = {"repository_full_name": REPO, "branch": "main", "path": path,
                        "content_identity": provider["original_binding_identity"], "sha_argument_supplied": False}
    if (admitted[0] != authority["original_connector_record"]
            or admitted[0]["tool"] != "mcp__codex_apps__github_create_file"
            or admitted[0]["request"] != expected_request
            or admitted[0]["response_disposition"] != "ORIGINAL_SUCCESS_RESULT_COLLECTED"
            or admitted[0]["response"] != {"commit_sha": provider["original_binding_commit"]}
            or authority["commit"] != provider["original_binding_commit"]
            or authority["single_added_file_commit_verified"] is not True
            or authority["creation_method_authority"] != "ROOT_ORIGINAL_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE"
            or authority["HTTP_status_not_exposed_by_connector"] is not True):
        raise RuntimeError("Original Root V1 admission and creation authority differ")
    owner = captured(custody["admission"]["original_readback"])
    begin = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    end = "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"
    body = owner["body"]
    if (owner["id"] != 8211901373 or body != custody["admission"]["owner_body"]
            or custody["admission"]["exact_readback_verified"] is not True
            or body.count(begin) != 1 or body.count(end) != 1):
        raise RuntimeError("Original owner admission readback is not unique")
    start, stop = body.index(begin) + len(begin), body.index(end)
    if start >= stop or json.loads(body[start:stop].strip()) != block:
        raise RuntimeError("Original raw-JSON owner readback differs from the captured admission")
    pre_run = completed(custody["original_pre_binding_metadata"][0])
    pre_jobs = completed(custody["original_pre_binding_metadata"][1])["jobs"]
    if (pre_run["id"] != int(provider["original_run_id"]) or pre_run["head_sha"] != provider["original_head"]
            or pre_run["run_attempt"] != 1 or pre_run["status"] != "in_progress"
            or pre_run["workflow_id"] != binding["workflow_id"] or pre_run["path"] != binding["workflow_path"]
            or pre_run["head_branch"] != "main" or len(pre_jobs) != 1
            or pre_jobs[0]["id"] != provider["original_job_id"] or pre_jobs[0]["name"] != binding["job_name"]
            or pre_jobs[0]["run_id"] != int(provider["original_run_id"]) or pre_jobs[0]["status"] != "in_progress"):
        raise RuntimeError("Original prebinding workflow and sole job differ")
    if terminal["schema"] != "FFBA_ORIGINAL_TERMINAL_METADATA_V1":
        raise RuntimeError("Wrong exact original terminal metadata schema")
    run = completed(terminal["run"])
    jobs = completed(terminal["jobs"])["jobs"]
    artifacts = completed(terminal["artifacts"])["artifacts"]
    if (run["id"] != int(provider["original_run_id"]) or run["head_sha"] != provider["original_head"]
            or run["run_attempt"] != 1 or run["workflow_id"] != binding["workflow_id"]
            or run["path"] != binding["workflow_path"] or run["head_branch"] != "main"
            or run["status"] != "completed" or run["conclusion"] != "failure"
            or len(jobs) != 1 or jobs[0]["id"] != provider["original_job_id"]
            or jobs[0]["run_id"] != int(provider["original_run_id"])
            or jobs[0]["name"] != binding["job_name"]
            or jobs[0]["status"] != "completed" or jobs[0]["conclusion"] != "failure"):
        raise RuntimeError("Original V1 run/sole job or literal overall failure changed")
    for key, binding_key, suffix in (("probe", "probe_artifact", "audit-probe"),
                                     ("context", "initial_context_artifact", "initial-context-metadata")):
        marker = custody["probe_context_metadata"][key]
        found = [a for a in artifacts if a["id"] == binding[binding_key]]
        expected_name = "ffba-positive-heads-eighteen-head-nine-repair-artifact-only-" + provider["original_run_id"] + "-" + suffix
        if (len(found) != 1 or found[0] != marker or marker["id"] != binding[binding_key]
                or marker["name"] != expected_name or marker["expired"] is not False
                or marker["workflow_run"]["id"] != int(provider["original_run_id"])
                or marker["workflow_run"]["head_sha"] != provider["original_head"]):
            raise RuntimeError("Original initial-context/probe stage metadata differs")
    if (adoption["schema"] != "FFBA_ORIGINAL_NATIVE_RESULT_ADOPTION_V1"
            or adoption["repository"] != REPO or adoption["run_id"] != int(provider["original_run_id"])
            or adoption["job_id"] != provider["original_job_id"] or adoption["head"] != provider["original_head"]
            or adoption["run_status"] != "completed" or adoption["run_conclusion"] != "failure"):
        raise RuntimeError("Original Root result adoption has a different run")
    matches = [o for o in adoption["targets"] if o["source"] == provider["source"]]
    if (len(matches) != 1 or matches[0]["object"] != provider["object"]
            or matches[0]["receipt"] != provider["receipt"] or matches[0]["status"] != PASS
            or matches[0]["ordered_audits"] != provider["exact_ordered_audit_names"]
            or matches[0]["target"] != "target002"):
        raise RuntimeError("Original adopted dd0 target outcome differs")
    for carrier in (receipt["compile_carrier"], receipt["final_carrier"]):
        matches = [a for a in artifacts if a["id"] == carrier["artifact_id"]]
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
            raise RuntimeError("Original terminal carrier metadata/run/head/outer digest differs")
    initial = {p["module"]: p for p in PROVIDERS["accepted_pairs"]}
    project_imports = [name for name in provider["imports"] if name.startswith("P196.")]
    expected_direct = [{"module": name, "source": initial[name]["source"], "object": initial[name]["object"]}
                       for name in project_imports]
    if binding["direct_project_providers"] != expected_direct:
        raise RuntimeError("Original V1 direct source/object pairs differ from the exact accepted closure")
    script = receipt["imported_audit_source_utf8"]
    if script != provider["imported_audit_source_utf8"]:
        raise RuntimeError("Original V1 imported audit script differs")
    checked(script.encode(), provider["imported_audit_source_identity"], "Original V1 imported audit source")
    if (runtime["schema"] != "FFBA_DERIVED_ORIGINAL_RUNTIME_INTEGRITY_PAIR_V1"
            or runtime["receipt"] != provider["receipt"] or runtime["unchanged"] is not True
            or runtime["before"] != receipt["runtime_integrity_before"]
            or runtime["after"] != receipt["runtime_integrity_after"]
            or runtime["before"] != runtime["after"]
            or runtime["before"]["checker_identity"] != provider["original_checker_identity"]):
        raise RuntimeError("Original V1 derived runtime view differs from the exact final receipt")
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-copy-route.json", route)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-creation-custody.json", custody)
    write_json("owned-original-pass/" + provider["source"]["git_blob"] + "-terminal-metadata.json", terminal)
    return runtime["before"]["checker_identity"]


def validate_owned_receipt(provider):
    allowed_originals = {
        "dd0bf5e9adc8f568435fd7586ff4c6bd199d1ab3": ("P196.UniformCapLeftTailDynamics.RootEightB581ThreeSixtyEighteenFollowingZero", "471363166fabb0cf1b91f0903c20fa8444b43cca", 18358000391),
    }
    expected = allowed_originals.get(provider["source"]["git_blob"])
    binding = (provider["module"], provider["receipt"]["git_blob"],
               provider["compile_artifact"]["artifact_id"])
    if expected is None or binding != expected:
        raise RuntimeError("Only the exact original dd0 FULL PASS provider is permitted")
    receipt, _ = pinned_json(provider["receipt"], "Exact original complete PASS receipt")
    runtime, _ = pinned_json(provider["runtime_receipt"], "Exact original runtime receipt")
    if receipt["schema"] != "FFBA_ROOT361_ORIGINAL_TARGET_V1" or receipt["module"] != provider["module"]:
        raise RuntimeError("Original PASS schema or module differs")
    if (receipt["status"] != PASS or receipt["verification_status"] != PASS or receipt["invocations"] != 1
            or receipt["source_entry_claim_created"] is not True
            or receipt["compile_preserved_before_checker"] is not True
            or receipt["provider_source_objects_unchanged"] is not True
            or receipt["accepted_provider_compiles"] != 0 or receipt["accepted_provider_replays"] != 0):
        raise RuntimeError("Original provider lacks complete immutable three-gate PASS")
    for key, expected in (("source", provider["source"]), ("source_after", provider["source"]),
                          ("object", provider["object"]), ("input_manifest", provider["original_manifest"])):
        identity_fields_match(receipt[key], expected, "Original provider " + key)
    if receipt["imports"] != provider["imports"] or receipt["source_commit"] != provider["original_head"]:
        raise RuntimeError("Original provider imports or head differ")
    original_checker = validate_root_file_owned_entry(provider, receipt, runtime)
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
    if (inline_names != ["UniformCapLeftTailDynamics.B581ThreeSixtyEighteenFollowingZero.three_sixty_eighteen_following_reverse_zero"]
            or provider["exact_ordered_imported_audit_names"] != inline_names
            or provider["recorded_imported_audit_reports"] != inline_reports
            or provider["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or receipt["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
            or receipt["expected_public_theorem_audits"] != 1
            or receipt["expected_imported_axiom_reports"] != 1
            or receipt["expected_existing_api_type_checks"] != []
            or receipt["transport_status"] != "ORIGINAL_COMPILE_AND_RESULT_ARTIFACTS_VERIFIED"):
        raise RuntimeError("Exact original dd0 public inline/imported audit scope differs")
    checked(receipt["exact_source_utf8"].encode(), provider["source"], "Exact original dd0 source bytes")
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
    if len(PROVIDER_PINS) != 311 or len(INITIAL_PROVIDER_MODULES) != 311:
        raise RuntimeError("Exact311 accepted copy-only context is incomplete")
    assert_provider_integrity()
    write_json("provider_context_index.json", {
        "schema": "FFBA_ACTUAL_SEVENTEEN_RESTORED_PROVIDER_CONTEXT_V1",
        "accepted": 311, "owned_actual_PASS": 0, "native_inline_only": 0, "installed": restoration,
        "excluded_cache_pairs": "Every cache member outside the exact311 accepted descriptors.",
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
    if M["schema"] != "FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_MANIFEST_V1" or M["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION":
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
            or M["root_binding_policy"] != "ROOT_CREATE_ONLY_FRESH_COLLAR_AND_FIVE_EXACT_ZERO_ENTRY_CONTINUATIONS"
            or M["root_binding_wait_seconds"] != 600 or M["root_binding_max_polls"] != 20):
        raise RuntimeError("Read-only source-entry/preservation policy differs")
    if (M["unentered_original_admissions"] != ZERO_ENTRY_POLICY["source_contracts"]
            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY
            or tuple(M["excluded_prior_source_ids"]) != EXCLUDED_PRIOR_SOURCES
            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX
            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX
            or M["prior_source_current_disposition"] != "FIVE_EXACT_BLOCKED_ZERO_ENTRY_SOURCES_FIRST_COMPILATION_ONLY_CONSUMED_COLLAR_EXCLUDED"):
        raise RuntimeError("Only the separately frozen five-source zero-entry exception is permitted")
    review = M["review_evidence"]
    if review["original_zero_entry_terminal_adoption"] != ZERO_ENTRY_POLICY["pins"]["adoption"]:
        raise RuntimeError("The original terminal evidence adoption is not bound")
    for key in ("current_control_peer", "current_root_review"):
        pin = review.get(key)
        if (not isinstance(pin, dict) or set(pin) != {"bytes", "sha256", "git_blob"}
                or not isinstance(pin["bytes"], int) or pin["bytes"] <= 0
                or not re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                or not re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"])
                or pin["git_blob"] == "0" * 40):
            raise RuntimeError("Root freeze must bind complete distinct CONTROL and Root review identities")
    checked(Path(__file__).read_bytes(), M["controller_identity"], "Reviewed controller")
    checked(Path(__file__).with_name("entry.js").read_bytes(), M["launcher_identity"], "Reviewed Node launcher")
    checked(Path(__file__).with_name("action.yml").read_bytes(), M["action_identity"], "Reviewed local action")
    if M["preservation"] != {"retention_days": 90, "retire_owned_branch": False,
                             "transport_seconds": 600, "upload_overwrite": False}:
        raise RuntimeError("Changed finite original artifact-preservation semantics")
    read_only_diagnostic_preflight()
    activation_raw = Path(__file__).with_name("ACTIVATE.json").read_bytes()
    activation = json.loads(activation_raw)
    if activation["schema"] != "FFBA_ACTUAL17_ZERO_ENTRY_CONTINUATION_ACTIVATE_ONLY_V1":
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
    CATALOG, catalog_bytes = pinned_json(M["source_catalog"], "Exact six-source catalog")
    PROVIDERS, provider_bytes = pinned_json(M["provider_catalog"], "Exact311 copied-provider catalog")
    if CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1":
        raise RuntimeError("Wrong source catalog schema")
    TARGETS = CATALOG["sources"]
    if len(TARGETS) != 6:
        raise RuntimeError("Exactly one fresh collar and five unchanged zero-entry targets are selected")
    accepted = PROVIDERS["accepted_pairs"]
    owned = PROVIDERS["compiled_proof_providers"]
    if (PROVIDERS["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_PROVIDER_CATALOG_V1"
            or len(accepted) != 311 or owned != []
            or PROVIDERS["native_inline_providers"] != [] or len(PROVIDERS["donors"]) != 1
            or PROVIDERS["donors"][0]["artifact_id"] != 18295121708
            or PROVIDERS["donors"][0]["donor_id"] != "repair01cache471"
            or PROVIDERS["donors"][0]["kind"] != "ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP"):
        raise RuntimeError("Only exact311 accepted pairs and the original471 cache donor are permitted")
    available = {p["module"] for p in accepted}
    if len(available) != 311:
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
        raise RuntimeError("The selected copied context is not exactly the311 two-root accepted closure")
    for provider in owned:
        if provider["module"] in available or any(i.startswith("P196.") and i not in available for i in provider["imports"]):
            raise RuntimeError("An original owned provider shadows a module or lacks exact accepted dependencies")
        validate_owned_receipt(provider)
        available.add(provider["module"])
    all_providers = accepted + owned
    if len(available) != 311:
        raise RuntimeError("Exact copied context must contain311 distinct providers")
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
                or target["entry_kind"] != ("FRESH_MEASURED_SUCCESSOR_FIRST_COMPILATION" if index == 1
                                            else "EXACT_ORIGINAL_ZERO_ENTRY_FIRST_COMPILATION")
                or target["zero_entry_adoption_contract"] != (None if index == 1
                                                              else ZERO_ENTRY_POLICY["source_contracts"][index - 2])):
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
            "consumer_target": 2,
            "provider_target": 1,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
            "source": {
                "bytes": 53856,
                "sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
                "git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
            },
            "required_status": "REQUIRE_FULL_PASS"
        },
        {
            "consumer_target": 3,
            "provider_target": 2,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFollowingPositive",
            "source": {
                "bytes": 16453,
                "sha256": "d0d58c504aea1b57a7cedc0dbfa19228e3db2baec9b7f39f342171f81efe2358",
                "git_blob": "d94580f2fe56d20132962fc08a72745f004ffe13"
            },
            "required_status": "REQUIRE_FULL_PASS"
        },
        {
            "consumer_target": 4,
            "provider_target": 3,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence",
            "source": {
                "bytes": 20156,
                "sha256": "522875fb1808eacad2a4378718f89a942c607c66c0adaa7882e1cffdb6432fe5",
                "git_blob": "6fed135d1314f574562b7ccf6e09a63568a85221"
            },
            "required_status": "REQUIRE_FULL_PASS"
        },
        {
            "consumer_target": 5,
            "provider_target": 4,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenFourRowRecurrence",
            "source": {
                "bytes": 2630,
                "sha256": "8453d18c7b98e735b4bb2ef97befc559772211dbb2ef45442b2096b42565a967",
                "git_blob": "5110fb8ccc79ad18f9d7c4007be689e5e12021e2"
            },
            "required_status": "REQUIRE_FULL_PASS"
        },
        {
            "consumer_target": 6,
            "provider_target": 1,
            "module": "P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced",
            "source": {
                "bytes": 53856,
                "sha256": "48bcbbbae2ee43e22a1e738f372f4e9144ce8db37331cdd745c5feac03beed2d",
                "git_blob": "edcce14e0af076c2d5d8c876a9251729c6516537"
            },
            "required_status": "REQUIRE_FULL_PASS"
        }
    ]
    if (CATALOG["selected_target_dependencies"] != expected_edges
            or CATALOG["audit_vector"] != [4, 2, 1, 2, 2, 2]
            or CATALOG["ordered_inline_audits"] != [n for t in TARGETS for n in t["audits"]]
            or CATALOG["ordered_imported_audits"] != [n for t in TARGETS for n in t["imported_audits"]]
            or M["fresh_dependency_policy"] != "REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"):
        raise RuntimeError("Exact selected dependency policy or thirteen ordered audits differ")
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
        "source_commit": HEAD, "targets": 6, "inline_audits": 13, "imported_audits": 13,
        "accepted": 311, "owned_PASS": 0, "native_inline_only": 0,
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
    name = "ffba-actual-seventeen-zero-entry-continuation-" + RUN + "-" + label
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
    reference = {"kind": "EXACT_ACCEPTED311_COPY_ONLY_REFERENCE",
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
        "run_id": RUN, "head": HEAD, "accepted_providers": 311, "original_FULL_PASS_providers": 0,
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
              "root_original_binding_exists": (source["git_blob"] in ZERO_ENTRY_AUTHORITIES
                                                if source["git_blob"] in CONTINUED_SOURCES else source["git_blob"] in ROOT_BINDINGS),
              "root_current_binding_exists": source["git_blob"] in ROOT_BINDINGS,
              "entry_kind": target["entry_kind"],
              "root_binding_disposition": "HELD_ONCE_BOUND_NO_REENTRY" if source["git_blob"] in ROOT_BINDINGS else "NOT_OBSERVED",
              "blocked_by": list(blockers),
              "blocking_roots": sorted(roots),
              "record_path": "targets/target" + str(index).zfill(3) + ".json"}
    if source["git_blob"] in CONTINUED_SOURCES:
        record.update(original_run_source_native_entries=0,
                      original_zero_entry_adoption=ZERO_ENTRY_POLICY["pins"]["adoption"],
                      original_global_file_preserved=True, recursive_continuation=False,
                      current_continuation_claim_held=source["git_blob"] in ROOT_BINDINGS)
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


def current_entry_path(target):
    source = target["source"]["git_blob"]
    prefix = CONTINUATION_PREFIX if source in CONTINUED_SOURCES else GLOBAL_ENTRY_PREFIX
    return prefix + "/" + source + ".json"


def validate_zero_entry_evidence():
    global ZERO_ENTRY_CONTROLLER_BYTES
    pins = ZERO_ENTRY_POLICY["pins"]
    values = {}
    for name, pin in pins.items():
        if name == "original_controller":
            if ZERO_ENTRY_CONTROLLER_BYTES is None:
                ZERO_ENTRY_CONTROLLER_BYTES = blob(pin["git_blob"])
            raw = ZERO_ENTRY_CONTROLLER_BYTES
            checked(raw, pin, "Original zero-entry controller")
        else:
            value, raw = pinned_json(pin, "Original actual17 zero-entry " + name)
            values[name] = json.loads(raw)
        path = EVIDENCE / "original_zero_entry" / (name + (".py" if name == "original_controller" else ".json"))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    original, summary = values["original_manifest"], values["terminal_summary"]
    custody, terminal = values["original_custody"], values["terminal_metadata"]
    adoption, frames = values["adoption"], values["frame_index"]
    old_catalog, old_providers = values["original_source_catalog"], values["original_provider_catalog"]
    rejected = values["original_rejected_receipt"]
    old_run, old_head = ZERO_ENTRY_POLICY["original_run_id"], ZERO_ENTRY_POLICY["original_head"]
    old_job = ZERO_ENTRY_POLICY["original_job_id"]
    contracts = ZERO_ENTRY_POLICY["source_contracts"]
    if (type(old_run) is not str or RUN == old_run or HEAD == old_head
            or len(TARGET_SPECS) != 6 or len(contracts) != 5
            or tuple(c["source"]["git_blob"] for c in contracts) != CONTINUED_SOURCES
            or ZERO_ENTRY_POLICY["recursive_continuation"] is not False
            or ZERO_ENTRY_POLICY["old_run_retry"] is not False
            or ZERO_ENTRY_POLICY["maximum_continuation_claims_per_source"] != 1
            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY):
        raise RuntimeError("Only the exact separately frozen actual17 first-entry scope is permitted")
    if (original["status"] != "ROOT_FROZEN_FOR_ONE_EXECUTION"
            or original["controller_identity"] != pins["original_controller"]
            or original["source_catalog"] != pins["original_source_catalog"]
            or original["provider_catalog"] != pins["original_provider_catalog"]
            or original["provider_catalog"] != M["provider_catalog"]
            or old_providers != PROVIDERS
            or original["runtime"] != PINNED_RUNTIME or original["checker"] != PINNED_CHECKER
            or original["limits"] != PINNED_LIMITS
            or original["standard_object_catalog"] != M["standard_object_catalog"]
            or original["workflow_path"] != ZERO_ENTRY_POLICY["original_workflow_path"]
            or original["workflow_job_name"] != ZERO_ENTRY_POLICY["original_job_name"]
            or original["owner_anchor"] != ZERO_ENTRY_POLICY["original_owner_anchor"]
            or original["claim_marker"] != ZERO_ENTRY_POLICY["original_claim_marker"]
            or len(old_catalog["sources"]) != 6):
        raise RuntimeError("Original frozen runtime, source selection or copied provider context differs")
    text = ZERO_ENTRY_CONTROLLER_BYTES.decode("utf-8")
    matches = list(re.finditer(r"^(?:async\s+)?(?:def|class)\s+([A-Za-z_]\w*)[^\n]*\n", text, re.M))
    old_definitions = {}
    for position, match in enumerate(matches):
        end = matches[position + 1].start() if position + 1 < len(matches) else len(text)
        fragment = text[match.start():end]
        main_guard = re.search(r"^if __name__\s*==", fragment, re.M)
        if main_guard is not None:
            end = match.start() + main_guard.start()
        old_definitions[match.group(1)] = text[match.start():end]
    for name, identity in ZERO_ENTRY_POLICY["original_entry_invariant_functions"].items():
        checked(old_definitions[name].encode(), identity, "Original zero-entry invariant " + name)
    if (text.count("        check_target(index, target, lean, checker, env)\n") != 1
            or text.count("        run_cohort(lean, checker, env)\n") != 1
            or text.count("        await_root_bindings()\n") != 1):
        raise RuntimeError("Original selected-target entry is not the reviewed sole synchronous path")
    if (summary["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1"
            or type(summary["run_id"]) is not str or summary["run_id"] != old_run
            or summary["head"] != old_head or summary["branch"] != BRANCH
            or summary["status"] != "COMPLETE_WITH_REJECTIONS_OR_UNENTERED"
            or len(summary["targets"]) != 6
            or summary["accepted_provider_compiles"] != 0 or summary["accepted_provider_replays"] != 0
            or summary["source_entry_claims_for_blocked_targets"] != 0
            or summary["repository_api_mutations"] != 0 or summary["repository_checkpoint_operations"] != 0
            or summary["usable_provider_count"] != 311 or summary["verified_public_theorem_audits"] != 0
            or summary["audit_probe"]["status"] != "PROBE_PASS_NO_P196_CREDIT"
            or summary["audit_probe"]["project_source_entries"] != 0):
        raise RuntimeError("Original terminal summary does not establish the exact blocked-source boundary")
    old_collar = old_catalog["sources"][0]
    first = summary["targets"][0]
    if (first["source"] != old_collar["source_identity"]
            or first["status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED"
            or first["invocations"] != 1 or first["original_entry"] is None
            or rejected["source"] != old_collar["source_identity"]
            or rejected["module"] != old_collar["module"]
            or rejected["source_commit"] != old_head or rejected["input_manifest"] != pins["original_manifest"]
            or rejected["source_catalog"] != pins["original_source_catalog"]
            or rejected["source_catalog_index"] != 0 or rejected["invocations"] != 1
            or rejected["status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED"
            or rejected["verification_status"] != "COMPILE_OR_INLINE_AUDIT_REJECTED"
            or set(rejected["stages"]) != {"compile"}
            or rejected.get("object") is not None
            or rejected["original_entry"] != first["original_entry"]
            or old_collar["source_identity"] != ZERO_ENTRY_POLICY["fresh_collar"]["predecessor"]
            or old_collar["source_identity"]["git_blob"] not in EXCLUDED_PRIOR_SOURCES
            or TARGET_SPECS[0]["source"] != ZERO_ENTRY_POLICY["fresh_collar"]["source"]):
        raise RuntimeError("The consumed collar is not the preserved rejection and distinct fresh repair")
    if (adoption["schema"] != "FFBA_ROOT_ACTUAL17_SIX_ORIGINAL_TERMINAL_ADOPTION_V1"
            or adoption["run"] != int(old_run) or adoption["job"] != old_job
            or adoption["attempt"] != 1 or adoption["head"] != old_head
            or adoption["original_custody"] != pins["original_custody"]["git_blob"]
            or adoption["original_log"] != ZERO_ENTRY_POLICY["original_log"]["git_blob"]
            or adoption["complete_original_receipt"] != pins["original_rejected_receipt"]["git_blob"]
            or adoption["complete_original_summary"] != pins["terminal_summary"]["git_blob"]
            or adoption["frame_index"] != pins["frame_index"]
            or adoption["accepted"] != [] or len(adoption["rejected"]) != 1
            or adoption["rejected"][0]["source"] != old_collar["source_identity"]
            or adoption["rejected"][0]["compiler_entries"] != 1
            or adoption["all_checks_pass"] is not True or not all(c["passed"] is True for c in adoption["checks"])
            or adoption["source_entry_claims_for_blocked_targets"] != 0
            or adoption["unchanged_source_continuation"] != ZERO_ENTRY_POLICY["original_terminal_adoption_qualification"]):
        raise RuntimeError("Original Root evidence adoption or its non-authorizing qualification differs")
    if (frames["schema"] != "FFBA_ORIGINAL_PUBLIC_FRAME_INDEX_V1"
            or frames["run"] != int(old_run) or frames["job"] != old_job
            or frames["original_log"] != ZERO_ENTRY_POLICY["original_log"]
            or frames["counts"] != {"FRAME": 23, "CHUNK": 38, "END": 23}
            or frames["total_decoded_bytes"] != 304389 or frames["omitted"] != 0
            or frames["all_exact"] is not True or len(frames["frames"]) != 23):
        raise RuntimeError("Original exact public-frame evidence differs")
    final_frames = [f for f in frames["frames"] if f["label"] == "cohort/final-summary.json"]
    if (len(final_frames) != 1 or final_frames[0]["identity"] != pins["terminal_summary"]
            or final_frames[0]["header"]["original"] != pins["terminal_summary"]
            or final_frames[0]["header"]["published"] != pins["terminal_summary"]
            or final_frames[0]["header"]["exact"] is not True
            or final_frames[0]["end"]["published"] != pins["terminal_summary"]):
        raise RuntimeError("The zero-entry rows are not from the exact final original summary frame")

    def captured_text(response, label):
        if (not isinstance(response, dict) or response.get("isError") is not False
                or not isinstance(response.get("structuredContent"), dict)
                or not isinstance(response["structuredContent"].get("content"), str)):
            raise RuntimeError(label + ": missing original complete connector text")
        return response["structuredContent"]["content"]

    if (terminal["schema"] != "FFBA_ORIGINAL_TERMINAL_METADATA_V1"
            or terminal["run"] != int(old_run) or len(terminal["raw"]) != 3):
        raise RuntimeError("Wrong original terminal metadata capture")
    for position, name in enumerate(("run", "jobs", "artifacts")):
        captured = terminal["raw"][position]
        if (captured.get("status") != "fulfilled"
                or json.loads(captured_text(captured["value"], "Original " + name)) != terminal["parsed"][name]):
            raise RuntimeError("Original terminal parsed metadata differs from its complete response")
    run, jobs, artifacts = terminal["parsed"]["run"], terminal["parsed"]["jobs"], terminal["parsed"]["artifacts"]
    if (run["id"] != int(old_run) or run["run_attempt"] != 1 or run["head_sha"] != old_head
            or run["event"] != "push" or run["head_branch"] != BRANCH
            or run["repository"]["full_name"] != REPO or run["status"] != "completed"
            or run["conclusion"] != "failure" or run["workflow_id"] != ZERO_ENTRY_POLICY["original_workflow_id"]
            or run["path"] != ZERO_ENTRY_POLICY["original_workflow_path"]
            or jobs["total_count"] != 1 or len(jobs["jobs"]) != 1
            or jobs["jobs"][0]["id"] != old_job or jobs["jobs"][0]["run_id"] != int(old_run)
            or jobs["jobs"][0]["run_attempt"] != 1 or jobs["jobs"][0]["head_sha"] != old_head
            or jobs["jobs"][0]["status"] != "completed" or jobs["jobs"][0]["conclusion"] != "failure"
            or jobs["jobs"][0]["name"] != ZERO_ENTRY_POLICY["original_job_name"]
            or artifacts["total_count"] != 6 or len(artifacts["artifacts"]) != 6):
        raise RuntimeError("Original terminal run, sole job or finite artifact set differs")
    carriers = [summary["audit_probe"]["carrier"], summary["initial_context_carrier"],
                rejected["compile_carrier"], rejected["final_carrier"], summary["final_evidence_carrier"]]
    for carrier in carriers:
        observed = [a for a in artifacts["artifacts"] if a["id"] == carrier["artifact_id"]]
        if len(observed) != 1:
            raise RuntimeError("Original carrier metadata is missing or ambiguous")
        artifact = observed[0]
        if (carrier["run"] != old_run or carrier["head"] != old_head
                or carrier["immutable_overwrite"] is not False
                or carrier["transport"]["exit_code"] != 0 or carrier["transport"]["wall_timeout"]
                or artifact["name"] != carrier["artifact_name"]
                or artifact["workflow_run"]["id"] != int(old_run)
                or artifact["workflow_run"]["head_sha"] != old_head
                or artifact["size_in_bytes"] != carrier["outer_archive"]["bytes"]
                or artifact["digest"] != "sha256:" + carrier["outer_archive"]["sha256"]):
            raise RuntimeError("Original verified artifact identity differs")
    if (custody["schema"] != "FFBA_ROOT_ACTUAL17_SIX_ORIGINAL_CREATE_CUSTODY_V1"
            or custody["run"] != int(old_run) or custody["job"] != old_job or custody["attempt"] != 1
            or custody["head"] != old_head or custody["workflow"] != ZERO_ENTRY_POLICY["original_workflow_id"]
            or len(custody["original_create_file_records"]) != 6
            or len(custody["independent_typed_bindings"]) != 6):
        raise RuntimeError("Original six-source creation custody differs")
    owner = json.loads(captured_text(custody["owner_readback_response"], "Original owner"))
    body = owner["body"]
    begin, end = ZERO_ENTRY_POLICY["original_admission_begin"], ZERO_ENTRY_POLICY["original_admission_end"]
    if (owner["id"] != ZERO_ENTRY_POLICY["original_owner_anchor"] or custody["owner_body"] != body
            or body.count(begin) != 1 or body.count(end) != 1 or body.index(begin) >= body.index(end)):
        raise RuntimeError("Original captured owner admission delimiters differ")
    admission = json.loads(body[body.index(begin) + len(begin):body.index(end)].strip())
    if (admission != custody["raw_owner_admission"] or admission["schema"] != ZERO_ENTRY_POLICY["original_admission_schema"]
            or admission["repository"] != REPO or type(admission["run_id"]) is not str
            or admission["run_id"] != old_run or admission["run_attempt"] != 1
            or admission["head"] != old_head or admission["manifest"] != pins["original_manifest"]
            or len(admission["entries"]) != 6):
        raise RuntimeError("Original raw string-run owner admission differs")
    source_order = [t["source_identity"]["git_blob"] for t in old_catalog["sources"]]
    if ([r["source"] for r in custody["original_create_file_records"]] != source_order
            or [t["source"] for t in custody["independent_typed_bindings"]] != source_order
            or [e["source_git_blob"] for e in admission["entries"]] != source_order
            or summary["root_bindings"] != {r["source"]: r["creation_commit"] for r in custody["original_create_file_records"]}):
        raise RuntimeError("Original complete source reservation order differs")
    validated = {}
    for contract in contracts:
        index = contract["original_target_index"]
        target = TARGETS[contract["current_target_index"] - 1]
        old_target = old_catalog["sources"][index - 1]
        spec = TARGET_SPECS[index - 1]
        source, module = contract["source"], contract["module"]
        row = summary["targets"][index - 1]
        selected = original["source_selection"]["source_order"][index - 1]
        if (contract["current_target_index"] != index or index not in (2, 3, 4, 5, 6)
                or target["source"] != source or spec["source"] != source
                or old_target["source_identity"] != source or target["module"] != module
                or old_target["module"] != module or old_target["imports"] != target["imports"]
                or contract["imports"] != target["imports"] or old_target["full_source_utf8"] != target["source_utf8"]
                or selected["source"] != source or selected["module"] != module
                or selected["ordered_audits"] != target["audits"]
                or old_target["exact_ordered_audit_names"] != target["audits"]
                or target["audits"] != contract["ordered_audits"]
                or target["verification_scope"] != contract["verification_scope"]
                or target["proof_claim"] != contract["proof_claim"]
                or row != contract["original_summary_row"]
                or type(row["invocations"]) is not int or row["invocations"] != 0
                or row["original_entry"] is not None or row["verification_status"] is not None
                or row["status"] != "UNENTERED_BLOCKED" or row.get("stages") or row.get("object") is not None
                or row["source"] != source or row["module"] != module
                or row["expected_public_theorem_audits"] != len(target["audits"])
                or row["expected_imported_axiom_reports"] != len(target["audits"])
                or contract["original_native_entries"] != 0
                or contract["maximum_total_source_native_entries"] != 1
                or contract["recursive_continuation"] is not False):
            raise RuntimeError("A continued source lacks exact unchanged zero-Popen original evidence")
        checked(old_target["full_source_utf8"].encode(), source, "Unchanged original blocked source")
        expected_adopted = {
            "module": module, "source": source, "status": "UNENTERED_BLOCKED",
            "compiler_entries": 0, "original_runner_entry": None, "blocked_by": row["blocked_by"],
            "original_root_binding": contract["original_binding_identity"],
            "original_creation_commit": contract["original_binding_commit"],
            "original_global_path": contract["original_global_path"]}
        if adoption["unentered_zero_Popen"][index - 2] != expected_adopted:
            raise RuntimeError("Root terminal adoption does not bind the exact zero-entry source and held file")
        if (contract["original_summary_record"] != {
                "container": pins["terminal_summary"], "json_pointer": "/targets/" + str(index - 1),
                "kind": "EXACT_ROW_IN_ORIGINAL_FINAL_SUMMARY_NOT_A_SEPARATE_TARGET_RECEIPT"}
                or contract["original_global_path"] != GLOBAL_ENTRY_PREFIX + "/" + source["git_blob"] + ".json"
                or contract["proposed_once_only_continuation_path"] != CONTINUATION_PREFIX + "/" + source["git_blob"] + ".json"):
            raise RuntimeError("Original summary-row provenance or globally fixed continuation path differs")
        record = custody["original_create_file_records"][index - 1]
        typed = custody["independent_typed_bindings"][index - 1]
        args = record["original_create_file_arguments"]
        if (record["index"] != index or record["source"] != source["git_blob"]
                or record["path"] != contract["original_global_path"] or record["identity"] != contract["original_binding_identity"]
                or record["creation_commit"] != contract["original_binding_commit"]
                or record["status"] != "ORIGINAL_CREATE_ONLY_CUSTODY_VERIFIED"
                or set(args) != {"repository_full_name", "branch", "path", "message", "content"}
                or args["repository_full_name"] != REPO or args["branch"] != BRANCH
                or args["path"] != contract["original_global_path"] or not isinstance(args["message"], str)
                or not isinstance(args["content"], str)):
            raise RuntimeError("Original source was not created by the exact missing-file tool contract")
        binding_raw = args["content"].encode()
        checked(binding_raw, contract["original_binding_identity"], "Original string-run V2 binding")
        binding = json.loads(binding_raw)
        reads = record["original_readbacks"]
        if (len(reads) != 2 or any(r.get("status") != "fulfilled" for r in reads)
                or captured_text(reads[1]["value"], "Original binding") != args["content"]
                or typed["full_text"] != args["content"] or typed["data"] != binding
                or typed["identity"] != contract["original_binding_identity"]
                or record["expected_binding"] != binding):
            raise RuntimeError("Original complete binding readbacks differ")
        if (binding["schema"] != ZERO_ENTRY_POLICY["original_binding_schema"]
                or binding["status"] != "ROOT_CREATE_ONLY_RESERVED_FOR_THIS_RUN_ATTEMPT"
                or binding["repository"] != REPO or binding["branch"] != BRANCH
                or type(binding["run_id"]) is not str or binding["run_id"] != old_run
                or binding["run_attempt"] != 1 or binding["head"] != old_head
                or binding["workflow_id"] != ZERO_ENTRY_POLICY["original_workflow_id"]
                or binding["workflow_path"] != ZERO_ENTRY_POLICY["original_workflow_path"]
                or binding["job_id"] != old_job or binding["job_name"] != ZERO_ENTRY_POLICY["original_job_name"]
                or binding["owner_anchor"] != ZERO_ENTRY_POLICY["original_owner_anchor"]
                or binding["claim_marker"] != ZERO_ENTRY_POLICY["original_claim_marker"]
                or binding["manifest"] != pins["original_manifest"] or binding["controller"] != pins["original_controller"]
                or binding["source_catalog"] != pins["original_source_catalog"]
                or binding["provider_catalog"] != pins["original_provider_catalog"]
                or binding["source"] != source or binding["module"] != module
                or binding["ordered_audits"] != target["audits"]
                or binding["verification_scope"] != target["verification_scope"]
                or binding["proof_claim"] != target["proof_claim"]
                or binding["max_original_compiler_entries"] != 1
                or binding["direct_project_dependency_plan"] != contract["original_dependency_plan"]
                or binding["fresh_dependency_policy"] != original["fresh_dependency_policy"]
                or binding["excluded_prior_sources"] != original["excluded_prior_source_ids"]
                or binding["probe_artifact"] != carriers[0]["artifact_id"]
                or binding["initial_context_artifact"] != carriers[1]["artifact_id"]
                or binding["global_entry_path"] != contract["original_global_path"]
                or binding["root_create_only_file_required"] is not True):
            raise RuntimeError("Original complete V2 source binding differs")
        current_plan = direct_dependency_plan(target)
        transformed_plan = json.loads(json.dumps(contract["original_dependency_plan"]))
        for item in transformed_plan:
            if item["kind"] == "PLANNED_EARLIER_FRESH_TARGET" and item["target_index"] == 1:
                if item["source"] != ZERO_ENTRY_POLICY["fresh_collar"]["predecessor"]:
                    raise RuntimeError("Original collar dependency identity differs")
                item["source"] = ZERO_ENTRY_POLICY["fresh_collar"]["source"]
        if current_plan != contract["current_dependency_plan"] or current_plan != transformed_plan:
            raise RuntimeError("Only the reviewed same-module collar source overlay is permitted")
        response_capture = record["original_create_file_response"]
        if response_capture.get("isError") is not False or not isinstance(response_capture.get("structuredContent"), dict):
            raise RuntimeError("Missing original successful create_file response")
        response = response_capture["structuredContent"]
        if set(response) != {"commit_sha"} or response["commit_sha"] != contract["original_binding_commit"]:
            raise RuntimeError("Original missing-file creation did not return the adopted commit")
        commit = json.loads(captured_text(reads[0]["value"], "Original single-file commit"))
        files = commit.get("files", [])
        if (commit.get("sha") != response["commit_sha"]
                or [p["sha"] for p in commit.get("parents", [])] != [contract["original_binding_parent"]]
                or len(files) != 1 or files[0].get("filename") != contract["original_global_path"]
                or files[0].get("status") != "added"
                or files[0].get("sha") != contract["original_binding_identity"]["git_blob"]):
            raise RuntimeError("Original creation commit is not the exact single added source file")
        expected_record = {
            "source_git_blob": source["git_blob"], "tool": "mcp__codex_apps__github_create_file",
            "request": {"repository_full_name": REPO, "branch": BRANCH, "path": contract["original_global_path"],
                        "content_identity": contract["original_binding_identity"], "sha_argument_supplied": False},
            "response": response, "response_disposition": "ORIGINAL_SUCCESS_RESULT_COLLECTED"}
        if admission["entries"][index - 1] != expected_record:
            raise RuntimeError("Original owner admission differs from its original creation response")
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
            "original_owner_admission": admission,
            "original_summary_record": contract["original_summary_record"], "original_summary_row": row,
            "original_native_entries": 0, "zero_entry_evidence": pins,
            "zero_entry_control_flow": "EXACT_PINNED_BLOCKER_BRANCH_SKIPS_SOLE_CHECK_TARGET_CALL_AND_NEVER_OVERWRITES_ENTERED_OUTCOMES",
            "original_binding_run_id_preserved_as_string": True,
            "original_failure_status_preserved": True, "current_dependency_plan": current_plan,
            "recursive_continuation": False}
    if set(validated) != set(CONTINUED_SOURCES) or len(adoption["unentered_zero_Popen"]) != 5:
        raise RuntimeError("Zero-entry evidence contains a different continuation source set")
    ZERO_ENTRY_AUTHORITIES.clear()
    ZERO_ENTRY_AUTHORITIES.update(validated)
    write_json("original_zero_entry/validated_authorities.json", validated)
    return validated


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
        raise RuntimeError("No unique Root zero-entry continuation admission block exists")
    begin = LIVE_ANCHOR_BODY.index(ROOT_ADMISSION_BEGIN) + len(ROOT_ADMISSION_BEGIN)
    end = LIVE_ANCHOR_BODY.index(ROOT_ADMISSION_END)
    if begin >= end:
        raise RuntimeError("Root continuation admission delimiters are reversed")
    raw_block = LIVE_ANCHOR_BODY[begin:end].strip()
    if raw_block.startswith("```") or raw_block.endswith("```"):
        raise RuntimeError("Root continuation admission must be raw JSON without Markdown fences")
    block = json.loads(raw_block)
    if (block.get("schema") != ZERO_ENTRY_POLICY["current_admission_schema"]
            or block.get("repository") != REPO or block.get("run_id") != RUN
            or type(block.get("run_id")) is not str or block.get("run_attempt") != 1 or block.get("head") != HEAD
            or block.get("manifest") != ident(MANIFEST_PATH.read_bytes())
            or block.get("zero_entry_adoption") != ZERO_ENTRY_POLICY["pins"]["adoption"]):
        raise RuntimeError("Root continuation creation admission belongs to a different authorized run")
    entries = block.get("entries", [])
    ids = [entry.get("source_git_blob") for entry in entries]
    if len(ids) > 6 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):
        raise RuntimeError("Root continuation admission set differs")
    matches = [entry for entry in entries if entry["source_git_blob"] == target["source"]["git_blob"]]
    if not matches and allow_absent:
        return None
    if len(matches) != 1:
        raise RuntimeError("Missing exact Root continuation create_file response")
    entry = matches[0]
    path = current_entry_path(target)
    expected_request = {"repository_full_name": REPO, "branch": BRANCH, "path": path,
                        "content_identity": binding_identity, "sha_argument_supplied": False}
    if (entry.get("tool") != "mcp__codex_apps__github_create_file"
            or entry.get("request") != expected_request
            or entry.get("response_disposition") != "ORIGINAL_SUCCESS_RESULT_COLLECTED"):
        raise RuntimeError("Only the original supported create_file response authorizes this continuation")
    result = entry.get("response", {})
    if set(result) != {"commit_sha"} or not re.fullmatch(r"[0-9a-f]{40}", result.get("commit_sha", "")):
        raise RuntimeError("Continuation creation requires its original commit_sha response")
    commit = api("/commits/" + result["commit_sha"], timeout=15)
    files = commit.get("files", [])
    if (commit.get("sha") != result["commit_sha"] or len(commit.get("parents", [])) != 1
            or len(files) != 1 or files[0].get("filename") != path
            or files[0].get("status") != "added" or files[0].get("sha") != binding_identity["git_blob"]):
        raise RuntimeError("Continuation creation commit is not the exact single added immutable file")
    return {"original_connector_record": entry, "commit": result["commit_sha"],
            "single_added_file_commit_verified": True,
            "creation_method_authority": "ROOT_CURRENT_FIRST_ENTRY_CREATE_FILE_ARGUMENTS_AND_SUCCESS_RESPONSE",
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
    if len(INITIAL_PROVIDER_MODULES) != 311:
        raise RuntimeError("Root source-binding wait requires the exact copied context")
    if (SUMMARY.get("continuation_paths_absent_before_probe") != list(CONTINUED_SOURCES)
            or SUMMARY.get("current_claim_paths_absent_before_probe") != [current_entry_path(t) for t in TARGETS]
            or set(ZERO_ENTRY_AUTHORITIES) != set(CONTINUED_SOURCES)):
        raise RuntimeError("First-entry wait lacks exact zero-entry evidence and initial current-claim absence")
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
        CONTROL_STAGE = "EXACT_ACCEPTED311_COPY_ONLY_HYDRATION"
        hydrate_providers()
        CONTROL_STAGE = "INITIAL_CONTEXT_METADATA_ARTIFACT"
        preserve_initial_context()
        CONTROL_STAGE = "WAIT_FOR_ROOT_ACTUAL17_FIRST_ENTRY_BINDINGS"
        await_root_bindings()
        CONTROL_STAGE = "FRESH_COLLAR_AND_FIVE_ORIGINAL_ZERO_ENTRY_SOURCE_CHECKS"
        SUMMARY["status"] = "RUNNING_FRESH_COLLAR_AND_FIVE_FIRST_ENTRY_CONTINUATIONS"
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
