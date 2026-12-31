"""Recover only fixed original ledger DATA; no archive member or exporter is executed.

Only two metadata GETs, one original ZIP GET, at most one unauthenticated signed
delivery, and bounded immutable Git blob POSTs are permitted. No retries,
ref/tree/commit/tag writes, export reruns, or native commands are implemented.
"""
import argparse
import base64
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import signal
import ssl
import stat
import struct
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
ACTOR_ID = 128518157
API = "https://api.github.com/repos/" + REPOSITORY
WORKFLOW_PATH = ".github/workflows/recover-physical-ledger-integration.yml"

TARGET = json.loads("{\"run_id\":52808964178,\"run_attempt\":1,\"job_id\":163465464303,\"head\":\"ae2f55c1961781490c2aff6dde3f47f5b698aa90\",\"workflow_path\":\".github/workflows/integrate-physical-ledger.yml\",\"artifact_id\":18266275085,\"artifact_name\":\"physical-ledger-integration-52808964178-1\",\"archive\":{\"bytes\":202928195,\"sha256\":\"2944151015e4a8565668229ea3180eaf4b7d2f9eb2990f5a03adde2aa45afb9d\"}}")
LIMITS = json.loads("{\"wall_seconds\":1800,\"request_seconds\":60,\"cpu_seconds\":900,\"address_space_bytes\":536870912,\"file_bytes\":268435456,\"event_bytes\":1048576,\"metadata_response_bytes\":65536,\"blob_response_bytes\":8192,\"error_response_bytes\":65536,\"redirect_response_bytes\":4096,\"raw_chunk_bytes\":524288,\"encoded_chunk_bytes\":708608,\"blob_request_bytes\":2101248,\"archive_gzip_bytes\":220200960,\"ledger_gzip_bytes\":83886080,\"chunks\":490,\"metadata_gets\":2,\"archive_gets\":1,\"signed_delivery_gets\":1,\"blob_posts\":490,\"requests\":494,\"received_bytes\":268435456,\"sent_bytes\":402653184,\"manifest_bytes\":1048576,\"receipt_bytes\":1048576,\"report_bytes\":1572864,\"report_total_bytes\":33554432,\"zip_members\":512,\"zip_directory_bytes\":2097152,\"zip_member_bytes\":536870912,\"zip_total_bytes\":3221225472,\"zip_name_bytes\":512,\"post_spacing_milliseconds\":1250,\"terminal_total_bytes\":2097152,\"terminal_frame_bytes\":12288,\"disk_bytes\":805306368}")
EXPECTED_MEMBERS = json.loads("{\"publication/admission.json\":{\"bytes\":98763,\"git_blob\":\"6cd40d61fa466fa4e78ba736f259a2a0be8f99f5\",\"sha256\":\"d9ef6f088aad0da214fc6bb442f53c531677c3e4f574dddd4ea7064d75a7fffb\"},\"publication/diagnostic.json\":{\"bytes\":633,\"sha256\":\"bbb55e890f45b4a832a5c61293ba36afecb9f8f9b844140a1c0ce81c0c6a5e94\",\"git_blob\":\"b28a55df1493a9392f295d0ed13bdd06ae3f571e\"},\"p196-ledger-integration-evidence/original-data/export/manifest.before.json\":{\"bytes\":55123794,\"git_blob\":\"4d6ef631240fa14c08d230d0050d172d1078f41c\",\"sha256\":\"582515b8654816193598f11d3854243f49d81ce924ae9e4c5f3e4c8c684c9186\"},\"p196-ledger-integration-evidence/original-data/export/manifest.after.json\":{\"bytes\":79922751,\"git_blob\":\"f83ee9927afff7a2067113a1909ba2980faf7ac2\",\"sha256\":\"442794b6ac8c07434748f37dd140be1c7d5387b601e1f3c0424f3ca2992b0d84\"},\"p196-ledger-integration-evidence/original-data/export/selected-bodies.jsonl\":{\"bytes\":58956642,\"git_blob\":\"04ff330cbe967483256a0779a650cb9b64e2f69c\",\"sha256\":\"2b416397390dff072c26bc1c90f2c03dd7f23a1df0da4501e7acb6110a7bdc95\"},\"p196-ledger-integration-evidence/original-data/export/manifest.patches.json\":{\"bytes\":41881852,\"git_blob\":\"350ab50ada7db713e28377742d9ef6aae0f3e29c\",\"sha256\":\"cf2e717535f8efed32ac214a730cf0e5bbcd45e1c087446ecf755b2c35f556eb\"},\"p196-ledger-integration-evidence/original-data/export/repair-report.json\":{\"bytes\":4427,\"git_blob\":\"46bf4cbe4bff08ecad18fc814896e350b8ff9bcb\",\"sha256\":\"e5e4b761a100da2a80d68898e777e4bf86265ba154caa600bad4d5dc380afc98\"},\"p196-ledger-integration-evidence/original-data/export/selection.json\":{\"bytes\":319208,\"git_blob\":\"23893d849d4f6f50c4594947632ebd7f4181f9a8\",\"sha256\":\"4e3ab4ddd06a36b7bc5ceaee902d6c38748022c8545e832d4e6f53f8de7f3917\"},\"p196-ledger-integration-wire/bundle/integrate_post14d.py\":{\"bytes\":55438,\"sha256\":\"a071d61d43f3e4c184596bbb67f35bc9dc673913041dfba8c47d4660e2f46e60\",\"git_blob\":\"c14d267b0063afdd3c6929ec092adddf5e96e016\"},\"p196-ledger-integration-wire/bundle/post14d-spec.json\":{\"bytes\":9245,\"sha256\":\"23a1a059a04f1194b470ac78becd3ed3242fdd03f9eff5422d641554304008de\",\"git_blob\":\"aaeae6a24c8d48a358fdf425ced23ec28569f884\"},\"p196-ledger-integration-wire/bundle/test_integrate_post14d.py\":{\"bytes\":23222,\"sha256\":\"e7ba6d7d1951aa3a5caf5754d6007314f293e9525dc7ae108a5bc0c1ac4a6e8e\",\"git_blob\":\"8de5c88ddcb65a3e3c0df1d90563a75dd160cad9\"},\"p196-ledger-integration-wire/bundle/repair_physical_ledger.py\":{\"bytes\":41370,\"sha256\":\"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc\",\"git_blob\":\"0418c21fcee6b6d5909ae4c807c8e2c9819ea919\"},\"p196-ledger-integration-wire/bundle/physical_migration.py\":{\"bytes\":18001,\"sha256\":\"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece\",\"git_blob\":\"a4087535605e2566318d0efec5c68f14705d8e4e\"},\"p196-ledger-integration-wire/bundle/generation_runner.py\":{\"bytes\":39997,\"sha256\":\"9ed81e236f74261ddb934bfdac2ee152fffeb0b5859f3178b8aefbe3fe7a3da3\",\"git_blob\":\"ac3fd6311a084c049cef0809f43d7c03a2eec355\"},\"p196-ledger-integration-wire/bundle/outercatalog_driver.py\":{\"bytes\":51755,\"sha256\":\"e8c62a91f2fbb27c6c932895de57dee43a21797e79523d173dbca0323ada2a28\",\"git_blob\":\"cce6969b18d8f4926751d9afee9deb9bb56573f1\"},\"p196-ledger-integration-wire/bundle/restore.py\":{\"bytes\":6776,\"sha256\":\"472bf2c9da3371755fc077f05253b751ddc8d971dedae74512f53809137ce910\",\"git_blob\":\"0335063a6a3ecac90f8f3e5f6f61675919ee8604\"},\"p196-ledger-integration-wire/bundle/export-plan.json\":{\"bytes\":12788,\"sha256\":\"e2a7a12fdfb4677d709c5ae89233b56b7dc830500e7108fec21d520756a66893\",\"git_blob\":\"303d16c28912921a4425a87737510432d26c6fe0\"},\"p196-ledger-integration-wire/bundle/export-execution.json\":{\"bytes\":17058,\"sha256\":\"430935d94208ce740d0cd0873013a370d5c899ad05747ab17ea318c81be87b09\",\"git_blob\":\"e709ffe1c1614d5168f39863e2f521fe09aa1fc5\"},\"p196-ledger-integration-wire/bundle/member-inventory.json\":{\"bytes\":34282,\"sha256\":\"c2304e279abe1e309784c41701caca050e6d15dab22f192b765a821dea3abf2d\",\"git_blob\":\"9228f2caa3cd2022f8528a953836aedd635be711\"},\"p196-ledger-integration-wire/bundle/runtime-spec.json\":{\"bytes\":13621,\"sha256\":\"3a57938efa15a5e9783b7ecb20b5ed127efe6d79ac794189a20c048059632568\",\"git_blob\":\"69a5f747bb90beaf6a68c24244b89ec44cc2b569\"},\"p196-ledger-integration-wire/bundle/integration_controller.py\":{\"bytes\":62775,\"sha256\":\"43c44b72727997dc2ecd82a60246e482ffc344fae0b6f3648a608be217049979\",\"git_blob\":\"aa0c91a775b9f4c37cf34cca9b58c2b4feb0db8c\"},\"p196-ledger-integration-wire/bundle/test_integration_controller.py\":{\"bytes\":12216,\"sha256\":\"48d023fc95387df59268c7fb8a33566d3ab1b878a67a930f573db6b67868c615\",\"git_blob\":\"aaafea9384377caa629b2efab7c4455836b51ce1\"},\"p196-ledger-integration-wire/bundle/declared-operations.json\":{\"bytes\":3268143,\"sha256\":\"01f711047e6a6d3605edec3a6cebeba518c7f60a6a23e2a34555f241970793aa\",\"git_blob\":\"96d12e7406a97edd291aa4b73e9e0549e2fbb0c7\"},\"p196-ledger-integration-wire/bundle/complete-modifications.json\":{\"bytes\":2237954,\"sha256\":\"3211b682aa197169b471f204d4d0d6e8de84062aad1cdd43fa60004bc9a6f654\",\"git_blob\":\"78a19d2a52997b3c76f251d6824463922a6093e6\"},\"p196-ledger-integration-wire/SOURCE.json\":{\"bytes\":2575189,\"sha256\":\"6febc7202421307ae1bf2cbfff7733e094d1e707602a02c2eaf37c006cf54c25\",\"git_blob\":\"3697774fb8b1215c9e59810b773db12c4983a837\"},\"p196-ledger-integration-evidence/inputs/Root-DATA-adoption.json\":{\"git_blob\":\"cf1a9624437e7c8cbecc973a084dde3aee3cbcbd\",\"bytes\":9345,\"sha256\":\"1669f655fd23c8dbb1db7fddcd7d71201dbf779961430625889fb35e21730584\"},\"p196-ledger-integration-evidence/inputs/actual-export-binding.json\":{\"git_blob\":\"c06b8eec63513fb561b551b153edbe3982e84785\",\"bytes\":2610,\"sha256\":\"4cb7035d032c840110ff36524bfc1e4c19e4989710fc3cd62f9d69335f44a04b\"},\"p196-ledger-integration-evidence/inputs/post14d-source-adoption.json\":{\"bytes\":2038,\"sha256\":\"2f95d7420c3c5caf37fdfb39aba9eb316834ac4d51edfd3307cd50e837fee5b9\",\"git_blob\":\"d6c21b2e226aea438e192c7da2bb5a3e3c58ccd9\"},\"p196-ledger-integration-evidence/inputs/recovery-manifest.json\":{\"git_blob\":\"85d6532e35969eeea58a15528db98f764d6ba2f8\",\"bytes\":74068,\"sha256\":\"a4e09d9f5a1ae1324b0d241168a5a98a4802ea3042b58bb01e156361ec1b07ef\"},\"p196-ledger-integration-wire/Root-controls.json\":{\"bytes\":8492,\"sha256\":\"e490280b3a0bff8aea7a35ef88865c5d1627eb3ac4b0b34221d002a51f7285cf\",\"git_blob\":\"02875936c1e793b9cbd6e914d841e19f272d90f4\"},\"p196-ledger-integration-wire/bundle/Root-controls.json\":{\"bytes\":8492,\"sha256\":\"e490280b3a0bff8aea7a35ef88865c5d1627eb3ac4b0b34221d002a51f7285cf\",\"git_blob\":\"02875936c1e793b9cbd6e914d841e19f272d90f4\"},\"p196-ledger-integration-evidence/inputs/Root-controls.json\":{\"bytes\":8492,\"sha256\":\"e490280b3a0bff8aea7a35ef88865c5d1627eb3ac4b0b34221d002a51f7285cf\",\"git_blob\":\"02875936c1e793b9cbd6e914d841e19f272d90f4\"},\"p196-ledger-integration-wire/root_source_review.json\":{\"bytes\":1796,\"sha256\":\"3d906a8d245dffa94897b9d5a196339df7e4c41242583079a043f7554afa9bad\",\"git_blob\":\"d20f8ec47a77f1db0aa4b36a611fba8bd61fe9ad\"},\"p196-ledger-integration-wire/independent_source_review.json\":{\"bytes\":7060,\"sha256\":\"b74c2c7e10fd9f8ee2830d2d7848bff02730b8406c272aecd8ac7bb6e6f4cdc4\",\"git_blob\":\"f9c94af2c246daa40254636a902536ccec2e6288\"},\"p196-ledger-integration-wire/root_input_review.json\":{\"bytes\":3803,\"sha256\":\"807bde5a79594d3c3b0c388f7dc21f319ded2d2179a0c79ea16437ece2a08ec0\",\"git_blob\":\"361c2219f783e72cff74e078392a488eb921c72f\"},\"p196-ledger-integration-evidence/inputs/ownership.json\":{\"bytes\":2951,\"sha256\":\"05af693517dfdb4b974886732d6273c83e379968c9a519bc799bde0567a695fc\",\"git_blob\":\"621874fdb66601d79584910b7c2b58b86a0f1c1f\"}}")
DIAGNOSTICS = json.loads("[\"p196-ledger-integration-evidence/phases/25-isolated-baseline.stderr\",\"p196-ledger-integration-evidence/phases/25-isolated-baseline.stdout\",\"p196-ledger-integration-evidence/phases/25-isolated-baseline.result.json\",\"p196-ledger-integration-evidence/phases/23-isolated-clone.stderr\",\"p196-ledger-integration-evidence/phases/23-isolated-clone.stdout\",\"p196-ledger-integration-evidence/phases/23-isolated-clone.result.json\",\"p196-ledger-integration-evidence/phases/24-isolated-checkout.stderr\",\"p196-ledger-integration-evidence/phases/24-isolated-checkout.stdout\",\"p196-ledger-integration-evidence/phases/24-isolated-checkout.result.json\",\"p196-ledger-integration-evidence/phases/22-post14d-integration.stderr\",\"p196-ledger-integration-evidence/phases/22-post14d-integration.stdout\",\"p196-ledger-integration-evidence/phases/22-post14d-integration.result.json\",\"p196-ledger-integration-evidence/execution.json\",\"p196-ledger-integration-evidence/failure.json\",\"publication/diagnostic.json\",\"publication/admission.json\",\"p196-ledger-integration-evidence/wrapper-cases.json\",\"p196-ledger-integration-evidence/post14d-cases.json\",\"p196-ledger-integration-evidence/phases/01-cases-wrapper.stdout\",\"p196-ledger-integration-evidence/phases/01-cases-wrapper.stderr\",\"p196-ledger-integration-evidence/phases/01-cases-wrapper.result.json\",\"p196-ledger-integration-evidence/phases/02-cases-post14d.stdout\",\"p196-ledger-integration-evidence/phases/02-cases-post14d.stderr\",\"p196-ledger-integration-evidence/phases/02-cases-post14d.result.json\",\"p196-ledger-integration-evidence/inputs/Root-controls.json\",\"p196-ledger-integration-evidence/inputs/bootstrap.json\",\"p196-ledger-integration-evidence/inputs/Root-DATA-adoption.json\",\"p196-ledger-integration-evidence/inputs/actual-export-binding.json\",\"p196-ledger-integration-evidence/inputs/post14d-source-adoption.json\",\"p196-ledger-integration-evidence/inputs/ownership.json\",\"p196-ledger-integration-evidence/inputs/recovery-manifest.json\",\"p196-ledger-integration-wire/Root-controls.json\",\"p196-ledger-integration-wire/bootstrap.json\",\"p196-ledger-integration-wire/root_source_review.json\",\"p196-ledger-integration-wire/independent_source_review.json\",\"p196-ledger-integration-wire/root_input_review.json\",\"p196-ledger-integration-wire/bundle/runtime-spec.json\",\"p196-ledger-integration-wire/bundle/post14d-spec.json\",\"p196-ledger-integration-wire/bundle/integration_controller.py\",\"p196-ledger-integration-wire/bundle/integrate_post14d.py\",\"p196-ledger-integration-wire/bundle/test_integration_controller.py\",\"p196-ledger-integration-wire/bundle/test_integrate_post14d.py\",\"p196-ledger-integration-evidence/integration/terminal.json\",\"p196-ledger-integration-evidence/integration/integration-report.json\",\"p196-ledger-integration-evidence/integration/candidate-plan.json\"]")

LEDGER_MEMBER = "p196-ledger-integration-evidence/original-data/export/manifest.after.json"
OPTIONAL_DIAGNOSTICS = json.loads("[\"p196-ledger-integration-evidence/integration/failure.json\"]")
REPORTS = DIAGNOSTICS + OPTIONAL_DIAGNOSTICS
INTEGRATION_OUTPUTS = json.loads("[\"p196-ledger-integration-evidence/integration/fixed14d.manifest.json\",\"p196-ledger-integration-evidence/integration/integrated.manifest.json\",\"p196-ledger-integration-evidence/integration/integration.patches.json\",\"p196-ledger-integration-evidence/integration/source-pairs.jsonl\",\"p196-ledger-integration-evidence/integration/operation-accounting.json\",\"p196-ledger-integration-evidence/integration/candidate-plan.json\",\"p196-ledger-integration-evidence/integration/integration-report.json\",\"p196-ledger-integration-evidence/integration/terminal.json\"]")
INTEGRATION_TARGET = json.loads("{\"commit\":\"09c8a77d746ae3e26f4dce9f037e76930324c4af\",\"tree\":\"64de60d1218e6994aba295a499e03fdf796904b0\"}")
INTEGRATION_CASES = json.loads("{\"post14d\":{\"count\":18,\"methods\":[\"test_01_all_three_ownership_classes_and_whole_inverses\",\"test_02_all_unselected_bytes_and_statuses_are_literal\",\"test_03_mutated_complete_source_pair_refuses\",\"test_04_unlisted_tree_change_refuses\",\"test_05_addition_collision_and_duplicate_domain_refuse\",\"test_06_stale_historical_inverse_refuses\",\"test_07_immutable_and_unowned_changes_refuse\",\"test_08_mode_and_baseline_identity_changes_refuse\",\"test_09_historical_approval_bytes_cannot_be_refreshed\",\"test_10_duplicate_json_and_invalid_patch_refuse\",\"test_11_complete_stage_root_and_parent_directory_hashes\",\"test_12_missing_actual_binding_and_unsafe_input_refuse\",\"test_13_bounded_failure_diagnostics_preserve_refusal_identity\",\"test_14_exact_preexisting_owner_is_added_with_complete_inverse\",\"test_15_admission_requires_exact_ledger_operation_bodies_and_tree_tuples\",\"test_16_baseline_move_edit_and_alias_ownership_collisions_refuse\",\"test_17_partial_exact_admission_domain_refuses\",\"test_18_existing_owner_cannot_be_relabelled_as_a_new_admission\"]},\"wrapper\":{\"count\":12,\"methods\":[\"test01_exact_six_export_pins_required\",\"test02_unsafe_zip_names_refuse\",\"test03_zip_metadata_and_duplicate_names_refuse\",\"test04_phase_exit_stream_and_cleanup_are_all_required\",\"test05_complete_nonzero_gate_is_failure_not_custody_loss\",\"test06_single_manifest_delta_only\",\"test07_current_baseline_commit_tree_required\",\"test08_map_blob_and_pack_caps_are_measured\",\"test09_expired_or_second_attempt_authority_refuses\",\"test10_publication_is_fresh_named_custody_only\",\"test11_changed_input_pin_or_carrier_scope_refuses\",\"test12_final_generation_and_native_credit_stay_unbound\"]}}")
EXPECTED_FILE_COUNT = 412
GUARD_CASES = json.loads("[\"complete-file-identity-and-exact-snapshot\",\"single-file-overflow\",\"combined-byte-overflow\",\"combined-file-count-overflow\",\"symlink-refusal\",\"directory-bound\"]")
LEDGER_QUALIFICATION = "The selected ledger-after carrier remains the already accepted fixed14d input, not the new integrated map. All eight current integration outputs remain mandatory complete ZIP members and are joined to their original SUCCESS terminal and report. Their actual identities are recovered from those original bytes; no successful current DATA, inverse execution, candidate, canonical gate or native acceptance is invented. The complete 2575189-byte producer SOURCE remains mandatory with its exact whole identity but is excluded from the unchanged 1572864-byte individual-report envelope. All original members and raw phase, stream, case and cleanup records remain in the exact archive. The previous isolated-baseline failure remains failed."
ROOTS = set(["p196-ledger-integration-evidence","p196-ledger-integration-wire","p196-ledger-integration-private","publication"])
RUN_URL = API + "/actions/runs/" + str(TARGET["run_id"])
ARTIFACT_URL = API + "/actions/artifacts/" + str(TARGET["artifact_id"])
ZIP_URL = ARTIFACT_URL + "/zip"
BLOB_URL = API + "/git/blobs"
DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")

class Stop(Exception):
    pass


def need(value, code):
    if not value:
        raise Stop(code)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")


def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def constant(_):
        raise Stop("NONFINITE_JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constant)


def pin(value):
    return (isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 1048576
            and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]))


def regular_bytes(path, maximum):
    path = Path(path)
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and st.st_size <= maximum, "INPUT_FILE_SCOPE")
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    after = path.lstat()
    need((st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), "INPUT_FILE_CHANGED")
    need(len(raw) == st.st_size and len(raw) <= maximum, "INPUT_FILE_LIMIT")
    return raw


def validate_selection(selected):
    need(set(selected) == {"schema", "repository", "repository_id", "actor_id", "branch",
                          "workflow_path", "target", "limits", "programs", "main_before",
                          "source_review", "permission_scope", "execution"}, "SELECTION_FIELDS")
    need(selected["schema"] == "p196-fixed-python-evidence-transfer-selection-v1"
         and selected["repository"] == REPOSITORY and selected["repository_id"] == REPOSITORY_ID
         and selected["actor_id"] == ACTOR_ID and selected["branch"] == "main"
         and selected["workflow_path"] == WORKFLOW_PATH, "SELECTION_SCOPE")
    need(selected["target"] == TARGET and selected["limits"] == LIMITS, "FIXED_TARGET_OR_LIMITS")
    need(selected["permission_scope"] == {
        "actions": "read", "contents": "write", "write_endpoint": BLOB_URL,
        "write_method": "POST", "ref_tree_commit_tag_writes": False,
        "archive_execution": False, "workflow_rerun": False, "native_execution": False,
    }, "PERMISSION_SCOPE")
    need(selected["execution"] is None and pin(selected["source_review"]), "CURRENT_ROOT_REVIEW_REQUIRED")
    before = selected["main_before"]
    need(isinstance(before, dict) and set(before) == {"commit", "tree"}
         and all(isinstance(before[k], str) and re.fullmatch(r"[0-9a-f]{40}", before[k])
                 and before[k] != "0" * 40 for k in before), "CURRENT_MAIN_BEFORE_REQUIRED")
    need(set(selected["programs"]) == {"relay.py", "test_relay.py"}
         and all(pin(x) for x in selected["programs"].values()), "PROGRAM_PINS")


def event_binding(selected, event, env):
    validate_selection(selected)
    head = env.get("GITHUB_SHA", "")
    before = selected["main_before"]["commit"]
    need(re.fullmatch(r"[0-9a-f]{40}", head) is not None and head not in (before, "0" * 40),
         "EVENT_HEAD")
    need(env.get("GITHUB_REPOSITORY") == REPOSITORY
         and env.get("GITHUB_REPOSITORY_ID") == str(REPOSITORY_ID)
         and env.get("GITHUB_ACTOR_ID") == str(ACTOR_ID)
         and env.get("GITHUB_RUN_ATTEMPT") == "1"
         and env.get("GITHUB_EVENT_NAME") == "push"
         and env.get("GITHUB_REF") == "refs/heads/main"
         and env.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + WORKFLOW_PATH + "@refs/heads/main"
         and env.get("GITHUB_WORKFLOW_SHA") == head, "EXACT_WORKFLOW_ENVIRONMENT")
    run_id = env.get("GITHUB_RUN_ID", "")
    need(run_id.isdigit() and int(run_id) > 0 and int(run_id) != TARGET["run_id"], "TRANSFER_RUN")
    need(event.get("created") is False and event.get("deleted") is False
         and event.get("forced") is False and event.get("ref") == "refs/heads/main"
         and event.get("before") == before and event.get("after") == head
         and event.get("repository", {}).get("id") == REPOSITORY_ID
         and event.get("repository", {}).get("full_name") == REPOSITORY
         and event.get("sender", {}).get("id") == ACTOR_ID, "EXACT_PUSH_EVENT")
    return {"run_id": int(run_id), "attempt": 1, "head": head, "before": before,
            "source_review": selected["source_review"]}


def delivery_url(url):
    need(isinstance(url, str) and 0 < len(url) <= 16384, "DELIVERY_LOCATION_LENGTH")
    p = urllib.parse.urlsplit(url)
    need(p.scheme == "https" and p.port in (None, 443) and p.username is None
         and p.password is None and not p.fragment and p.hostname is not None
         and re.fullmatch(r"[a-z0-9.-]+", p.hostname) is not None
         and any(p.hostname.endswith(suffix) for suffix in DOWNLOAD_SUFFIXES)
         and not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL_SCOPE")
    return url


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


def safe_error(exc):
    if isinstance(exc, Stop) and re.fullmatch(r"[A-Z0-9_]{1,96}", str(exc)):
        return str(exc)
    if isinstance(exc, (TimeoutError, urllib.error.URLError)):
        return "TRANSPORT_FAILURE"
    if isinstance(exc, MemoryError):
        return "MEMORY_FAILURE"
    if isinstance(exc, (OSError, ValueError, TypeError, KeyError)):
        return "LOCAL_OR_RESPONSE_FAILURE"
    return "UNEXPECTED_FAILURE"


def response_headers(response):
    result = {}
    for name in ("X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Used",
                 "X-RateLimit-Reset", "Retry-After"):
        value = response.headers.get(name)
        if value is not None and re.fullmatch(r"[0-9]{1,20}", value):
            result[name.lower()] = int(value)
    request_id = response.headers.get("X-GitHub-Request-Id")
    if request_id is not None and re.fullmatch(r"[A-Za-z0-9:._-]{1,128}", request_id):
        result["request_id"] = request_id
    return result


def verify_run(value):
    need(value.get("id") == TARGET["run_id"] and value.get("run_attempt") == TARGET["run_attempt"]
         and value.get("head_sha") == TARGET["head"] and value.get("head_branch") == "main"
         and value.get("event") == "push" and value.get("status") == "completed"
         and value.get("conclusion") == "failure" and value.get("path") == TARGET["workflow_path"]
         and value.get("repository", {}).get("id") == REPOSITORY_ID
         and value.get("head_repository", {}).get("id") == REPOSITORY_ID,
         "SOURCE_RUN_METADATA")


def verify_artifact(value):
    run = value.get("workflow_run", {})
    need(value.get("id") == TARGET["artifact_id"] and value.get("name") == TARGET["artifact_name"]
         and value.get("size_in_bytes") == TARGET["archive"]["bytes"] and value.get("expired") is False
         and value.get("digest") == "sha256:" + TARGET["archive"]["sha256"]
         and value.get("url") == ARTIFACT_URL and value.get("archive_download_url") == ZIP_URL
         and run.get("id") == TARGET["run_id"] and run.get("head_sha") == TARGET["head"]
         and run.get("head_branch") == "main" and run.get("repository_id") == REPOSITORY_ID
         and run.get("head_repository_id") == REPOSITORY_ID, "SOURCE_ARTIFACT_METADATA")



class SecretScan:
    def __init__(self, token):
        self.patterns = (token.encode("ascii"), base64.b64encode(token.encode("ascii")))
        self.tail = b""
        self.keep = max(map(len, self.patterns)) - 1

    def update(self, raw):
        value = self.tail + raw
        need(all(p not in value for p in self.patterns), "PRIVATE_BYTES_REJECTED")
        self.tail = value[-self.keep:] if self.keep else b""


class CapWriter:
    def __init__(self, stream, cap):
        self.stream, self.cap, self.count = stream, cap, 0

    def write(self, raw):
        need(self.count + len(raw) <= self.cap, "COMPRESSED_OUTPUT_LIMIT")
        self.stream.write(raw)
        self.count += len(raw)
        return len(raw)

    def flush(self):
        self.stream.flush()

    def tell(self):
        return self.count


def file_identity(path, maximum, deadline, token=None):
    path = Path(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
         and 0 <= before.st_size <= maximum, "WHOLE_FILE_SCOPE")
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    scan = SecretScan(token) if token else None
    length = 0
    with path.open("rb") as stream:
        while True:
            deadline()
            raw = stream.read(65536)
            if not raw:
                break
            length += len(raw)
            need(length <= maximum, "WHOLE_FILE_LIMIT")
            if scan:
                scan.update(raw)
            sha.update(raw); git.update(raw)
    after = path.lstat()
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)
         and length == before.st_size, "WHOLE_FILE_CHANGED")
    return {"bytes": length, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def gzip_file(source, destination, expected, cap, deadline):
    need(file_identity(source, LIMITS["file_bytes"], deadline) == expected,
         "GZIP_SOURCE_IDENTITY")
    with Path(source).open("rb") as src, Path(destination).open("xb") as dst:
        bounded = CapWriter(dst, cap)
        with gzip.GzipFile(filename="", mode="wb", fileobj=bounded,
                           compresslevel=6, mtime=0) as encoded:
            while True:
                deadline()
                raw = src.read(65536)
                if not raw:
                    break
                encoded.write(raw)
        dst.flush(); os.fsync(dst.fileno())
    compressed = file_identity(destination, cap, deadline)
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(expected["bytes"]).encode() + b"\0")
    length = 0
    with gzip.open(destination, "rb") as restored:
        while True:
            deadline()
            raw = restored.read(min(65536, expected["bytes"] + 1 - length))
            if not raw:
                break
            length += len(raw)
            need(length <= expected["bytes"], "GZIP_EXPANSION_LIMIT")
            sha.update(raw); git.update(raw)
    need({"bytes": length, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()} == expected,
         "GZIP_COMPLETE_INVERSE")
    need(file_identity(source, LIMITS["file_bytes"], deadline) == expected,
         "GZIP_SOURCE_AFTER")
    return {"compression": "gzip", "compresslevel": 6, "mtime": 0,
            "original_identity": expected, "compressed_identity": compressed,
            "complete_roundtrip_verified": True}


def zip_directory_scope(path):
    size = Path(path).stat().st_size
    with Path(path).open("rb") as stream:
        stream.seek(max(0, size - 65557))
        tail = stream.read(65557)
    where = tail.rfind(b"PK\x05\x06")
    need(where >= 0 and where + 22 <= len(tail), "ZIP_EOCD")
    sig, disk, cd_disk, disk_count, count, cd_size, cd_offset, comment = struct.unpack(
        "<4s4H2IH", tail[where:where + 22])
    absolute = max(0, size - 65557) + where
    need(disk == 0 and cd_disk == 0 and disk_count == count
         and 0 < count <= LIMITS["zip_members"]
         and count != 65535 and cd_size != 4294967295 and cd_offset != 4294967295,
         "ZIP_SINGLE_DISK_BOUNDED_COUNT")
    need(cd_size <= LIMITS["zip_directory_bytes"] and cd_offset + cd_size <= absolute
         and absolute + 22 + comment == size, "ZIP_DIRECTORY_BOUNDS")
    return {"member_count": count, "central_directory_bytes": cd_size,
            "central_directory_offset": cd_offset, "eocd_offset": absolute}


def member_scope(info):
    name = info.filename
    need(name == info.orig_filename and isinstance(name, str) and name.isascii()
         and len(name.encode("ascii")) <= LIMITS["zip_name_bytes"]
         and re.fullmatch(r"[A-Za-z0-9._/-]+", name) is not None,
         "ZIP_MEMBER_NAME")
    pieces = name.rstrip("/").split("/")
    need(pieces and pieces[0] in ROOTS and all(p not in ("", ".", "..") for p in pieces)
         and not name.startswith("/"), "ZIP_MEMBER_ROOT_OR_TRAVERSAL")
    need((info.flag_bits & ~(0x800 | 0x08 | 0x02 | 0x04)) == 0
         and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
         "ZIP_MEMBER_FLAGS_OR_METHOD")
    mode = (info.external_attr >> 16) & 0o170000
    need(mode in (0, stat.S_IFREG, stat.S_IFDIR)
         and ((not info.is_dir() and mode != stat.S_IFDIR)
              or (info.is_dir() and mode != stat.S_IFREG)), "ZIP_MEMBER_TYPE")
    need(0 <= info.file_size <= LIMITS["zip_member_bytes"]
         and 0 <= info.compress_size <= TARGET["archive"]["bytes"]
         and 0 <= info.header_offset < TARGET["archive"]["bytes"], "ZIP_MEMBER_SIZE")
    need(not info.is_dir() or info.file_size == 0, "ZIP_DIRECTORY_PAYLOAD")
    return {"path": name, "bytes": info.file_size, "compressed_bytes": info.compress_size,
            "CRC32": info.CRC, "method": info.compress_type, "flags": info.flag_bits,
            "external_attr": info.external_attr, "header_offset": info.header_offset,
            "directory": info.is_dir()}


def snapshot_join(inventory, output):
    """Join the complete ZIP member set to the original independent upload guard."""
    admission_raw = regular_bytes(output / ("report-%03d.bin" % REPORTS.index("publication/admission.json")),
                                  LIMITS["report_bytes"])
    diagnostic_raw = regular_bytes(output / ("report-%03d.bin" % REPORTS.index("publication/diagnostic.json")),
                                   LIMITS["report_bytes"])
    admission, diagnostic = parse(admission_raw), parse(diagnostic_raw)
    need(admission.get("schema") == "p196.post14d.upload-admission.complete.v1"
         and admission.get("status") == "BOUNDED_COMPLETE_SELECTED_SET"
         and admission.get("self_excluded") == "publication/admission.json"
         and admission.get("uploaded_root") == "p196-ledger-integration-upload",
         "ORIGINAL_ADMISSION_SCOPE")
    need(diagnostic.get("schema") == "p196.post14d.upload-admission.v1"
         and diagnostic.get("status") == "ADMITTED"
         and diagnostic.get("complete_artifact_admitted") is True
         and diagnostic.get("payloads_modified") is False
         and diagnostic.get("selected_inventory") == identity(admission_raw)
         and diagnostic.get("failure") is None, "ORIGINAL_ADMISSION_JOIN")
    cases = diagnostic.get("owned_cases", {})
    need(cases.get("actual") is True and cases.get("count") == 6
         and cases.get("passed") == GUARD_CASES, "ORIGINAL_SIX_GUARD_CASES")
    selection = admission.get("selection", {})
    rows = selection.get("files")
    need(isinstance(rows, list) and len(rows) == EXPECTED_FILE_COUNT - 2
         and selection.get("file_count") == len(rows)
         and selection.get("complete_existing_selected_set") is True,
         "ORIGINAL_SNAPSHOT_COUNT")
    selected = {}
    for row in rows:
        need(isinstance(row, dict) and set(row) == {"path", "identity"}
             and isinstance(row["path"], str) and row["path"] not in selected
             and row["path"] not in ("publication/admission.json", "publication/diagnostic.json"),
             "ORIGINAL_SNAPSHOT_ROW")
        selected[row["path"]] = row["identity"]
    actual = {row["path"]: row["identity"] for row in inventory if not row["directory"]}
    need(len(actual) == EXPECTED_FILE_COUNT, "COMPLETE_SNAPSHOT_FILE_COUNT")
    selected["publication/admission.json"] = identity(admission_raw)
    selected["publication/diagnostic.json"] = identity(diagnostic_raw)
    need(actual == selected, "COMPLETE_SNAPSHOT_IDENTITY_DOMAIN")
    total = sum(row["identity"]["bytes"] for row in rows)
    snap = admission.get("snapshot", {})
    need(selection.get("total_bytes") == total and snap.get("total_bytes") == total
         and snap.get("file_count") == len(rows)
         and snap.get("every_complete_identity_verified") is True
         and snap.get("original_payloads_modified") is False, "COMPLETE_SNAPSHOT_TOTAL")
    return {"admission": identity(admission_raw), "diagnostic": identity(diagnostic_raw),
            "complete_file_count": len(actual), "complete_original_snapshot_join": True,
            "original_guard_cases": cases, "current_integration_acceptance": None,
            "native_acceptance": None}


def integration_output_join(inventory, output):
    """Authenticate original integration DATA, without accepting its failed wrapper."""
    actual = {row["path"]: row["identity"] for row in inventory if not row["directory"]}
    prefix = "p196-ledger-integration-evidence/integration/"
    need(set(INTEGRATION_OUTPUTS).issubset(actual), "COMPLETE_INTEGRATION_MEMBER_DOMAIN")
    def captured(name):
        need(name in REPORTS and name in actual, "CAPTURED_INTEGRATION_REPORT")
        raw = regular_bytes(output / ("report-%03d.bin" % REPORTS.index(name)), LIMITS["report_bytes"])
        need(identity(raw) == actual[name], "COMPLETE_INTEGRATION_REPORT_CUSTODY")
        return parse(raw)
    terminal = captured(prefix + "terminal.json")
    report = captured(prefix + "integration-report.json")
    plan = captured(prefix + "candidate-plan.json")
    outputs = {name[len(prefix):]: actual[name] for name in INTEGRATION_OUTPUTS
               if name != prefix + "terminal.json"}
    need(terminal.get("schema") == "p196.post14d.terminal.v1"
         and terminal.get("status") == "SUCCESS"
         and terminal.get("actual_export_authenticated") is True
         and terminal.get("native_commands") == 0 and terminal.get("refs_changed") is False,
         "ORIGINAL_INTEGRATION_TERMINAL_SCOPE")
    need(terminal.get("outputs") == outputs, "COMPLETE_INTEGRATION_OUTPUT_IDENTITIES")
    preceding = {name: value for name, value in outputs.items() if name != "integration-report.json"}
    need(report.get("schema") == "p196.post14d.integration-report.v1"
         and report.get("status") == "EXACT_INTEGRATED_SOURCE_EXPORT_ONLY"
         and report.get("output_identities_before_report") == preceding,
         "INTEGRATION_REPORT_OUTPUT_IDENTITIES")
    need(report.get("before") == outputs["fixed14d.manifest.json"]
         and report.get("after") == outputs["integrated.manifest.json"]
         and report.get("candidate_plan") == outputs["candidate-plan.json"]
         and outputs["fixed14d.manifest.json"] == actual[LEDGER_MEMBER],
         "INTEGRATION_LEDGER_AND_PLAN_JOINS")
    need(report.get("whole_manifest_inverse") is True
         and report.get("historical_approval_records") == 227
         and report.get("repository_mutated") is False
         and report.get("git_objects_created") is False and report.get("refs_changed") is False
         and report.get("native_commands") == 0 and report.get("actual_candidate") is None,
         "ORIGINAL_INTEGRATION_REPORT_SCOPE")
    need(plan.get("base_commit") == INTEGRATION_TARGET["commit"]
         and plan.get("base_tree") == INTEGRATION_TARGET["tree"]
         and plan.get("ordered_parents") == [INTEGRATION_TARGET["commit"]]
         and plan.get("actual_commit") is None and plan.get("actual_tree_created") is False
         and isinstance(plan.get("tree"), str) and re.fullmatch(r"[0-9a-f]{40}", plan["tree"]),
         "ORIGINAL_INERT_INTEGRATION_PLAN")
    cases = {}
    for suite, selected in INTEGRATION_CASES.items():
        name = "p196-ledger-integration-evidence/" + suite + "-cases.json"
        value = captured(name)
        methods = value.get("methods")
        need(value.get("schema") == "p196.post14d.runtime-integration.v1.owned-cases"
             and value.get("suite") == suite and value.get("count") == selected["count"]
             and value.get("complete") is True and value.get("successful") is True
             and value.get("failures") == value.get("errors") == value.get("skips") == 0
             and value.get("native_commands") == 0
             and isinstance(methods, list) and len(methods) == selected["count"]
             and all(isinstance(name, str) for name in methods)
             and len(set(methods)) == len(methods)
             and sorted(name.rsplit(".", 1)[-1] for name in methods) == sorted(selected["methods"]),
             "ORIGINAL_INTEGRATION_OWNED_CASES")
        cases[suite] = {"identity": actual[name], "count": value["count"],
                        "complete": True, "successful": True, "methods": methods}
    return {"schema": "p196.original-integration-output-custody.v1",
            "outputs": {name[len(prefix):]: actual[name] for name in INTEGRATION_OUTPUTS},
            "complete_terminal_member_identity_join": True,
            "original_report": actual[prefix + "integration-report.json"],
            "original_report_whole_inverse_claim": True,
            "original_report_historical_approval_count": 227,
            "original_cases": cases, "original_candidate_plan": actual[prefix + "candidate-plan.json"],
            "original_planned_tree": plan["tree"], "original_wrapper_outcome": "FAILED",
            "inverse_reexecuted": False, "current_integration_DATA_acceptance": None,
            "canonical_gate_acceptance": None, "native_acceptance": None}


def chunk_record(kind, compressed, original, index, count, offset, raw):
    row = {"schema": "p196-ledger-recovery-gzip-chunk-v1", "kind": kind,
           "source_run": TARGET["run_id"], "source_attempt": TARGET["run_attempt"],
           "source_head": TARGET["head"], "artifact_id": TARGET["artifact_id"],
           "archive": TARGET["archive"], "compression": "gzip",
           "compressed_identity": compressed, "original_identity": original,
           "index": index, "count": count, "offset": offset,
           "raw_identity": identity(raw), "encoding": "base64",
           "content": base64.b64encode(raw).decode("ascii")}
    body = encode(row)
    need(len(body) <= LIMITS["encoded_chunk_bytes"], "ENCODED_CHUNK_LIMIT")
    return body, {k: row[k] for k in ("kind", "index", "count", "offset", "raw_identity")}


def iter_chunks(path, kind, representation, deadline):
    comp, original = representation["compressed_identity"], representation["original_identity"]
    need(file_identity(path, LIMITS["archive_gzip_bytes"], deadline) == comp,
         "COMPRESSED_CARRIER_BEFORE")
    count = (comp["bytes"] + LIMITS["raw_chunk_bytes"] - 1) // LIMITS["raw_chunk_bytes"]
    need(0 < count <= LIMITS["chunks"], "COMPRESSED_CHUNK_COUNT")
    offset = 0
    with Path(path).open("rb") as stream:
        for index in range(count):
            deadline()
            raw = stream.read(LIMITS["raw_chunk_bytes"])
            need(len(raw) == min(LIMITS["raw_chunk_bytes"], comp["bytes"] - offset),
                 "COMPRESSED_CHUNK_LENGTH")
            body, row = chunk_record(kind, comp, original, index, count, offset, raw)
            row["text_identity"] = identity(body)
            yield body, row
            offset += len(raw)
        need(stream.read(1) == b"" and offset == comp["bytes"], "COMPRESSED_CARRIER_END")
    need(file_identity(path, LIMITS["archive_gzip_bytes"], deadline) == comp,
         "COMPRESSED_CARRIER_AFTER")


def base64_request_fit(raw_bytes):
    exact = len(encode({"content": "", "encoding": "base64"})) + 4 * ((raw_bytes + 2) // 3)
    return {"encoding": "base64", "UTF8_JSON_request_bytes": exact,
            "request_limit": LIMITS["blob_request_bytes"],
            "fits": exact <= LIMITS["blob_request_bytes"]}


class Relay:
    def __init__(self, token, context, output, opener=None, clock=time.monotonic, sleeper=time.sleep):
        need(isinstance(token, str) and 20 <= len(token) <= 4096
             and token.isascii() and not any(ord(c) < 33 or ord(c) == 127 for c in token), "JOB_TOKEN")
        self.token, self.context, self.clock, self.sleeper = token, context, clock, sleeper
        self.output = Path(output)
        need(self.output.is_dir() and not self.output.is_symlink()
             and not any(self.output.iterdir()), "FRESH_OUTPUT_DIRECTORY")
        self.deadline = clock() + LIMITS["wall_seconds"]
        self.opener = opener or urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.counts = dict(metadata_gets=0, archive_gets=0, signed_delivery_gets=0,
                           blob_posts=0, requests=0, received_bytes=0, sent_bytes=0)
        self.http, self.metadata, self.planned, self.publications = [], [], [], []
        self.inventory, self.diagnostics, self.carriers = [], [], []
        self.archive_identity = None
        self.ledger_identity = None
        self.archive_gzip = None
        self.ledger_gzip = None
        self.inventory_complete = False
        self.snapshot = None
        self.integration_outputs = None
        self.optional_members = None
        self.complete = False
        self.stage, self.failure = "before_metadata", None
        self.last_post = None
        self.direct_ledger_request_fit = base64_request_fit(EXPECTED_MEMBERS[LEDGER_MEMBER]["bytes"])
        self.direct_ledger_POST = False
        self.ledger_carrier_qualification = None

    def save(self, name, raw, maximum):
        need(isinstance(raw, bytes) and len(raw) <= maximum and re.fullmatch(r"[A-Za-z0-9._-]+", name),
             "OWNED_OUTPUT_SCOPE")
        SecretScan(self.token).update(raw)
        with (self.output / name).open("xb") as stream:
            stream.write(raw); stream.flush(); os.fsync(stream.fileno())
        return identity(raw)

    def keep_json(self, name, value, maximum=None):
        return self.save(name, encode(value), maximum or LIMITS["manifest_bytes"])

    def remaining(self):
        value = self.deadline - self.clock()
        need(value > 0, "WALL_DEADLINE")
        return value

    def once(self, method, url, category, data=None):
        self.remaining()
        if category == "blob_posts":
            now = self.clock()
            if self.last_post is not None:
                wait = LIMITS["post_spacing_milliseconds"] / 1000 - (now - self.last_post)
                if wait > 0:
                    need(wait < self.remaining(), "POST_PACING_DEADLINE")
                    self.sleeper(wait)
            self.last_post = self.clock()
        authenticated = category != "signed_delivery_gets"
        expected = {
            "metadata_gets": method == "GET" and url in (RUN_URL, ARTIFACT_URL) and data is None,
            "archive_gets": method == "GET" and url == ZIP_URL and data is None,
            "signed_delivery_gets": method == "GET" and data is None,
            "blob_posts": method == "POST" and url == BLOB_URL and isinstance(data, bytes),
        }
        need(category in expected and expected[category], "REQUEST_SCOPE")
        if not authenticated:
            delivery_url(url)
        need(self.counts[category] < LIMITS[category]
             and self.counts["requests"] < LIMITS["requests"], "REQUEST_COUNT")
        if data is not None:
            need(len(data) <= LIMITS["blob_request_bytes"]
                 and self.counts["sent_bytes"] + len(data) <= LIMITS["sent_bytes"], "REQUEST_BYTES")
        headers = {"User-Agent": "p196-fixed-python-evidence-transfer-v1", "Accept-Encoding": "identity"}
        if authenticated:
            headers.update({"Authorization": "Bearer " + self.token,
                            "Accept": "application/vnd.github+json",
                            "X-GitHub-Api-Version": "2026-03-10"})
        if data is not None:
            headers["Content-Type"] = "application/json"
        self.counts[category] += 1
        self.counts["requests"] += 1
        self.counts["sent_bytes"] += len(data) if data is not None else 0
        record = {"sequence": self.counts["requests"], "category": category,
                  "method": method, "authenticated": authenticated,
                  "status": None, "outcome": "REQUEST_SENT_RESPONSE_UNKNOWN"}
        self.http.append(record)
        request = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            response = self.opener.open(request, timeout=min(LIMITS["request_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            response = error
        record.update(status=int(response.code), headers=response_headers(response),
                      outcome="HTTP_RESPONSE_RECEIVED")
        return response, record

    def body(self, response, record, maximum):
        need(response.headers.get("Content-Encoding", "identity").lower() in ("", "identity"),
             "RESPONSE_ENCODING")
        content_length = response.headers.get("Content-Length")
        if content_length is not None:
            need(re.fullmatch(r"[0-9]{1,20}", content_length) is not None, "CONTENT_LENGTH_SHAPE")
            need(int(content_length) <= maximum, "DECLARED_RESPONSE_LIMIT")
        pieces, length = [], 0
        while True:
            self.remaining()
            part = response.read(min(65536, maximum + 1 - length))
            if not part:
                break
            length += len(part)
            self.counts["received_bytes"] += len(part)
            need(self.counts["received_bytes"] <= LIMITS["received_bytes"], "AGGREGATE_RESPONSE_LIMIT")
            need(length <= maximum, "RESPONSE_LIMIT")
            pieces.append(part)
        raw = b"".join(pieces)
        need(content_length is None or int(content_length) == len(raw), "RESPONSE_LENGTH")
        record["body_identity"] = identity(raw)
        return raw


    def expect(self, response, record, status, maximum):
        if response.code != status:
            try:
                raw = self.body(response, record, LIMITS["error_response_bytes"])
                record["rejected_body_identity"] = identity(raw)
                record["rejected_body_complete"] = True
                record["rejected_body_file"] = "network-%03d.body" % record["sequence"]
                self.save(record["rejected_body_file"], raw, LIMITS["error_response_bytes"])
            except Stop:
                record["rejected_body_complete"] = False
            raise Stop("HTTP_STATUS_REJECTED")
        return self.body(response, record, maximum)

    def metadata_get(self, url, verify, label):
        response, record = self.once("GET", url, "metadata_gets")
        try:
            raw = self.expect(response, record, 200, LIMITS["metadata_response_bytes"])
            verify(parse(raw))
            self.save(label + ".json", raw, LIMITS["metadata_response_bytes"])
            self.metadata.append({"role": label, "identity": identity(raw), "fixed_target_join": True})
        finally:
            response.close()

    def archive_stream(self, response, record):
        need(response.code == 200, "ARCHIVE_HTTP_STATUS")
        need(response.headers.get("Content-Encoding", "identity").lower() in ("", "identity"),
             "RESPONSE_ENCODING")
        declared = response.headers.get("Content-Length")
        need(declared is None or (re.fullmatch(r"[0-9]{1,20}", declared) is not None
             and int(declared) == TARGET["archive"]["bytes"]), "ARCHIVE_DECLARED_LENGTH")
        expected = TARGET["archive"]["bytes"]
        length, sha, git = 0, hashlib.sha256(), hashlib.sha1(b"blob " + str(expected).encode() + b"\0")
        scanner = SecretScan(self.token)
        with (self.output / "original.zip").open("xb") as out:
            while True:
                self.remaining()
                raw = response.read(min(65536, expected + 1 - length))
                if not raw:
                    break
                length += len(raw); self.counts["received_bytes"] += len(raw)
                need(length <= expected and self.counts["received_bytes"] <= LIMITS["received_bytes"],
                     "ARCHIVE_STREAM_LIMIT")
                scanner.update(raw); sha.update(raw); git.update(raw)
                out.write(raw)
            out.flush(); os.fsync(out.fileno())
        need(length == expected and sha.hexdigest() == TARGET["archive"]["sha256"],
             "WHOLE_ARCHIVE_IDENTITY")
        self.archive_identity = {"bytes": length, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
        record["body_identity"] = self.archive_identity
        need(file_identity(self.output / "original.zip", expected, self.remaining) == self.archive_identity,
             "ARCHIVE_DISK_READBACK")

    def inspect_members(self):
        archive = self.output / "original.zip"
        directory = zip_directory_scope(archive)
        selected, names, offsets, total, report_total = {}, set(), set(), 0, 0
        with zipfile.ZipFile(archive, "r", allowZip64=False) as package:
            infos = package.infolist()
            need(len(infos) == directory["member_count"], "ZIP_DIRECTORY_COUNT")
            for info in infos:
                row = member_scope(info); name = row["path"]
                need(name not in names and info.header_offset not in offsets, "ZIP_DUPLICATE_MEMBER")
                names.add(name); offsets.add(info.header_offset)
                total += info.file_size
                need(total <= LIMITS["zip_total_bytes"], "ZIP_TOTAL_EXPANSION_LIMIT")
                sha = hashlib.sha256()
                git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
                scan, length = SecretScan(self.token), 0
                capture = name in REPORTS
                if capture:
                    need(info.file_size <= LIMITS["report_bytes"], "CRITICAL_REPORT_SIZE")
                    report_total += info.file_size
                    need(report_total <= LIMITS["report_total_bytes"], "CRITICAL_REPORT_TOTAL")
                    slot = "report-%03d.bin" % REPORTS.index(name)
                    stream = (self.output / slot).open("xb")
                elif name == LEDGER_MEMBER:
                    slot = "ledger.after.json"
                    stream = (self.output / slot).open("xb")
                else:
                    slot, stream = None, None
                try:
                    with package.open(info, "r") as member:
                        while True:
                            self.remaining()
                            raw = member.read(min(65536, info.file_size + 1 - length))
                            if not raw:
                                break
                            length += len(raw)
                            need(length <= info.file_size, "ZIP_MEMBER_EXPANSION")
                            scan.update(raw); sha.update(raw); git.update(raw)
                            if stream:
                                stream.write(raw)
                    need(length == info.file_size, "ZIP_MEMBER_LENGTH")
                    if stream:
                        stream.flush(); os.fsync(stream.fileno())
                finally:
                    if stream:
                        stream.close()
                value = {"bytes": length, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
                row["identity"], row["complete_CRC_checked"] = value, True
                if name in EXPECTED_MEMBERS:
                    need(value == EXPECTED_MEMBERS[name], "EXACT_KNOWN_MEMBER_IDENTITY")
                if capture:
                    selected[name] = {"member": name, "local_file": slot, "identity": value}
                if name == LEDGER_MEMBER:
                    self.ledger_identity = value
                self.inventory.append(row)
        need(set(DIAGNOSTICS).issubset(names) and set(EXPECTED_MEMBERS).issubset(names)
             and set(INTEGRATION_OUTPUTS).issubset(names), "EXACT_REQUIRED_MEMBER_DOMAIN")
        need(self.ledger_identity == EXPECTED_MEMBERS[LEDGER_MEMBER], "EXACT_EXPORTED_LEDGER")
        self.snapshot = snapshot_join(self.inventory, self.output)
        self.integration_outputs = integration_output_join(self.inventory, self.output)
        self.optional_members = [{"member": name, "present": name in names,
                                  "identity": selected[name]["identity"] if name in selected else None}
                                 for name in OPTIONAL_DIAGNOSTICS]
        self.diagnostics = [selected[name] for name in REPORTS if name in selected]
        self.inventory_complete = True
        self.keep_json("member-inventory.json", {
            "schema": "p196-ledger-recovery-members-v1", "source": TARGET,
            "archive_identity": self.archive_identity, "directory": directory,
            "members": self.inventory, "total_uncompressed_bytes": total,
            "complete": True, "members_executed": False,
            "original_snapshot": self.snapshot, "optional_members": self.optional_members,
            "original_integration_outputs": self.integration_outputs})
        need(file_identity(archive, TARGET["archive"]["bytes"], self.remaining) == self.archive_identity,
             "ARCHIVE_AFTER_MEMBER_INSPECTION")

    def post_blob(self, raw, role, expected=None, encoding="base64"):
        self.remaining()
        SecretScan(self.token).update(raw)
        value = identity(raw)
        need(expected is None or value == expected, "PLANNED_PUBLICATION_BODY")
        need(encoding in ("base64", "utf-8"), "PUBLICATION_ENCODING")
        content = base64.b64encode(raw).decode("ascii") if encoding == "base64" else raw.decode("utf-8")
        body = encode({"content": content, "encoding": encoding})
        need(len(body) <= LIMITS["blob_request_bytes"], "MEASURED_JSON_REQUEST_LIMIT")
        row = {"role": role, "identity": value, "request_bytes": len(body),
               "acknowledged": False, "returned_git_blob": None, "outcome": "REQUEST_NOT_SENT"}
        self.publications.append(row)
        row["outcome"] = "REQUEST_OUTCOME_UNKNOWN"
        response, record = self.once("POST", BLOB_URL, "blob_posts", body)
        try:
            reply = parse(self.expect(response, record, 201, LIMITS["blob_response_bytes"]))
            need(reply.get("sha") == value["git_blob"], "PUBLISHED_GIT_IDENTITY")
            row.update(acknowledged=True, returned_git_blob=reply["sha"], outcome="IMMUTABLE_BLOB_ACKNOWLEDGED")
        finally:
            response.close()
        return value

    def prepare_carriers(self):
        self.archive_gzip = gzip_file(self.output / "original.zip", self.output / "original.zip.gz",
                                      self.archive_identity, LIMITS["archive_gzip_bytes"], self.remaining)
        self.ledger_gzip = gzip_file(self.output / "ledger.after.json", self.output / "ledger.after.json.gz",
                                     self.ledger_identity, LIMITS["ledger_gzip_bytes"], self.remaining)
        arc_count = math.ceil(self.archive_gzip["compressed_identity"]["bytes"] / LIMITS["raw_chunk_bytes"])
        led_count = math.ceil(self.ledger_gzip["compressed_identity"]["bytes"] / LIMITS["raw_chunk_bytes"])
        reserved = len(self.diagnostics) + 4
        need(arc_count + reserved <= LIMITS["blob_posts"], "COMPLETE_ARCHIVE_PUBLICATION_FIT")
        if arc_count + led_count + reserved <= LIMITS["blob_posts"]:
            self.carriers.append(("ledger-after", "ledger.after.json.gz", self.ledger_gzip))
            self.ledger_carrier_qualification = "Measured supplemental ledger gzip fits the same fixed total request budget."
        else:
            self.ledger_carrier_qualification = "Supplemental ledger gzip withheld by fixed request budget; complete exact ledger remains in the original archive carrier."
        self.carriers.append(("original-zip", "original.zip.gz", self.archive_gzip))
        for kind, name, rep in self.carriers:
            for _, row in iter_chunks(self.output / name, kind, rep, self.remaining):
                self.planned.append(row)
        need(len(self.planned) + reserved <= LIMITS["blob_posts"], "TOTAL_PUBLICATION_FIT")
        need(self.direct_ledger_POST is False, "WHOLE_LEDGER_POST_WITHHELD")
        self.keep_json("plan.json", {
            "schema": "p196-ledger-recovery-plan-v1", "source": TARGET,
            "archive_identity": self.archive_identity, "ledger_identity": self.ledger_identity,
            "archive_gzip": self.archive_gzip, "ledger_gzip": self.ledger_gzip,
            "supplemental_ledger": self.ledger_carrier_qualification,
            "diagnostics": self.diagnostics, "chunks": self.planned,
            "maximum_posts": len(self.planned) + reserved,
            "whole_ledger_request_fit": self.direct_ledger_request_fit,
            "whole_ledger_POST": False, "candidate": None})

    def execute(self):
        self.stage = "source_run_metadata"; self.metadata_get(RUN_URL, verify_run, "source_run")
        self.stage = "source_artifact_metadata"; self.metadata_get(ARTIFACT_URL, verify_artifact, "source_artifact")
        self.stage = "archive_redirect"
        response, record = self.once("GET", ZIP_URL, "archive_gets")
        try:
            self.expect(response, record, 302, LIMITS["redirect_response_bytes"])
            location = delivery_url(response.headers.get("Location"))
        finally:
            response.close()
        self.stage = "archive_delivery"
        response, record = self.once("GET", location, "signed_delivery_gets")
        try:
            if response.code != 200:
                self.expect(response, record, 200, TARGET["archive"]["bytes"])
            self.archive_stream(response, record)
        finally:
            response.close()
        self.stage = "complete_member_inspection"; self.inspect_members()
        self.stage = "critical_diagnostic_publication"
        for row in self.diagnostics:
            raw = regular_bytes(self.output / row["local_file"], LIMITS["report_bytes"])
            self.post_blob(raw, row["member"], row["identity"])
        self.post_blob(regular_bytes(self.output / "member-inventory.json", LIMITS["manifest_bytes"]),
                       "complete-member-inventory")
        self.stage = "bounded_lossless_gzip"; self.prepare_carriers()
        self.post_blob(regular_bytes(self.output / "plan.json", LIMITS["manifest_bytes"]), "complete-carrier-plan")
        self.stage = "compressed_chunk_publication"
        cursor = 0
        for kind, name, representation in self.carriers:
            for body, row in iter_chunks(self.output / name, kind, representation, self.remaining):
                need(row == self.planned[cursor], "EXACT_PLANNED_CHUNK")
                self.post_blob(body, kind + "/chunk-%04d" % row["index"], row["text_identity"], encoding="utf-8")
                cursor += 1
        need(cursor == len(self.planned), "ALL_PLANNED_CHUNKS")
        self.stage = "carrier_complete"
        self.complete = True
        catalog = self.manifest()
        catalog["completion_basis"] = "Complete source metadata, archive/member identities, all critical bodies and every gzip carrier chunk were acknowledged."
        catalog_raw = encode(catalog)
        self.save("remote-manifest.json", catalog_raw, LIMITS["manifest_bytes"])
        self.post_blob(catalog_raw, "complete-recovery-manifest")
        self.stage = "complete"

    def manifest(self):
        return {"schema": "p196-ledger-recovery-manifest-v1", "complete": self.complete,
                "source": TARGET, "transfer_context": self.context, "stage": self.stage,
                "failure": self.failure, "archive_identity": self.archive_identity,
                "ledger_identity": self.ledger_identity, "ledger_qualification": LEDGER_QUALIFICATION,
                "original_snapshot": self.snapshot, "optional_members": self.optional_members,
                "original_integration_outputs": self.integration_outputs,
                "inventory_complete": self.inventory_complete,
                "archive_gzip": self.archive_gzip, "ledger_gzip": self.ledger_gzip,
                "supplemental_ledger": self.ledger_carrier_qualification,
                "diagnostics": self.diagnostics, "chunks": self.planned,
                "publication": self.publications, "counts": self.counts,
                "whole_ledger_request_fit": self.direct_ledger_request_fit,
                "whole_ledger_POST": False, "candidate": None, "canonical_gate_acceptance": None,
                "retry_performed": False, "members_executed": False, "export_rerun": False,
                "ref_tree_commit_tag_writes": False, "native_verification_credit": None}

    def receipt(self):
        return {"schema": "p196-ledger-recovery-receipt-v1", "complete": self.complete,
                "source": TARGET, "transfer_context": self.context, "stage": self.stage,
                "failure": self.failure, "counts": self.counts, "metadata": self.metadata,
                "http": self.http, "source_run_conclusion": "failure" if len(self.metadata) == 2 else None,
                "signed_urls_or_tokens_emitted": False, "raw_archive_emitted_to_log": False,
                "retry_performed": False, "original_LOG_requests": 0, "candidate": None}

def install_limits():
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (LIMITS["file_bytes"], LIMITS["file_bytes"]))
    resource.setrlimit(resource.RLIMIT_NOFILE, (128, 128))


def signal_stop(number, _frame):
    raise Stop("SIGNAL_" + str(number))



def emit_frames(name, raw, token):
    need(len(raw) <= LIMITS["manifest_bytes"], "TERMINAL_RECORD_LIMIT")
    SecretScan(token).update(raw)
    whole = identity(raw)
    count = (len(raw) + LIMITS["terminal_frame_bytes"] - 1) // LIMITS["terminal_frame_bytes"]
    for index in range(count):
        part = raw[index * LIMITS["terminal_frame_bytes"]:(index + 1) * LIMITS["terminal_frame_bytes"]]
        value = {"schema": "p196-ledger-recovery-terminal-frame-v1", "record": name,
                 "identity": whole, "index": index, "count": count,
                 "offset": index * LIMITS["terminal_frame_bytes"],
                 "chunk_identity": identity(part), "encoding": "base64",
                 "content": base64.b64encode(part).decode("ascii")}
        print("P196_LEDGER_RECOVERY_FRAME " + encode(value).decode("ascii").rstrip(), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selection", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    token, relay, outcome = "", None, 1
    try:
        raw = regular_bytes(args.selection, 65536)
        need(hashlib.sha256(raw).hexdigest() == os.environ.get("P196_SELECTION_SHA256"),
             "SELECTION_WHOLE_HASH")
        selected = parse(raw); validate_selection(selected)
        for name, expected in selected["programs"].items():
            need(identity(regular_bytes(Path(__file__).parent / name, expected["bytes"])) == expected,
                 "OWNED_PROGRAM_IDENTITY")
        event = parse(regular_bytes(os.environ["GITHUB_EVENT_PATH"], LIMITS["event_bytes"]))
        context = event_binding(selected, event, os.environ)
        output = Path(args.output)
        temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
        need(output.is_absolute() and output.parent.resolve(strict=True) == temp
             and output.name == "p196-ledger-recovery-output" and not output.exists(), "FRESH_OUTPUT_REQUIRED")
        need(os.statvfs(temp).f_bavail * os.statvfs(temp).f_frsize >= LIMITS["disk_bytes"],
             "BOUNDED_DISK_CAPACITY")
        output.mkdir(mode=0o700)
        install_limits()
        for number in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT, signal.SIGXCPU):
            signal.signal(number, signal_stop)
        signal.setitimer(signal.ITIMER_REAL, LIMITS["wall_seconds"])
        token = os.environ.pop("GITHUB_TOKEN", "")
        relay = Relay(token, context, output)
        relay.execute()
        outcome = 0
    except BaseException as error:
        if relay is not None:
            relay.failure = {"code": safe_error(error), "type": type(error).__name__}
            relay.complete = False
        else:
            print("P196_LEDGER_RECOVERY_REJECTED " + encode({
                "complete": False, "failure": safe_error(error), "archive_requests": 0,
                "blob_posts": 0, "export_rerun": False}).decode("ascii").strip(), flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    if relay is not None:
        try:
            manifest, receipt = encode(relay.manifest()), encode(relay.receipt())
            need(len(manifest) + len(receipt) <= LIMITS["terminal_total_bytes"], "TERMINAL_TOTAL")
            relay.save("manifest.json", manifest, LIMITS["manifest_bytes"])
            relay.save("receipt.json", receipt, LIMITS["receipt_bytes"])
            emit_frames("manifest.json", manifest, token)
            emit_frames("receipt.json", receipt, token)
            print("P196_LEDGER_RECOVERY_RESULT " + encode({
                "complete": relay.complete, "manifest": identity(manifest), "receipt": identity(receipt),
                "archive_identity": relay.archive_identity, "ledger_identity": relay.ledger_identity,
                "failure": relay.failure, "candidate": None, "native_acceptance": None}).decode("ascii").strip(),
                flush=True)
        except BaseException as error:
            print("P196_LEDGER_RECOVERY_TERMINAL_FAILURE " + safe_error(error), flush=True)
            outcome = 1
    return outcome


if __name__ == "__main__":
    sys.exit(main())
