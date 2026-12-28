#!/usr/bin/env python3
"""Metadata-only accepted Heads continuation over exact Seam625. No proof is invoked."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-heads-after-seam625-intake01"
WORKFLOW = ".github/workflows/research-e8-heads-after-seam625-intake01.yml"
SCHEMA = "e8-heads-after-seam625-original-results-intake-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "43503006e4c17fdfc81c3042dfe54811f12fe7e6"
SOURCE_TREE = "18fca9490343c5e70cd0dc2a6dc695025c71565a"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/heads_source03_seam62501_source_pins.json"
SOURCE_PLAN_SHA = "2ac2c7583a71679304d9207574d43593a81e92aa99f1d31d5ece5e4404feb892"
SOURCE_PLAN_BYTES = 296337
BUNDLE_SHA = "fba13d8cec3aedd538c726af71a9dd80c2ae1f1bef69ae5b10ef8b42de96f621"
BUNDLE_BYTES = 5433838
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
NATIVE_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
PARENT_INTAKE = "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd"
PARENT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_TRANSPORT = "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93"
RESULT_INTAKE = "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
CURRENT_RESULT_INTAKE = "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd"
CURRENT_RESULT_INTAKE_PATH = "research/ci/e8_heads_after_seam625_intake01_v1/intake_after_scalar_moving622_reuse.py"
OUTPUT_TRANSPORT = "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
CONTROL_PREFIX = "research/ci/e8_heads_after_seam625_intake01_v1"
RESULT_PREFIX = CONTROL_PREFIX + "/actual_result"
ORIGINAL_RESULT_FILE = {"path": "reports/research/EightHeadsSource03Seam625Native03/52359174997/original_output/result_packet/native_result.zip", "sha256": "0592834c5c1e1821d1e70591a36e60c7b84575c9654daa26ee427c494c6bdd9d", "bytes": 26190299, "git_blob": "10a91409964d7d06d7a7a97ef62c8d5028509161"}
MIB = 1048576
LIMITS = {"address_space_bytes": 8589934592, "cpu_affinity_count": 1, "cpu_seconds": 1200, "wall_seconds": 1260, "intake_wall_seconds": 3600}
PARENT = {"intake_receipt_sha256": "708b65b4326653f872db45c1096c6abab8e67bc7659d0bce18811318393e828e", "modules_sha256": "359fe64d666ddd80daaa6cacad9d25dbfe4ea333b7cd99af89ec6c52eba62258", "pairs": 625, "source_plan_sha256": "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8"}
BASE_ZIP = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
DELTA_ZIP = {"bytes": 316655631, "sha256": "f169c7c826afe6144f9e8a397608f3689c779d8a4807d62996dbea4fe8f5386b"}
DELTA_ARCHIVE_PATH = "reports/research/EightSeamAfterLEFT624Intake02/52274167039/original_output/packed/intake_delta_content.zip"
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "d95cca81b39a7661b143f27768ac86276c29863ba015800fcb07031a6b5841d2"
HELPERS = {"base_content": {"bytes": 9720, "path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py", "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"}, "base_parts": {"bytes": 3696, "path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py", "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"}, "delta_content": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/restore_seam625.py", "sha256": "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93", "bytes": 15491}, "delta_parts": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/reassemble_seam625.py", "sha256": "ebd9add294e8dccce1babd0ea99661cd0e2d61ded76723cead92dafb517aa220", "bytes": 6090}, "result_content": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/intake_delta_content_transport_after622_v1.py", "sha256": "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93", "bytes": 15491}, "result_parts": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/reassemble_heads_original.py", "sha256": "7ac7898d0fc6a82f95ea1b5cbab9d1df4dd1566820211fb14519ace6d4a79ba6", "bytes": 10302}, "historical_result_intake": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/intake_after_scalar_moving622_c458_history.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}, "prior_result_intake": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/intake_after_scalar_moving622_df79_history.py", "sha256": "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55", "bytes": 89911}}
ARTIFACTS = {"base": {"archive": {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}, "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2", "parts_manifest": {"bytes": 2393, "path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json", "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}}, "delta": {"archive": {"bytes": 316655631, "sha256": "f169c7c826afe6144f9e8a397608f3689c779d8a4807d62996dbea4fe8f5386b"}, "manifest_sha256": "d95cca81b39a7661b143f27768ac86276c29863ba015800fcb07031a6b5841d2", "parts_manifest": {"path": "reports/research/EightSeamAfterLEFT624Intake02/52274167039/original_member_parts/18042703440/packed/intake_delta_content.zip/PARTS.json", "sha256": "3d60902fb07a85e1d2ce867d5d5c6ef599abcb4a4c19c0b387edba6ed9b1e743", "bytes": 32431}}}
SOURCE_BINDING = {"base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d", "base_tree": "920207a90fd9c0209ec66ab9059bd149e27a532f", "commit": "43503006e4c17fdfc81c3042dfe54811f12fe7e6", "tree": "18fca9490343c5e70cd0dc2a6dc695025c71565a", "bundle": {"path": "reports/research/EightHeadsSource03Seam625Native03/52359174997/original_output/result_packet/native_source/native_source.bundle", "sha256": "fba13d8cec3aedd538c726af71a9dd80c2ae1f1bef69ae5b10ef8b42de96f621", "bytes": 5433838}, "proof_plan_path": "research/ci/e8_prefix_certificate_recovery/heads_source03_seam62501_source_pins.json", "proof_plan_sha256": "2ac2c7583a71679304d9207574d43593a81e92aa99f1d31d5ece5e4404feb892", "proof_plan_bytes": 296337}
ORIGINAL_INTAKE = {"controller_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "plan": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/actual_parent/source_pins.json", "sha256": "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8", "bytes": 3677}, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"}
RESULT_CONTROL = {"controller_path": "research/ci/e8_heads_after_seam625_intake01_v1/intake_after_scalar_moving622_reuse.py", "controller_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "controller_bytes": 100759, "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
RESULT_PLAN_CONTROL = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
TARGET_COUNTS = {"modules": 1, "restoration_modules": 0, "new_proof_modules": 1, "literal_data_modules": 0, "printed_endpoints": 3, "restored_endpoints": 0, "new_endpoints": 3}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "result_intake",
    "accepted_parent", "expected_result", "approvals", "limits"}
EXPECTED_RESULT = {"pairs": 626, "accepted_target_count": 1, "reused_existing_pair_count": 625, "parent_master_status": "passed", "execution_sha256": "dd578da5f6bc83bc5854864e494a2034c7016f545b1350e895fcabfcb3a6f072", "gate_manifest_sha256": "4d77070577b879acad60249b24562fa5590c45b6cfd978a51ac4aac660647491", "native_context_sha256": "4b87bd33debc55ada28707e094632bf1fe244d2286cfc322b2bb8916bd4b9d51", "native_run_id": "e8-native-fixed-carry624-heads_source03-52359174997", "accepted_endpoint_count": 3, "excluded_target_order": [], "unaccepted_objects": {}}
EXPECTED_RESULT_KEYS = set(EXPECTED_RESULT)
RESULT_ARTIFACT = {"archive": {"bytes": 26190299, "sha256": "0592834c5c1e1821d1e70591a36e60c7b84575c9654daa26ee427c494c6bdd9d"}, "file": {"path": "reports/research/EightHeadsSource03Seam625Native03/52359174997/original_output/result_packet/native_result.zip", "sha256": "0592834c5c1e1821d1e70591a36e60c7b84575c9654daa26ee427c494c6bdd9d", "bytes": 26190299, "git_blob": "10a91409964d7d06d7a7a97ef62c8d5028509161"}, "outer_manifest": {"path": "reports/research/EightHeadsSource03Seam625Native03/52359174997/original_archives/18077907827/PARTS.json", "sha256": "0406a75cee7402d9637ac040a435d17ad880ec48f66a8b8a0008f776eae30988", "bytes": 9233}, "directory": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/ORIGINAL_ARCHIVE_DIRECTORY.json", "sha256": "0e833a578b8c86b4d40f0ca11a094698855a7ecee3b549bf0fd69d25238aeb11", "bytes": 642127}}
APPROVALS = {"heads": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/accepted_heads_root.json", "sha256": "ae78ad6b13f8ad8f0b733874bb488fe424891cb56098ca30bf408488a764f97b", "bytes": 13188}, "seam": {"path": "research/ci/e8_heads_after_seam625_intake01_v1/accepted_seam_root.json", "sha256": "875e31f7ae526ca0690ec0f4a930bab096581de636f3a4581b4ad270f9397f2a", "bytes": 11834}}
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]
ACCEPTED_TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]
PARENT_ANCESTRY = {"kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST", "root_input": {"composition_profile_sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "pairs": 622, "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"}, "forest": {"kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST", "base_forest": {"kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST", "base_forest": {"composition_layers": 1, "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST", "maximum_effective_ancestry_depth": 14, "maximum_original_chain_length": 13, "original_chain_lengths": {"even": 13, "local": 13}}, "base_effective_ancestry_depth": 14, "original_chain_lengths": {"mass": 14, "boundary": 14, "charge": 14}, "maximum_input_ancestry_depth": 14, "composition_layers": 1, "maximum_effective_ancestry_depth": 15}, "base_effective_ancestry_depth": 15, "original_chain_lengths": {"scalar": 14}, "maximum_input_ancestry_depth": 15, "composition_layers": 1, "maximum_effective_ancestry_depth": 16}, "serial_native_edges": 3, "maximum_effective_ancestry_depth": 19}
EXPECTED_HEADS_APPROVAL_FIELDS = {"schema": "p196.e8.heads-native03-exact-root-native-admission.v1", "status": "ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE", "module": "P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions", "accepted_modules": 1, "accepted_endpoints": 3, "source": {"bytes": 14005, "git_blob": "abe7ef02df68ac3becf4b86f21830c40ab33d631", "sha256": "f9ccf3d24694c80cffc1514d7fcd31867aba5de663aeb45323735e3c9fc96865"}, "object": {"bytes": 1333192, "git_blob": "acd741bd37ca3266bf951a88fc89844bd0ca6251", "sha256": "25c8b8dd4fa9cbcb61ce5853eea66e26b8ccbd2fca75ddc62ea6581d8dee1c1a"}, "target": {"bytes": 6742, "git_blob": "376e2398e4990de5245a2b097b384586d379a6aa", "sha256": "16692360d86cd77467d40bee1fe6c31cd3fae4f6615955ab00a75f0829d49d50"}, "master": {"bytes": 1952399, "git_blob": "eb85d3f32e01a6854ef210fa4a191f9d71af7aa4", "sha256": "dd578da5f6bc83bc5854864e494a2034c7016f545b1350e895fcabfcb3a6f072"}, "source_plan": {"bytes": 296337, "git_blob": "134de592eb0c802b8711b2c2cec5163c2da56943", "sha256": "2ac2c7583a71679304d9207574d43593a81e92aa99f1d31d5ece5e4404feb892"}, "endpoints": ["NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_six_second_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_odd_of_nine_entry"], "exact_public_types": [{"definition_pin": {"bytes": 3088, "git_blob": "83ddc0f02415664e1565f943f24195ec7f895824", "sha256": "9117481d648c6179ed3fc2fba3cc6400ba54ee8d66b5f0fe43c559d5fb381d8f"}, "end_utf16": 8023, "name": "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_six_second_cap_lower_bound", "start_utf16": 4957, "type": "theorem returning_phase_six_second_cap_lower_bound\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 2≤(R 0).length) :\n    3≤cell (fullRow k R 6) 9", "type_end_utf16": 5163, "type_pin": {"bytes": 212, "git_blob": "837d9eeb4d05264be889f156a7b06e960ca9d823", "sha256": "a1f3e2c02d553ef6f4fb6e51411196fd335ebe57ed13ba45907e5e6a1109d33b"}}, {"definition_pin": {"bytes": 408, "git_blob": "8685252c695775993167cecaa0d4c72fc6657364", "sha256": "408ee04a8ba71fc4b65c9aea876924faca559c926dc749f8d59a11452db334ee"}, "end_utf16": 11389, "name": "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_lower_bound", "start_utf16": 10995, "type": "theorem returning_phase_eight_first_cap_lower_bound\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 2≤(R 0).length) :\n    3≤cell (fullRow k R 8) 8", "type_end_utf16": 11202, "type_pin": {"bytes": 213, "git_blob": "1565c5952c434b5c48c59b1bdcfb995ff809ca33", "sha256": "6dbdfc81802e4afdf2ad2d5eced362dafaff1d7ad78dbeb399195032955d6bfd"}}, {"definition_pin": {"bytes": 2243, "git_blob": "b154768a146d58ed3775af4d2a950022322c9a8c", "sha256": "8686ad56301242f8a900c9686ba60b10140603d035f5d63efdf4a1a704f6fc8d"}, "end_utf16": 13616, "name": "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_odd_of_nine_entry", "start_utf16": 11391, "type": "theorem returning_phase_eight_first_cap_odd_of_nine_entry\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 4≤(R 0).length)\n    (hnine : cell (fullRow k R 7) 11=9)\n    (hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11=0)\n    (hnext : cell (fullRow k R 8) 10=18) :\n    cell (fullRow k R 8) 8%2=1", "type_end_utf16": 11750, "type_pin": {"bytes": 363, "git_blob": "7ebf98eb157aedc87e605337e4d6400aa5e39a55", "sha256": "5b5fb70644fb561f35f0ad3d7dca8310c0ebb7000ec51c049d0ad0504754aec3"}}], "accepted_input_map": {"bytes": 1822243, "git_blob": "0e8597cce89d654c7aae0ac55851fa1d9c9786ad", "sha256": "359fe64d666ddd80daaa6cacad9d25dbfe4ea333b7cd99af89ec6c52eba62258"}, "required102": {"bytes": 149389, "git_blob": "1df6003bc0b7cc5d906a249d85dadb9c62cec9d4", "sha256": "20d545f113807adcc43b806558cac04c15422c8bd0f42661ad78c09dc8becbf1"}, "strict": {"bytes": 1522, "git_blob": "5f89b77175dbcc84d4760c4f028e149f58e38324", "sha256": "bfae2d99b32f3bc30090cdc3d13107b9c55c4e4e685369e7f16cfc182f34e760"}, "replay": {"bytes": 1150, "git_blob": "a49d6954913be1203de6eebaf7360c53b8f4cb00", "sha256": "beed4afbf340e23dd29f039346c5bfd57cd39b8937aaf2d781d5f5de469be1cd"}, "imported_axiom_audit": {"bytes": 1272, "git_blob": "4e264e06e2f4d46ce2323caf44b48ed1dc762a42", "sha256": "f09943f7cc7fc2030579c732d159e89017b2e519fe7d5013dccbed302a8be5d3"}, "axioms": ["propext", "Classical.choice", "Quot.sound"], "producer": {"attempt": 1, "branch": "research/e8-heads-source03-seam625-native03", "conclusion": "success", "control_handoff": {"bytes": 22528, "git_blob": "c7fc19745b6d1ee43731c2f20238344b12970483", "sha256": "a8544d81385f951f1384e1218b735e9b06a7cfcba4d1f5036b062b5baff5f8bf"}, "genuine_control_handoff": {"bytes": 24924, "git_blob": "610175e7a7d1393c9af6564fb28b8da2b9c6e432", "sha256": "41d6437c1cde3f80e77ad71802676d27d12e5a0c151f4c68402e153c92b8b856"}, "head": "34172ac614d36a39701df0bc246277a5ae1a8886", "job": 161946382398, "packet": {"bytes": 80867, "git_blob": "591d0caf3764dd7cf93d487514a7e6531eb01e62", "sha256": "4fe88a9b13d7a170147d650b4e782bc58e76bdd53feb4bcce3202b02e2ceef51"}, "run": 52359174997, "terminal": {"bytes": 21558, "git_blob": "74ece22b95977882ed1801e4a167749a49b3b6d9", "sha256": "954dc4c14a9eb5dd0f3d97103c28bcc2f0cc7d1d27da34cf9d0a01c167ba983d"}, "tree": "8c00529e4f68367d4a301cb09cdd4573a274296d", "workflow": ".github/workflows/research-e8-heads-source03-seam625-native03.yml"}, "accepted_inputs_recompiled": False, "accepted_inputs_replayed": False, "root_compiler_calls": 0, "root_replay_calls": 0, "runtime_successor_map": None}
EXPECTED_SEAM_APPROVAL_FIELDS = {"schema": "e8-seam-on-left-actual625-admission-v1", "status": "ACCEPTED_ACTUAL625_EXACT_LEFT624_PLUS_PREVIOUSLY_ACCEPTED_SEAM", "actual": {"map": {"git_blob": "0e8597cce89d654c7aae0ac55851fa1d9c9786ad", "sha256": "359fe64d666ddd80daaa6cacad9d25dbfe4ea333b7cd99af89ec6c52eba62258", "bytes": 1822243}, "receipt": {"git_blob": "003b723f43326e45946579b7c86e132f93f5c495", "sha256": "708b65b4326653f872db45c1096c6abab8e67bc7659d0bce18811318393e828e", "bytes": 573593}, "plan": {"git_blob": "b587bc6ce8640c4c6bd40455bcb52f3721a3cb0b", "sha256": "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8", "bytes": 3677}, "pairs": 625, "complete_parent_records_unchanged": 624, "added_module": "P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam", "added_complete_record": {"source": "sources/P196/NeutralNineCap/EightBulkPhaseSevenLeftCropSeam.lean", "object": "lib/P196/NeutralNineCap/EightBulkPhaseSevenLeftCropSeam.olean", "source_sha256": "ee063ebc5b0a0c82d3d4ebfdc60ed29b8b2fd3248dfc17a43482f8d71c48a1c7", "object_sha256": "d99706e339ec850326f254898293c76a4521df20c23eb6c2332cbcd98bbd7672", "imports": ["P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts"], "endpoints": ["NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_seven_crop_seam", "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_six_zero_first_cap", "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_two_seven_first_cap_zero_profile"], "provenance": {"kind": "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH", "source_commit": "1e6e20ed104b27a5ab38200f06ca4b4589b4a1cb", "master_sha256": "db117eff10326a4531ae0ec302f60275ab2532aaf3dd69a50b097a72f0b8aa3e", "target_receipt_sha256": "b95dd98ac788eb0d2212d97ea0bc58504dd89f033233f69a6dc2a63709b6584b", "original_input_map_sha256": "1fe73f71d12a83ec19532f6e30cf6080f4b253ce9b1cc12f2db93a245300b518", "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE", "definition_only": False, "new_mathematical_credit_in_original_batch": True, "original_source_binding": {"module": "P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam", "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseSevenLeftCropSeam.lean", "sha256": "ee063ebc5b0a0c82d3d4ebfdc60ed29b8b2fd3248dfc17a43482f8d71c48a1c7", "bytes": 7330, "imports": ["P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts"], "endpoints": ["NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_seven_crop_seam", "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_six_zero_first_cap", "NeutralNineCap.EightBulkPhaseSevenLeftCropSeam.returning_phase_two_seven_first_cap_zero_profile"], "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE", "definition_only": False, "options": ["set_option autoImplicit false", "set_option Elab.async false", "set_option maxHeartbeats 4000000", "set_option maxRecDepth 1000"], "new_mathematical_credit": True}, "native_run_id": "e8-native-fixed-carry624-seam_heads-52231191277", "source_tree": "966b392b1dd92735f8afd145b89680b4096ea609", "native_context_sha256": "5e071419eabe54be37a2283318e1d2fcc7c0a33708e045592c751576c8aa6b64", "native_source_binding": {"base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d", "packet_manifest_sha256": "64e537202cc4ea20c216bb9f45acd496dfb38765e914369288dbe06eeb4f8905", "bundle_sha256": "6c1f86ad9dbba2f4324cca2234821ba597ec976692d023b5282945ecbe2c5429", "delta_sha256": "c39f556e3bd82385200ab29eae77fc92b73ef2f3e4d7f9d9642f45ea0c9766dd"}, "publication_commit": None, "native_source_commit_is_not_publication_identity": True}}, "required102": {"git_blob": "1df6003bc0b7cc5d906a249d85dadb9c62cec9d4", "sha256": "20d545f113807adcc43b806558cac04c15422c8bd0f42661ad78c09dc8becbf1", "bytes": 149389}, "accepted_theorem_root": {"git_blob": "51b5d365994868954a793a735523843ecaac8870", "sha256": "609f2506eabcc88f30abf124d4cad35efd5fffbf329925067fd1fafab9f18fb6", "bytes": 11461}}, "ancestry": {"kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST", "root_input": {"composition_profile_sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "pairs": 622, "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"}, "forest": {"kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST", "base_forest": {"kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST", "base_forest": {"composition_layers": 1, "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST", "maximum_effective_ancestry_depth": 14, "maximum_original_chain_length": 13, "original_chain_lengths": {"even": 13, "local": 13}}, "base_effective_ancestry_depth": 14, "original_chain_lengths": {"mass": 14, "boundary": 14, "charge": 14}, "maximum_input_ancestry_depth": 14, "composition_layers": 1, "maximum_effective_ancestry_depth": 15}, "base_effective_ancestry_depth": 15, "original_chain_lengths": {"scalar": 14}, "maximum_input_ancestry_depth": 15, "composition_layers": 1, "maximum_effective_ancestry_depth": 16}, "serial_native_edges": 3, "maximum_effective_ancestry_depth": 19}, "mathematical_credit": {"new_kernel_modules": 0, "new_endpoints": 0, "new_actual_dependency_maps": 1, "previously_accepted_theorems_reused": True, "original196_entry": False, "physical_realization": False, "First228_witness": False}}
EXPECTED_ADDED_RECORD = {"source": "sources/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean", "object": "lib/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.olean", "source_sha256": "f9ccf3d24694c80cffc1514d7fcd31867aba5de663aeb45323735e3c9fc96865", "object_sha256": "25c8b8dd4fa9cbcb61ce5853eea66e26b8ccbd2fca75ddc62ea6581d8dee1c1a", "imports": ["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"], "endpoints": ["NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_six_second_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_odd_of_nine_entry"], "provenance": {"kind": "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH", "source_commit": "43503006e4c17fdfc81c3042dfe54811f12fe7e6", "master_sha256": "dd578da5f6bc83bc5854864e494a2034c7016f545b1350e895fcabfcb3a6f072", "target_receipt_sha256": "16692360d86cd77467d40bee1fe6c31cd3fae4f6615955ab00a75f0829d49d50", "original_input_map_sha256": "359fe64d666ddd80daaa6cacad9d25dbfe4ea333b7cd99af89ec6c52eba62258", "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE", "definition_only": False, "new_mathematical_credit_in_original_batch": True, "original_source_binding": {"module": "P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions", "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean", "sha256": "f9ccf3d24694c80cffc1514d7fcd31867aba5de663aeb45323735e3c9fc96865", "bytes": 14005, "imports": ["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"], "endpoints": ["NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_six_second_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_odd_of_nine_entry"], "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE", "definition_only": False, "options": ["set_option autoImplicit false", "set_option Elab.async false", "set_option maxHeartbeats 4000000", "set_option maxRecDepth 1000"], "new_mathematical_credit": True}, "native_run_id": "e8-native-fixed-carry624-heads_source03-52359174997", "source_tree": "18fca9490343c5e70cd0dc2a6dc695025c71565a", "native_context_sha256": "4b87bd33debc55ada28707e094632bf1fe244d2286cfc322b2bb8916bd4b9d51", "native_source_binding": {"base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d", "packet_manifest_sha256": "0cd686e25fcbceb5f768ddebff0ac35f0a856ffad2bb1e13b9f19577737e15a6", "bundle_sha256": "fba13d8cec3aedd538c726af71a9dd80c2ae1f1bef69ae5b10ef8b42de96f621", "delta_sha256": "3f7a924f7a805b1cc79462774fda00bf41e004d35e3ecaf15b3b5771410b259f"}, "publication_commit": None, "native_source_commit_is_not_publication_identity": True}}
DEADLINE = None


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(MIB), b""):
            h.update(block)
    return h.hexdigest()


def unique(pairs):
    value = {}
    for key, item in pairs:
        need(key not in value, "Duplicate JSON key")
        value[key] = item
    return value


def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)


def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique, parse_constant=reject_constant)


def write_json(path, value, replace=False):
    path = Path(path)
    target = path.with_name(path.name + ".tmp") if replace else path
    with target.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write("\n"); stream.flush(); os.fsync(stream.fileno())
    if replace:
        os.replace(target, path)


def relative(value):
    need(isinstance(value, str) and re.fullmatch(r"[A-Za-z0-9_./-]+", value), "Unsafe relative path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and all(x not in ("", ".", "..") for x in value.split("/")),
         "Noncanonical relative path")
    need(p.as_posix() == value, "Noncanonical spelling")
    return p


def digest(value, size=64):
    need(isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(size) + "}", value), "Invalid digest")
    return value


def regular(root, name):
    p = Path(root).joinpath(*relative(name).parts)
    need(p == p.resolve() and p.resolve().is_relative_to(root), "Aliased file")
    need(stat.S_ISREG(p.lstat().st_mode), "Expected regular file")
    return p


def pinned(root, binding):
    need(isinstance(binding, dict) and set(binding) == {"path", "sha256", "bytes"}, "Invalid descriptor")
    digest(binding["sha256"])
    need(type(binding["bytes"]) is int and binding["bytes"] >= 0, "Invalid byte count")
    p = regular(root, binding["path"])
    need(p.stat().st_size == binding["bytes"] and sha(p) == binding["sha256"], "Pinned file mismatch")
    return p


def exact_archive(path, binding):
    need(path.is_file() and not path.is_symlink(), "Missing archive")
    need(path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"], "Archive mismatch")


def clean_env():
    env = dict(os.environ)
    for key in list(env):
        upper = key.upper()
        if upper.startswith(("GITHUB_", "ACTIONS_", "GIT_")) or any(
                word in upper for word in ("TOKEN", "PASSWORD", "SECRET", "CREDENTIAL", "AUTHORIZATION")):
            env.pop(key, None)
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", LANG="C", LC_ALL="C",
        GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_SYSTEM=os.devnull, GIT_CONFIG_GLOBAL=os.devnull,
        GIT_NO_REPLACE_OBJECTS="1", GIT_TERMINAL_PROMPT="0")
    return env


def remaining():
    need(DEADLINE is not None, "Phase deadline absent")
    value = DEADLINE - time.monotonic()
    need(value > 0, "Phase wall deadline exhausted")
    return value


def resource_limits(phase):
    global DEADLINE
    wall_seconds = LIMITS["intake_wall_seconds"] if phase == "intake" else LIMITS["wall_seconds"]
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
    DEADLINE = time.monotonic() + wall_seconds
    def timeout(signum, frame):
        signal.setitimer(signal.ITIMER_REAL, 0)
        raise TimeoutError("Metadata phase wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.signal(signal.SIGTERM, timeout)
    signal.signal(signal.SIGINT, timeout)
    signal.setitimer(signal.ITIMER_REAL, wall_seconds)


def command(c, label, argv, cwd, timeout=180):
    need(re.fullmatch(r"[a-z][a-z0-9_-]{0,79}", label), "Invalid command label")
    prefix = c["evidence"] / (c["phase"] + "-" + label)
    started = time.monotonic()
    record = {"argv": [str(x) for x in argv], "cwd": str(cwd), "status": "STARTED"}
    write_json(prefix.with_suffix(".started.json"), record)
    child = None
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        with prefix.with_suffix(".stdout.log").open("xb") as out, prefix.with_suffix(".stderr.log").open("xb") as err:
            child = subprocess.Popen(record["argv"], cwd=cwd, env=clean_env(),
                stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True)
            child.wait(timeout=min(timeout, remaining()))
        record.update(exit_code=child.returncode, status="PASS" if child.returncode == 0 else "FAILED")
        need(child.returncode == 0, "Metadata command failed: " + label)
    except BaseException as error:
        record.update(status="FAILED", error_type=type(error).__name__)
        raise
    finally:
        if child is not None and child.poll() is None:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait(timeout=5)
        usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
        record["child_cpu_user_seconds"] = usage_after.ru_utime - usage_before.ru_utime
        record["child_cpu_system_seconds"] = usage_after.ru_stime - usage_before.ru_stime
        record["children_maxrss_platform_units_before"] = usage_before.ru_maxrss
        record["children_maxrss_platform_units_after"] = usage_after.ru_maxrss
        record["seconds"] = time.monotonic() - started
        if child is not None:
            record["exit_code"] = child.returncode
        for suffix in ("stdout.log", "stderr.log"):
            path = prefix.with_suffix("." + suffix)
            if path.exists():
                record[suffix] = {"bytes": path.stat().st_size, "sha256": sha(path)}
        write_json(prefix.with_suffix(".json"), record)
    raw = prefix.with_suffix(".stdout.log")
    need(raw.stat().st_size <= 2 * MIB, "Metadata command stdout bound")
    return raw.read_text(encoding="utf-8")


def git(c, label, argv):
    executable = shutil.which("git")
    need(executable is not None, "Git unavailable")
    return command(c, label, [executable, "-c", "core.hooksPath=" + os.devnull,
        "-c", "core.fsmonitor=false", *argv], c["source_repo"])


def check_source(c, label, commit=SOURCE, tree=SOURCE_TREE):
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == commit, "Source HEAD mismatch")
    need(git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == tree, "Source tree mismatch")
    need(git(c, label + "-clean", ["status", "--porcelain=v1", "--untracked-files=all"]) == "",
         "Source checkout is not clean")


def common(a):
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted")
    controls, repo, root = (Path(x).absolute() for x in (a.controls, a.source_repo, a.root))
    for p in (controls, repo, root):
        need(p == p.resolve() and not p.is_symlink(), "Aliased root")
    need(controls.is_dir() and repo.is_dir() and root.is_dir(), "Missing YAML-provided root")
    for x, y in ((root, controls), (root, repo)):
        need(not x.is_relative_to(y) and not y.is_relative_to(x), "Overlapping roots")
    need(controls != repo and not controls.is_relative_to(repo), "Source checkout contains controls")
    if repo.is_relative_to(controls):
        need(repo == controls / "e8-heads-after-seam625-intake01-source", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256),
         "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and p["schema"] == SCHEMA and p["binding_status"] == "FROZEN_READY",
         "Unexpected plan schema or state")
    for key, value in (("repository", REPO), ("branch", BRANCH), ("workflow_path", WORKFLOW),
            ("helpers", HELPERS), ("source", SOURCE_BINDING),
            ("original_intake", ORIGINAL_INTAKE), ("accepted_parent", PARENT), ("approvals", APPROVALS), ("limits", LIMITS)):
        need(p[key] == value, "Fixed original binding mismatch: " + key)
    need(p["runner"]["path"] == CONTROL_PREFIX + "/hosted_prefix_intake.py",
         "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    for binding in HELPERS.values():
        pinned(controls, binding)
    result_contract(controls, p)
    heads_approval = read_json(pinned(controls, APPROVALS["heads"]))
    seam_approval = read_json(pinned(controls, APPROVALS["seam"]))
    approved_targets = read_json(pinned(controls, p["result_intake"]["plan"]))["transport_artifact"]["accepted_targets"]
    need(set(approved_targets) == set(ACCEPTED_TARGET_ORDER) and
         approved_targets[ACCEPTED_TARGET_ORDER[0]] == {
             "source_sha256": heads_approval["source"]["sha256"],
             "object_sha256": heads_approval["object"]["sha256"],
             "receipt_sha256": heads_approval["target"]["sha256"]},
         "Accepted Heads source/object/receipt differs from original result plan")
    need({key: heads_approval[key] for key in EXPECTED_HEADS_APPROVAL_FIELDS} == EXPECTED_HEADS_APPROVAL_FIELDS,
         "Exact accepted Heads original source/object/types/receipts approval changed")
    need({key: seam_approval[key] for key in EXPECTED_SEAM_APPROVAL_FIELDS} == EXPECTED_SEAM_APPROVAL_FIELDS,
         "Exact actual Seam625 full parent approval changed")
    need(heads_approval["module"] == ACCEPTED_TARGET_ORDER[0] and
         heads_approval["accepted_modules"] == 1 and heads_approval["accepted_endpoints"] == 3 and
         heads_approval["master"]["sha256"] == EXPECTED_RESULT["execution_sha256"] and
         heads_approval["source_plan"]["sha256"] == SOURCE_PLAN_SHA and
         heads_approval["source_plan"]["bytes"] == SOURCE_PLAN_BYTES and
         heads_approval["accepted_input_map"] == seam_approval["actual"]["map"] and
         heads_approval["required102"] == seam_approval["actual"]["required102"] and
         seam_approval["actual"]["pairs"] == PARENT["pairs"] == 625 and
         seam_approval["actual"]["map"]["sha256"] == PARENT["modules_sha256"] and
         seam_approval["actual"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         seam_approval["actual"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         seam_approval["ancestry"] == PARENT_ANCESTRY and
         heads_approval["accepted_inputs_recompiled"] is False and
         heads_approval["accepted_inputs_replayed"] is False and
         heads_approval["root_compiler_calls"] == heads_approval["root_replay_calls"] == 0 and
         heads_approval["runtime_successor_map"] is None,
         "Exact original Heads and actual Seam625 compatibility changed")
    for item in ARTIFACTS.values():
        pinned(controls, item["parts_manifest"])
    pinned(controls, SOURCE_BINDING["bundle"]); pinned(controls, ORIGINAL_INTAKE["plan"])
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH,
         "Wrong original workflow repository or branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only original attempt is permitted")
    run = os.environ.get("GITHUB_RUN_ID", "")
    need(re.fullmatch(r"[1-9][0-9]{0,19}", run), "Invalid actual run ID")
    context = {"repository": REPO, "branch": BRANCH, "workflow_path": WORKFLOW,
        "workflow_source_commit": digest(os.environ.get("GITHUB_SHA", ""), 40),
        "run_id": run, "run_attempt": "1"}
    evidence = root / "evidence"
    need(evidence.is_dir() and evidence == evidence.resolve(), "Missing owned evidence root")
    preflight = read_json(regular(root, "evidence/JOB_STARTED.json"))
    need(preflight["status"] == "STARTED" and preflight["wrapper_plan_sha256"] == a.plan_sha256,
         "Preflight status or plan differs")
    need(all(preflight["context"].get(k) == v for k, v in context.items()), "Preflight context differs")
    identity = {"context": context, "wrapper_plan_sha256": a.plan_sha256,
                "controls": str(controls), "source_repo": str(repo), "work_root": str(root)}
    if a.phase == "restore":
        for name in ("inputs", "accepted625", "prefix_intake", "packed"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity,
             "Missing or different original runner context")
    return {"controls": controls, "source_repo": repo, "root": root,
            "evidence": evidence, "context": identity, "plan": p, "phase": a.phase}


def result_contract(controls, plan):
    """Validate required actual metadata; an unresolved template is never invocable."""
    need(set(plan["artifacts"]) == {"base", "delta", "original_result"}, "Artifact keys changed")
    for key in ("base", "delta"):
        need(plan["artifacts"][key] == ARTIFACTS[key], "Exact Seam625 transport changed")
    result = plan["artifacts"]["original_result"]
    need(result == RESULT_ARTIFACT, "Saved original result artifact schema or identities changed")
    pinned(controls, result["outer_manifest"])
    pinned(controls, result["directory"])
    archive = result["archive"]
    need(set(archive) == {"bytes", "sha256"} and type(archive["bytes"]) is int and
         0 < archive["bytes"] <= 2 * 1024**3, "Unbound or oversized original result")
    digest(archive["sha256"])
    need(result["file"] == ORIGINAL_RESULT_FILE and
         archive == {k: ORIGINAL_RESULT_FILE[k] for k in ("bytes", "sha256")},
         "Original published result identity changed")
    digest(result["file"]["git_blob"], 40)
    pinned(controls, {k: result["file"][k] for k in ("path", "sha256", "bytes")})
    intake = plan["result_intake"]
    need(set(intake) == set(RESULT_CONTROL) | {"plan"} and
         all(intake[k] == v for k, v in RESULT_CONTROL.items()), "Result validator changed")
    need(intake["plan"]["path"] == RESULT_PREFIX + "/source_pins.json", "Result intake plan path changed")
    pinned(controls, intake["plan"])
    expected = plan["expected_result"]
    need(set(expected) == EXPECTED_RESULT_KEYS and expected == EXPECTED_RESULT,
         "Result expectation schema or fixed bindings changed")
    n = expected["accepted_target_count"]
    need(type(n) is int and n == len(ACCEPTED_TARGET_ORDER) == 1 and
         TARGET_COUNTS["modules"] == 1 and expected["accepted_endpoint_count"] == 3,
         "Exact one-target accepted Heads native batch is required")
    need(type(expected["pairs"]) is int and expected["pairs"] == PARENT["pairs"] + n and
         type(expected["reused_existing_pair_count"]) is int and
         expected["reused_existing_pair_count"] == PARENT["pairs"], "Prefix arithmetic changed")
    need(expected["parent_master_status"] == "passed", "Original successful Heads master is required")
    for key in ("execution_sha256", "gate_manifest_sha256", "native_context_sha256"):
        digest(expected[key])
    need(expected["native_run_id"] == "e8-native-fixed-carry624-heads_source03-52359174997",
         "Original observed Heads run identity changed")


def first_attempt(c):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, request, fp, code, message, headers, newurl):
            return None
    token = os.environ.pop("GH_TOKEN", None)
    need(isinstance(token, str) and token, "Restore requires authorized read-only API token")
    opener = urllib.request.build_opener(NoRedirect())
    def api(suffix, evidence_name):
        need(evidence_name in ("FIRST_ATTEMPT_CURRENT_RUN.json", "FIRST_ATTEMPT_BRANCH_RUNS.json",
                              "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_02.json",
                              "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_03.json"),
             "Unexpected first-attempt observation name")
        request = urllib.request.Request("https://api.github.com/repos/" + REPO + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "User-Agent": "e8-native10-prefix-intake", "X-GitHub-Api-Version": "2022-11-28"})
        with opener.open(request, timeout=min(30, remaining())) as response:
            need(response.status == 200, "GitHub metadata response failed")
            raw = response.read(2 * MIB + 1)
        need(len(raw) <= 2 * MIB, "GitHub metadata size bound")
        with (c["evidence"] / evidence_name).open("xb") as observed:
            observed.write(raw)
            observed.flush()
            os.fsync(observed.fileno())
        return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)
    ctx = c["context"]["context"]
    current = api("/actions/runs/" + ctx["run_id"], "FIRST_ATTEMPT_CURRENT_RUN.json")
    need(str(current["id"]) == ctx["run_id"] and current["head_sha"] == ctx["workflow_source_commit"],
         "Actual run identity differs")
    need(current["head_branch"] == BRANCH and current["run_attempt"] == 1 and current["path"] == WORKFLOW,
         "Actual workflow identity differs")
    inventory_path = ("/actions/workflows/" + str(current["workflow_id"]) +
                      "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
    observation_names = ("FIRST_ATTEMPT_BRANCH_RUNS.json",
                         "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_02.json",
                         "FIRST_ATTEMPT_BRANCH_RUNS_OBSERVATION_03.json")
    for observation_index, evidence_name in enumerate(observation_names):
        runs = api(inventory_path, evidence_name)
        need(isinstance(runs, dict), "Malformed branch inventory")
        total = runs.get("total_count")
        rows = runs.get("workflow_runs")
        need(type(total) is int and total >= 0 and isinstance(rows, list),
             "Malformed branch inventory")
        need(total <= 1 and len(rows) <= 1, "Prior branch run exists")
        for row in rows:
            need(isinstance(row, dict) and str(row.get("id")) == ctx["run_id"],
                 "Different branch run")
        if total == len(rows) == 1:
            break
        need(not rows, "Inconsistent branch inventory")
        need(observation_index + 1 < len(observation_names), "Incomplete branch run inventory")
        need(remaining() > 2, "Insufficient original phase time for inventory observation")
        time.sleep(2)
    need(runs["total_count"] == len(runs["workflow_runs"]) == 1, "Prior branch run exists")
    need(str(runs["workflow_runs"][0]["id"]) == ctx["run_id"], "Different branch run")
    del token
    write_json(c["evidence"] / "FIRST_ATTEMPT_GUARD.json",
        {"status": "PASS", "context": c["context"], "actual_run": current, "actual_branch_runs": runs})


def prior_phase(c, phase, status):
    record = read_json(c["evidence"] / (phase + ".json"))
    need(record["status"] == status and record["context"] == c["context"], "Prior phase is not passed")
    guard = read_json(c["evidence"] / "FIRST_ATTEMPT_GUARD.json")
    need(guard["status"] == "PASS" and guard["context"] == c["context"], "Original run guard absent")
    return record


def exact_native_bundle(c):
    check_source(c, "base", BASE, BASE_TREE)
    need(git(c, "base-shallow", ["rev-parse", "--is-shallow-repository"]).strip() == "false",
         "Original b00 requires a nonshallow source object graph")
    path = pinned(c["controls"], SOURCE_BINDING["bundle"])
    with path.open("rb") as stream:
        need(stream.readline(128) == b"# v2 git bundle\n", "Expected v2 bundle")
        header = []
        for _ in range(128):
            line = stream.readline(65537)
            need(line and len(line) <= 65536 and line.endswith(b"\n"), "Bounded bundle header")
            if line == b"\n":
                break
            header.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded bundle header")
    prerequisites = [x[1:].split(" ", 1)[0] for x in header if x.startswith("-")]
    heads = [x for x in header if not x.startswith("-")]
    need(prerequisites == [BASE] and len(heads) == 1, "Wrong bundle prerequisites or heads")
    commit, ref = heads[0].split(" ", 1)
    need(commit == SOURCE and re.fullmatch(r"refs/heads/e8-native-source/[A-Za-z0-9_-]{1,96}", ref),
         "Wrong source bundle ref")
    git(c, "bundle-verify", ["bundle", "verify", str(path)])
    need(git(c, "bundle-heads", ["bundle", "list-heads", str(path)]).strip() == heads[0],
         "Bundle head readback mismatch")
    git(c, "bundle-fetch", ["-c", "transfer.fsckObjects=true", "-c", "fetch.fsckObjects=true",
        "-c", "protocol.file.allow=always", "fetch", "--no-tags", "--no-recurse-submodules",
        "--no-write-fetch-head", str(path), ref])
    git(c, "source-checkout", ["checkout", "--detach", SOURCE])
    check_source(c, "frozen")
    proof = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(proof.stat().st_size == SOURCE_PLAN_BYTES and sha(proof) == SOURCE_PLAN_SHA,
         "Original source plan mismatch")
    old = read_json(proof)
    need(old["runner_sha256"] == NATIVE_GATE and old["intake_sha256"] == PARENT_INTAKE and
         old["utility_sha256"] == UTILITY and old["native_input"] == PARENT and
         old["target_order"] == TARGET_ORDER and old["target_counts"] == TARGET_COUNTS and
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 100759},
         "Original Heads batch control/input/profile mismatch")


def intake_plan(c):
    path = pinned(c["controls"], c["plan"]["result_intake"]["plan"])
    plan = read_json(path)
    need(set(plan) == set(RESULT_PLAN_CONTROL) | {"status", "transport_artifact"},
         "Result intake plan keys changed")
    need(all(plan[k] == value for k, value in RESULT_PLAN_CONTROL.items()),
         "Fixed after622 result intake controls/runtime/limits changed")
    need(plan["status"] == "ORIGINAL_HEADS_PASSED_SINGLE_NATIVE_BATCH_INPUT_PLAN",
         "Result intake plan is not the declared actual-evidence plan")
    need(plan["intake_path"] == RESULT_INTAKE_PATH and
         plan["intake_sha256"] == CURRENT_RESULT_INTAKE,
         "Current controller self identity mismatch")
    current = c["plan"]["result_intake"]
    need(current["controller_path"] == CURRENT_RESULT_INTAKE_PATH and
         current["controller_sha256"] == CURRENT_RESULT_INTAKE,
         "Current metadata controller is not separately pinned")
    pinned(c["controls"], {"path": current["controller_path"],
        "sha256": current["controller_sha256"], "bytes": current["controller_bytes"]})
    need(sha(regular(c["source_repo"], RESULT_INTAKE_PATH)) == RESULT_INTAKE,
         "Original proof-required result intake changed")
    for path_key, hash_key, wanted in (("utility_path", "utility_sha256", UTILITY),
            ("legacy_intake_path", "legacy_intake_sha256", LEGACY)):
        need(plan[hash_key] == wanted and sha(regular(c["source_repo"], plan[path_key])) == wanted,
             "Original intake control mismatch")
    artifact = plan["transport_artifact"]
    archive = c["plan"]["artifacts"]["original_result"]["archive"]
    expected = c["plan"]["expected_result"]
    for key, value in (("bytes", archive["bytes"]), ("sha256", archive["sha256"]),
            ("source_commit", SOURCE), ("source_tree", SOURCE_TREE), ("source_plan_sha256", SOURCE_PLAN_SHA),
            ("baseline_pair_count", PARENT["pairs"]),
            ("baseline_source_plan_sha256", PARENT["source_plan_sha256"]),
            ("baseline_intake_receipt_sha256", PARENT["intake_receipt_sha256"]),
            ("baseline_modules_sha256", PARENT["modules_sha256"]), ("baseline_intake_prefix", None),
            ("execution_sha256", expected["execution_sha256"]),
            ("gate_manifest_sha256", expected["gate_manifest_sha256"]),
            ("native_context_sha256", expected["native_context_sha256"]),
            ("native_run_id", expected["native_run_id"]), ("accepted_pair_count", expected["pairs"]),
            ("master_status", expected["parent_master_status"]), ("execution_mode", "native"),
            ("gate_prefix", "gate"), ("gate_manifest", "gate/artifact_files.json")):
        need(artifact[key] == value, "Original result transport mismatch: " + key)
    n = expected["accepted_target_count"]
    need(len(artifact["accepted_target_order"]) == len(set(artifact["accepted_target_order"])) == n,
         "Original complete prefix cardinality mismatch")
    proof = read_json(c["source_repo"] / SOURCE_PLAN_PATH)
    need(artifact["accepted_target_order"] == proof["target_order"][:n] == ACCEPTED_TARGET_ORDER,
         "Original passed Heads target changed")
    need(set(artifact["accepted_targets"]) == set(artifact["accepted_target_order"]),
         "Accepted target metadata differs from original prefix")
    for name in artifact["accepted_target_order"]:
        item = artifact["accepted_targets"][name]
        need(set(item) == {"source_sha256", "object_sha256", "receipt_sha256"} and
             item["source_sha256"] == proof["modules"][name]["sha256"], "Original target source mismatch")
        digest(item["object_sha256"]); digest(item["receipt_sha256"])
    return path, plan


def base_arguments(c):
    return ["--base-archive", str(c["root"] / "inputs/base243.zip"),
        "--base-archive-bytes", str(BASE_ZIP["bytes"]), "--base-archive-sha256", BASE_ZIP["sha256"],
        "--base-manifest-sha256", BASE_MANIFEST,
        "--base-helper", str(pinned(c["controls"], HELPERS["base_content"])),
        "--base-helper-sha256", BASE_HELPER]


def original_recovered(c, accepted):
    path = pinned(c["controls"], ORIGINAL_INTAKE["plan"])
    plan = read_json(path)
    need(plan["intake_sha256"] == PARENT_INTAKE and
         plan["intake_path"] == PARENT_INTAKE_PATH,
         "Exact Seam625 parent validator changed")
    need(sha(regular(accepted, "source_pins.json")) == PARENT["source_plan_sha256"] and
         read_json(accepted / "source_pins.json") == plan, "Exact Seam625 source plan changed")
    helper_path = regular(c["source_repo"], plan["intake_path"])
    need(sha(helper_path) == PARENT_INTAKE, "Exact Seam625 source mismatch")
    spec = importlib.util.spec_from_file_location("unchanged_original_seam625", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": PARENT_INTAKE, "input": str(accepted), "context": c["context"]})
    try:
        os.chdir(c["source_repo"])
        with (c["evidence"] / "original-recovered.stdout.log").open("x") as out, \
             (c["evidence"] / "original-recovered.stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            old_plan = helper.read_json(accepted / "source_pins.json")
            utility = helper.utility(c["source_repo"], old_plan)
            actual = helper.recovered(accepted, old_plan, utility)
        need(len(actual["modules"]) == PARENT["pairs"] and sha(actual["receipt_path"]) == PARENT["intake_receipt_sha256"],
             "Exact Seam625 parent validation mismatch")
        need(actual["forest_ancestry"] == actual["receipt"]["ancestry"] == PARENT_ANCESTRY and
             actual["forest_ancestry"]["serial_native_edges"] == 3 and
             actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 19 and
             "chain_length" not in actual["receipt"], "Exact Seam625 inherited forest changed")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": PARENT_INTAKE, "accepted_parent": PARENT,
             "input": str(accepted), "context": c["context"], "proof_actions": 0})
    finally:
        os.chdir(cwd)


def restore(c):
    first_attempt(c)
    base = ARTIFACTS["base"]
    command(c, "base-parts", [sys.executable, str(pinned(c["controls"], HELPERS["base_parts"])),
        "--manifest", str(pinned(c["controls"], base["parts_manifest"])),
        "--manifest-sha256", base["parts_manifest"]["sha256"],
        "--output", str(c["root"] / "inputs/base243.zip"),
        "--receipt", str(c["evidence"] / "base-parts.json")], c["controls"], 90)
    exact_archive(c["root"] / "inputs/base243.zip", base["archive"])
    item = ARTIFACTS["delta"]
    delta = c["controls"] / DELTA_ARCHIVE_PATH
    need(not os.path.lexists(delta), "Preserve previous Seam625 reconstruction")
    command(c, "delta-parts", [sys.executable, str(pinned(c["controls"], HELPERS["delta_parts"])),
        "--repository-root", str(c["controls"]),
        "--manifest", str(pinned(c["controls"], item["parts_manifest"])),
        "--manifest-sha256", item["parts_manifest"]["sha256"],
        "--output", str(delta),
        "--receipt", str(c["evidence"] / "delta-parts.json")], c["controls"], 90)
    delta = regular(c["controls"], DELTA_ARCHIVE_PATH)
    exact_archive(delta, item["archive"])
    exact_native_bundle(c)
    intake_plan(c)
    command(c, "restore625", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", str(PARENT["pairs"]),
        "--source-plan-sha256", PARENT["source_plan_sha256"],
        "--intake-receipt-sha256", PARENT["intake_receipt_sha256"],
        "--modules-sha256", PARENT["modules_sha256"], "--output", str(c["root"] / "accepted625")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted625/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == PARENT and rec["producer_sha256"] == INPUT_TRANSPORT, "Original delta restore failed")
    original_recovered(c, c["root"] / "accepted625/intake")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_SEAM625_RESTORED", "accepted_parent": PARENT,
            "original_seam625_recovered_invoked": True, "original_receipts_rewritten": False}


def result_archive(c):
    """Read the fixed original published ZIP; no slicing, copying or recompression."""
    item = c["plan"]["artifacts"]["original_result"]
    binding = item["file"]
    result_zip = item["archive"]
    need(binding == ORIGINAL_RESULT_FILE and
         result_zip == {k: binding[k] for k in ("bytes", "sha256")},
         "Original published archive binding changed")
    path = regular(c["controls"], binding["path"])
    before = path.stat()
    need(before.st_size == binding["bytes"], "Original archive size mismatch")
    write_json(c["evidence"] / "DIRECT_ORIGINAL_RESULT_STARTED.json",
        {"original_file": binding, "original_archive": result_zip,
         "source": str(path), "recompression": False, "new_parts_created": False})
    whole = hashlib.sha256()
    git_blob = hashlib.sha1(("blob " + str(binding["bytes"]) + "\0").encode())
    count = 0
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(MIB), b""):
            count += len(block)
            need(count <= binding["bytes"], "Original archive overrun")
            whole.update(block); git_blob.update(block)
    after = path.stat()
    need((before.st_dev, before.st_ino, before.st_mode, before.st_size,
          before.st_mtime_ns, before.st_ctime_ns) ==
         (after.st_dev, after.st_ino, after.st_mode, after.st_size,
          after.st_mtime_ns, after.st_ctime_ns), "Original archive changed while reading")
    need(count == binding["bytes"] and whole.hexdigest() == binding["sha256"] and
         git_blob.hexdigest() == binding["git_blob"], "Original published archive bytes differ")
    exact_archive(path, result_zip)
    write_json(c["evidence"] / "DIRECT_ORIGINAL_RESULT_VERIFIED.json",
        {"status": "EXACT_ORIGINAL_PUBLISHED_RESULT_VERIFIED", "original_file": binding,
         "original_archive": result_zip, "recompression": False, "new_parts_created": False,
         "copied_or_rewritten": False})
    return path


def actual_intake(c):
    out = c["root"] / "prefix_intake"
    expected = c["plan"]["expected_result"]
    intake_sha = c["plan"]["result_intake"]["plan"]["sha256"]
    rec = read_json(out / "intake_receipt.json")
    modules = read_json(out / "modules.json")
    path, plan = intake_plan(c)
    need(rec["status"] == INTAKE_STATUS and rec["pairs"] == expected["pairs"] and len(modules) == expected["pairs"],
         "Original intake has not accepted the expected successor")
    need(rec["accepted_target_count"] == expected["accepted_target_count"] and
         rec["reused_existing_pair_count"] == PARENT["pairs"] and
         rec["parent_master_status"] == expected["parent_master_status"] and rec["new_mathematical_results_in_this_intake"] == 0,
         "Original accepted Heads scope changed")
    need(rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0,
         "Unexpected proof/query activity")
    need(rec["source_plan_sha256"] == sha(out / "source_pins.json") == intake_sha and
         rec["modules_sha256"] == sha(out / "modules.json") and
         rec["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Actual intake metadata binding mismatch")
    old_modules = read_json(c["root"] / "accepted625/intake/modules.json")
    names = set(plan["transport_artifact"]["accepted_target_order"])
    need(set(modules) == set(old_modules) | names and not set(old_modules) & names,
         "Successor membership differs from complete original prefix")
    need(all(modules[name] == item for name, item in old_modules.items()),
         "Complete accepted Seam625 records changed")
    parent_receipt = read_json(c["root"] / "accepted625/intake/intake_receipt.json")
    ancestry = rec["ancestry"]
    need(rec["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         "chain_length" not in rec and ancestry["kind"] == "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST" and
         parent_receipt["ancestry"] == PARENT_ANCESTRY and
         ancestry["forest"] == parent_receipt["ancestry"]["forest"] and
         ancestry["serial_native_edges"] == 4 and ancestry["maximum_effective_ancestry_depth"] == 20,
         "Actual prefix forest ancestry changed")
    need(ancestry["root_input"] == parent_receipt["ancestry"]["root_input"],
         "Original fixed622 root identity changed")
    need(rec["unaccepted_objects_preserved_but_excluded"] == expected["unaccepted_objects"] == {} and
         expected["excluded_target_order"] == TARGET_ORDER[1:] and
         all(name not in modules for name in expected["excluded_target_order"]),
         "Exact single-target original scope changed")
    core = modules[ACCEPTED_TARGET_ORDER[0]]
    accepted = plan["transport_artifact"]["accepted_targets"][ACCEPTED_TARGET_ORDER[0]]
    need(core["source_sha256"] == accepted["source_sha256"] and
         core["object_sha256"] == accepted["object_sha256"] and len(core["endpoints"]) == 3 and
         core["provenance"]["kind"] == "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" and
         core["provenance"]["target_receipt_sha256"] == accepted["receipt_sha256"],
         "Accepted Heads source/object/provenance changed")
    need(core == EXPECTED_ADDED_RECORD, "Complete original Heads source/object/provenance record changed")
    accepted_receipt = regular(out, "proof_basis/target-0.json")
    need(sha(accepted_receipt) == accepted["receipt_sha256"] and
         read_json(accepted_receipt)["status"] == "passed", "Original accepted Heads evidence changed")
    return {"pairs": expected["pairs"], "source_plan_sha256": intake_sha,
            "intake_receipt_sha256": sha(out / "intake_receipt.json"),
            "modules_sha256": sha(out / "modules.json")}


def intake(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_SEAM625_RESTORED")
    check_source(c, "intake-source")
    archive = result_archive(c)
    path, plan = intake_plan(c)
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(out), "Preserve previous intake attempt")
    command(c, "fixed-after622", [sys.executable, str(regular(c["controls"], c["plan"]["result_intake"]["controller_path"])),
        "--artifact", str(archive), "--pins", str(path), "--pins-sha256", c["plan"]["result_intake"]["plan"]["sha256"],
        "--parent-intake", str(c["root"] / "accepted625/intake"), "--out", str(out)],
        c["source_repo"], LIMITS["intake_wall_seconds"])
    bindings = actual_intake(c)
    exact_archive(archive, c["plan"]["artifacts"]["original_result"]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "ORIGINAL_AFTER_SEAM625_HEADS_INTAKE_PASS", "actual_intake": bindings,
            "accepted_target_count": c["plan"]["expected_result"]["accepted_target_count"],
            "original_master_status": c["plan"]["expected_result"]["parent_master_status"],
            "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "ORIGINAL_AFTER_SEAM625_HEADS_INTAKE_PASS")
    check_source(c, "pack-source")
    bindings = actual_intake(c)
    need(bindings == prior["actual_intake"] == read_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json"),
         "Actual successful intake changed before packing")
    out = c["root"] / "packed"
    need(not os.path.lexists(out), "Preserve previous transport attempt")
    command(c, "fixed-after622-transport", [sys.executable, str(pinned(c["controls"], HELPERS["result_content"])),
        "pack", *base_arguments(c), "--input", str(c["root"] / "prefix_intake"),
        "--accepted-pairs", str(bindings["pairs"]), "--source-plan-sha256", bindings["source_plan_sha256"],
        "--intake-receipt-sha256", bindings["intake_receipt_sha256"],
        "--modules-sha256", bindings["modules_sha256"], "--output", str(out)],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(out / "PACK_RECEIPT.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS" and
         rec["accepted_input"] == bindings and rec["producer_sha256"] == OUTPUT_TRANSPORT,
         "Original exact transport pack did not pass")
    need(rec["original_receipts_rewritten"] is False and rec["proof_or_intake_invocations"] == 0,
         "Transport changed original provenance")
    exact_archive(out / "intake_delta_content.zip",
        {"bytes": rec["delta_archive_bytes"], "sha256": rec["delta_archive_sha256"]})
    need(sha(out / "MANIFEST.json") == rec["delta_manifest_sha256"] and
         sha(out / "INVENTORY.json") == rec["inventory_sha256"], "Actual transport metadata mismatch")
    files = {}
    for name in ("PACK_STARTED.json", "INVENTORY.json", "MANIFEST.json",
                 "intake_delta_content.zip", "PACK_RECEIPT.json"):
        path = out / name
        files[name] = {"bytes": path.stat().st_size, "sha256": sha(path)}
    need(actual_intake(c) == bindings, "Intake changed while transport was packed")
    check_source(c, "pack-final")
    record = {"status": "EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS", "actual_intake": bindings,
        "base_archive": BASE_ZIP, "base_manifest_sha256": BASE_MANIFEST, "files": files,
        "original_master_status": c["plan"]["expected_result"]["parent_master_status"], "compiler_invocations": 0,
        "checker_invocations": 0, "query_invocations": 0}
    write_json(c["evidence"] / "SUCCESSOR_TRANSPORT_BINDINGS.json", record)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("restore", "intake", "pack"))
    for name in ("controls", "plan", "plan-sha256", "root", "source-repo"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    resource_limits(args.phase)
    c = common(args)
    receipt = c["evidence"] / (args.phase + ".json")
    need(not os.path.lexists(receipt), "Preserve previous phase result")
    rec = {"status": "STARTED", "phase": args.phase, "context": c["context"], "limits": LIMITS,
           "effective_wall_seconds": LIMITS["intake_wall_seconds"] if args.phase == "intake" else LIMITS["wall_seconds"],
           "compiler_invocations": 0, "checker_invocations": 0, "query_invocations": 0}
    write_json(receipt, rec)
    started = time.monotonic()
    try:
        rec.update({"restore": restore, "intake": intake, "pack": pack}[args.phase](c))
    except BaseException as error:
        rec.update(status="FAILED_METADATA_CONTINUATION", error_type=type(error).__name__,
                   error=str(error)[:1000])
        raise
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        rec["seconds"] = time.monotonic() - started
        write_json(receipt, rec, replace=True)
        print(json.dumps({"phase": args.phase, "status": rec["status"], "receipt": str(receipt)},
                         sort_keys=True), flush=True)


if __name__ == "__main__":
    main()




