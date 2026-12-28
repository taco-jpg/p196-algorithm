#!/usr/bin/env python3
"""Fixed append of accepted Fifth03 to actual Sixth625, preserving its original Carry624 proof context."""
from pathlib import Path, PurePosixPath
import argparse, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-fifth-after-sixth625-intake01"
WORKFLOW = ".github/workflows/research-e8-fifth-after-sixth625-intake01.yml"
SCHEMA = "e8-fixed-fifth-on-sixth625-original-results-intake-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "6428242b7134ae9138d8f7e5ab6cb1695b6a089f"
SOURCE_TREE = "2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/phase_nine_fifth_carry62403_source_pins.json"
SOURCE_PLAN_SHA = "3781860f8683469c69bcfd1e9298080d82662462a62117ff5964c9894a6b4b78"
SOURCE_PLAN_BYTES = 295737
BUNDLE_SHA = "fb2c5d116f595b8a7944fc70420540b2909f4298ae762ea425d346d262ab8123"
BUNDLE_BYTES = 5328691
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
NATIVE_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
PARENT_INTAKE = "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"
PARENT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_TRANSPORT = "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3"
RESULT_INTAKE = "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
CURRENT_RESULT_INTAKE = "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
CURRENT_RESULT_INTAKE_PATH = "research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_279f_history.py"
OUTPUT_TRANSPORT = "05bb66be5c8b4802920291921490ddbecdb41e028901251a7b3759b60dd9749c"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
DD5 = "dd5e2dd17d8c143638f5835a2f5cf7b3b495991baa64918123296fd43cac3e03"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_STATUS = "EXACT_FIFTH_ON_SIXTH626_FIXED_APPEND_RESTORED_NO_PROOF_EXECUTION"
CONTROL_PREFIX = "research/ci/e8_fifth_after_sixth625_intake01_v1"
RESULT_PREFIX = "research/ci/e8_fifth_after_sixth625_intake01_v1"
ORIGINAL_RESULT_FILE = {"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/result_packet/native_result.zip","sha256":"a6e85725e48f27d6cbe328e92bcf0d72761bb0349ca06979357012373f9e3c4c","bytes":26043013,"git_blob":"0a4e902982d77f9fcf1fb1ecea0b06bac228beda"}
MIB = 1048576
LIMITS = {"address_space_bytes": 8589934592, "cpu_affinity_count": 1, "cpu_seconds": 1200, "wall_seconds": 1260, "intake_wall_seconds": 3600}
PARENT = {"pairs":624,"source_plan_sha256":"17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff","intake_receipt_sha256":"d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348","modules_sha256":"798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713"}
BASE_ZIP = {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}
DELTA_ZIP = {"bytes":321264118,"sha256":"f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"}
DELTA_ARCHIVE_PATH = "reports/research/EightSixthAfterCarry624Intake02/52231329807/original_output/packed/intake_delta_content.zip"
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955"
HELPERS = {"base_content":{"bytes":9720,"path":"research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py","sha256":"fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"},"base_parts":{"bytes":3696,"path":"research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py","sha256":"c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"},"delta_content":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/restore_sixth625.py","sha256":"4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3","bytes":15491},"delta_parts":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/reassemble_sixth625.py","sha256":"547b25338f99d1ce8a2cea871bb29f5b4302f5e968e671ef8dd05f41a9b40a5d","bytes":6094},"result_content":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_fifth626_content_transport_v1.py","sha256":"05bb66be5c8b4802920291921490ddbecdb41e028901251a7b3759b60dd9749c","bytes":15476},"result_parts":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/reassemble_fifth_original.py","sha256":"fff3a8027fe98b9c8c8b8255671a74b97a13cc5b7353527616777239b51944e0","bytes":10307},"historical_result_intake":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_c458_history.py","sha256":"54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26","bytes":78898},"historical_parent_reuse_intake":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_c6b42d5_history.py","sha256":"e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858","bytes":90387},"original_validator":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_279f_history.py","sha256":"20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8","bytes":95776},"append_controller":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_fifth_after_sixth625_v1.py","sha256":"b59f8686bbd06d5ae561d1cffc9930031ee0921db4db0970fda8b0ef4ce89bb7","bytes":47089}}
ARTIFACTS = {"base":{"archive":{"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"},"manifest_sha256":"6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2","parts_manifest":{"bytes":2393,"path":"research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json","sha256":"6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}},"delta":{"archive":{"bytes":321264118,"sha256":"f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"},"manifest_sha256":"943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955","parts_manifest":{"path":"reports/research/EightSixthAfterCarry624Intake02/52231329807/original_member_parts/18025342376/packed/intake_delta_content.zip/PARTS.json","sha256":"bf5dbb651927574437b00253804a4ffdc9c347a963736f164adfd9b86574ae97","bytes":32955}}}
SOURCE_BINDING = {"base_commit":"d788998ed6ac44d7ec5c3549ab48990e47ec417d","base_tree":"920207a90fd9c0209ec66ab9059bd149e27a532f","commit":"6428242b7134ae9138d8f7e5ab6cb1695b6a089f","tree":"2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf","bundle":{"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/result_packet/native_source/native_source.bundle","sha256":"fb2c5d116f595b8a7944fc70420540b2909f4298ae762ea425d346d262ab8123","bytes":5328691},"proof_plan_path":"research/ci/e8_prefix_certificate_recovery/phase_nine_fifth_carry62403_source_pins.json","proof_plan_sha256":"3781860f8683469c69bcfd1e9298080d82662462a62117ff5964c9894a6b4b78","proof_plan_bytes":295737}
ORIGINAL_INTAKE = {"controller_sha256":"e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858","legacy_sha256":"b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95","plan":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/original_carry/source_pins.json","sha256":"17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff","bytes":3687},"utility_sha256":"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"}
RESULT_CONTROL = {"controller_path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_279f_history.py","controller_sha256":"20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8","controller_bytes":95776,"utility_sha256":"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9","legacy_sha256":"b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
RESULT_PLAN_CONTROL = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
TARGET_COUNTS = {"modules":1,"restoration_modules":0,"new_proof_modules":1,"literal_data_modules":0,"printed_endpoints":2,"restored_endpoints":0,"new_endpoints":2}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "result_intake",
    "accepted_parent", "expected_result", "approvals", "limits"}
EXPECTED_RESULT = {"pairs":626,"accepted_target_count":1,"reused_existing_pair_count":625,"parent_master_status":"passed","accepted_endpoint_count":2,"original_native_input_pairs":624,"only_appended_module":"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound","composition_layers":1,"maximum_effective_ancestry_depth":20,"native_edge_above625":False}
EXPECTED_RESULT_KEYS = set(EXPECTED_RESULT)
RESULT_ARTIFACT = {"archive":{"bytes":26043013,"sha256":"a6e85725e48f27d6cbe328e92bcf0d72761bb0349ca06979357012373f9e3c4c"},"file":{"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/result_packet/native_result.zip","sha256":"a6e85725e48f27d6cbe328e92bcf0d72761bb0349ca06979357012373f9e3c4c","bytes":26043013,"git_blob":"0a4e902982d77f9fcf1fb1ecea0b06bac228beda"},"outer_manifest":{"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_archives/18033256766/PARTS.json","sha256":"a0cd878b2151b143c887fc0d2fb766944dadad72906af33903ff40c9f2b9257d","bytes":9625},"directory":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/ORIGINAL_ARCHIVE_DIRECTORY.json","sha256":"f4042ec09daba443b84eed1e0ad180eb30c6bbe76fd37c60b6e4e825a9a625c0","bytes":645136}}
APPROVALS = {"fifth":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/references/accepted_fifth.json","sha256":"c79319a4fc278a6fb5d22247268d583d9c23562cfdb9cf9fae0e910537b84bc3","bytes":9965},"parent":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/references/accepted_sixth625.json","sha256":"8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06","bytes":11741}}
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound"]
ACCEPTED_TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound"]
PARENT_ANCESTRY = {"kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST", "root_input": {"composition_profile_sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "pairs": 622, "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"}, "forest": {"kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST", "base_forest": {"kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST", "base_forest": {"composition_layers": 1, "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST", "maximum_effective_ancestry_depth": 14, "maximum_original_chain_length": 13, "original_chain_lengths": {"even": 13, "local": 13}}, "base_effective_ancestry_depth": 14, "original_chain_lengths": {"mass": 14, "boundary": 14, "charge": 14}, "maximum_input_ancestry_depth": 14, "composition_layers": 1, "maximum_effective_ancestry_depth": 15}, "base_effective_ancestry_depth": 15, "original_chain_lengths": {"scalar": 14}, "maximum_input_ancestry_depth": 15, "composition_layers": 1, "maximum_effective_ancestry_depth": 16}, "serial_native_edges": 2, "maximum_effective_ancestry_depth": 18}
OUTPUT_PARENT = {"pairs":625,"source_plan_sha256":"e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc","intake_receipt_sha256":"288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff","modules_sha256":"82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"}
OUTPUT_PARENT_ANCESTRY = {"kind":"NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST","root_input":{"composition_profile_sha256":"04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb","intake_path":"research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py","intake_receipt_sha256":"ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3","intake_sha256":"c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231","modules_sha256":"5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0","pairs":622,"source_plan_sha256":"a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"},"forest":{"kind":"FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST","base_forest":{"kind":"FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST","base_forest":{"composition_layers":1,"kind":"FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST","maximum_effective_ancestry_depth":14,"maximum_original_chain_length":13,"original_chain_lengths":{"even":13,"local":13}},"base_effective_ancestry_depth":14,"original_chain_lengths":{"mass":14,"boundary":14,"charge":14},"maximum_input_ancestry_depth":14,"composition_layers":1,"maximum_effective_ancestry_depth":15},"base_effective_ancestry_depth":15,"original_chain_lengths":{"scalar":14},"maximum_input_ancestry_depth":15,"composition_layers":1,"maximum_effective_ancestry_depth":16},"serial_native_edges":3,"maximum_effective_ancestry_depth":19}
ACTUAL_PARENT_PLAN = {"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/actual_parent/source_pins.json","sha256":"e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc","bytes":3656}
APPEND_CONTROL = {"controller":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_fifth_after_sixth625_v1.py","sha256":"b59f8686bbd06d5ae561d1cffc9930031ee0921db4db0970fda8b0ef4ce89bb7","bytes":47089},"plan":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/APPEND626_SOURCE_PINS.json","sha256":"2135d07415998415276ca04f94184ff4fa003c86cc47cd083a43f3d00ae45090","bytes":3600},"profile":{"path":"research/ci/e8_prefix_certificate_recovery/fifth_on_sixth626_profile_v1.json","sha256":"7d71a083e462644d143d4ac2cd79ff3f56153950fb092b5836528041b00a39eb","bytes":21439}}
APPEND_PROFILE = {"schema":"p196.e8-fixed-fifth-on-sixth626-append-profile.v1","status":"SOURCE_ONLY_EXACT_ACCEPTED_CONTEXTS_NO_ACTUAL626","module":"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound","sixth_module":"P196.NeutralNineCap.EightBulkPhaseNineSixthProfile","parent":{"pairs":625,"plan":{"git_blob":"bb499f30f9065ae89483c0717ad0e05a8f6ccc49","sha256":"e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc","bytes":3656},"receipt":{"git_blob":"2e4a1e2fa70afa802366c98663d50caf5f80d1c9","sha256":"288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff","bytes":574120},"map":{"git_blob":"a8697c361f4b7792863a24e82b6d6c379ebcf333","sha256":"82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f","bytes":1822019},"admission":{"git_blob":"4c4f7cf43b6241a160b932460bf96300f943fcd4","sha256":"8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06","bytes":11741}},"original_native_input":{"pairs":624,"plan":{"git_blob":"6d98dd6fbbe6418815f3b98af53808ae5a61f55a","sha256":"17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff","bytes":3687},"receipt":{"git_blob":"4c411c1fda3c997d2008511c49ad8511ec2a4782","sha256":"d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348","bytes":588476},"map":{"git_blob":"592fc2f53f830b8d4766803b9587c6ab602baf8d","sha256":"798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713","bytes":1819133},"admission":{"git_blob":"08ce7ac639858d510691723c25cc0278d5014a82","sha256":"153df61a92e988e3dc03964106688d5a1d4dfb5e45c7c8d49d5f286286931916","bytes":9575}},"fifth":{"admission":{"git_blob":"d4d4472e3721a8ad41d9468ea83c820f976acbdf","sha256":"c79319a4fc278a6fb5d22247268d583d9c23562cfdb9cf9fae0e910537b84bc3","bytes":9965},"source":{"git_blob":"d8335b03e31ff6ff89d48e0dde9d3b73d2874292","sha256":"d8bf0d55995cbc92e0f817925a9e158e69d25caea76deb31d624d49d779af269","bytes":18114},"object":{"git_blob":"0fbdee4b5211ef3d483b98aa80cf48d337bbe67b","sha256":"4046e2d38d60a7020322bb4842fd56d38271148612da815d221e2708df939729","bytes":1985968,"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/history/e8-native-fixed-carry624-phase_nine_fifth-52250327590/payload/lib/P196/NeutralNineCap/EightBulkPhaseNineFifthPredecessorBound.olean","opaque_body_GET_forbidden":True},"source_plan":{"git_blob":"8e1cc4e7476b70a01372d65f2b68ad821fc4202d","sha256":"3781860f8683469c69bcfd1e9298080d82662462a62117ff5964c9894a6b4b78","bytes":295737},"master":{"git_blob":"5a22884c04a3538bd7cf2f11811ebf24547af6bd","sha256":"66a4d985da48755db42b6bd098671de7549e1c1592f9ed82bd00f151a990b871","bytes":1948457},"target_receipt":{"git_blob":"df62b849576e734c7dcf1947588fd39d7bb33875","sha256":"b8d37d34c8c6be7662e67c3e7ce40a29272367fb770e68ef79f2dab8d022452b","bytes":6274},"required104":{"git_blob":"19ecc5c39ac11a685644763c6bb28268f90ad05f","sha256":"b248ed0c1da6175b8af6328cad7e2936d32e7c2bf4f7ba880bba46348c280ecf","bytes":157792},"validation_plan":{"git_blob":"e36fae5037bd300e729b28a4b8d1f7f59aa27459","sha256":"4c4fc753cf96e7d661740c9fd9235725a47ef2d29f248a260c7009bca9a1c350","bytes":3704},"transport_artifact":{"bytes":26043013,"sha256":"a6e85725e48f27d6cbe328e92bcf0d72761bb0349ca06979357012373f9e3c4c","gate_prefix":"gate","gate_manifest":"gate/artifact_files.json","gate_manifest_sha256":"aa47180baf482d88590bea314ef5a00e24738b611d48d1ea3b31289b5c636191","gate_manifest_entries":1784,"execution_sha256":"66a4d985da48755db42b6bd098671de7549e1c1592f9ed82bd00f151a990b871","source_plan_sha256":"3781860f8683469c69bcfd1e9298080d82662462a62117ff5964c9894a6b4b78","master_status":"passed","source_commit":"6428242b7134ae9138d8f7e5ab6cb1695b6a089f","baseline_intake_prefix":None,"baseline_intake_receipt_sha256":"d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348","baseline_modules_sha256":"798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713","baseline_pair_count":624,"accepted_target_order":["P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound"],"accepted_targets":{"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound":{"source_sha256":"d8bf0d55995cbc92e0f817925a9e158e69d25caea76deb31d624d49d779af269","object_sha256":"4046e2d38d60a7020322bb4842fd56d38271148612da815d221e2708df939729","receipt_sha256":"b8d37d34c8c6be7662e67c3e7ce40a29272367fb770e68ef79f2dab8d022452b"}},"accepted_pair_count":625,"execution_mode":"native","native_run_id":"e8-native-fixed-carry624-phase_nine_fifth-52250327590","source_tree":"2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf","native_context_sha256":"86891d99b83610d10f85fa6a8319b2e429c205cf5eb2604cd4ba5c54e5eb1077","baseline_source_plan_sha256":"17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff","native_source_packet":{"prefix":"native_source","manifest_sha256":"2f76bf0631675fb2a2bb79c9836aabe548f142bbdc37da5e59009d02d83fd87b","manifest_bytes":533771,"bundle_sha256":"fb2c5d116f595b8a7944fc70420540b2909f4298ae762ea425d346d262ab8123","bundle_bytes":5328691,"delta_sha256":"64fba7711af568733a61922ed735eeca41d8c9bf549dfd29b1b54acc666fdd91","delta_bytes":12911550}},"original_native_context":{"controller_sha256":"12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664","execution_mode":"native","native_history_root":"/home/runner/work/_temp/e8-hosted-phase-nine-fifth-carry624-03/history","native_run_id":"e8-native-fixed-carry624-phase_nine_fifth-52250327590","schema":"e8-native-proof-context-v1","source_bundle_base_commit":"d788998ed6ac44d7ec5c3549ab48990e47ec417d","source_bundle_sha256":"fb2c5d116f595b8a7944fc70420540b2909f4298ae762ea425d346d262ab8123","source_commit":"6428242b7134ae9138d8f7e5ab6cb1695b6a089f","source_plan_sha256":"3781860f8683469c69bcfd1e9298080d82662462a62117ff5964c9894a6b4b78","source_tree":"2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf"},"expected_complete_record":{"source":"sources/P196/NeutralNineCap/EightBulkPhaseNineFifthPredecessorBound.lean","object":"lib/P196/NeutralNineCap/EightBulkPhaseNineFifthPredecessorBound.olean","source_sha256":"d8bf0d55995cbc92e0f817925a9e158e69d25caea76deb31d624d49d779af269","object_sha256":"4046e2d38d60a7020322bb4842fd56d38271148612da815d221e2708df939729","imports":["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"],"endpoints":["NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_suffix_predecessor","NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_fifth_last_le_ten"],"provenance":{"kind":"INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH","source_commit":"6428242b7134ae9138d8f7e5ab6cb1695b6a089f","master_sha256":"66a4d985da48755db42b6bd098671de7549e1c1592f9ed82bd00f151a990b871","target_receipt_sha256":"b8d37d34c8c6be7662e67c3e7ce40a29272367fb770e68ef79f2dab8d022452b","original_input_map_sha256":"798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713","classification":"NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE","definition_only":False,"new_mathematical_credit_in_original_batch":True,"original_source_binding":{"module":"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound","path":"research/checkpoints/e8-prefix-certificate-recovery/continuation154/phase_nine_fifth/FifthSource03.lean","sha256":"d8bf0d55995cbc92e0f817925a9e158e69d25caea76deb31d624d49d779af269","bytes":18114,"imports":["P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"],"endpoints":["NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_suffix_predecessor","NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_fifth_last_le_ten"],"classification":"NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE","definition_only":False,"options":["set_option autoImplicit False","set_option Elab.async False","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"],"new_mathematical_credit":True},"native_run_id":"e8-native-fixed-carry624-phase_nine_fifth-52250327590","source_tree":"2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf","native_context_sha256":"86891d99b83610d10f85fa6a8319b2e429c205cf5eb2604cd4ba5c54e5eb1077","native_source_binding":{"base_commit":"8a4befbde3cb808e83ac470d0ae6cdf4e139331d","packet_manifest_sha256":"2f76bf0631675fb2a2bb79c9836aabe548f142bbdc37da5e59009d02d83fd87b","bundle_sha256":"fb2c5d116f595b8a7944fc70420540b2909f4298ae762ea425d346d262ab8123","delta_sha256":"64fba7711af568733a61922ed735eeca41d8c9bf549dfd29b1b54acc666fdd91"},"publication_commit":None,"native_source_commit_is_not_publication_identity":True}},"public_types":[{"name":"NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_suffix_predecessor","header":"theorem returning_phase_nine_suffix_predecessor\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    (capCell k R 8 1=1 ∨ capCell k R 8 1=10) ∧\n    (capCell k R 8 2=5 ∨ capCell k R 8 2=14) ∧\n    (capCell k R 8 3=5 ∨ capCell k R 8 3=14) ∧\n    (capCell k R 8 4=5 ∨ capCell k R 8 4=14) ∧\n    (capCell k R 8 5=1 ∨ capCell k R 8 5=10) ∧\n    capCell k R 9 5≤11 ∧\n    ((R 0).length=5 →\n      capCell k R 9 5=1 ∧ fifthLastLowAtNine k R=1) :=","pin":{"git_blob":"db75473c478fb500ec04e88bd5f3755605013f53","sha256":"b927a0a6b2e74e2ee70b6aa884c815ec5ee3f6f8dceb104045c9f7047534b366","bytes":661}},{"name":"NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound.returning_phase_nine_fifth_last_le_ten","header":"theorem returning_phase_nine_fifth_last_le_ten\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 5≤(R 0).length)\n    (ha : capCell k R 9 4=6)\n    (hb : capCell k R 9 3=10)\n    (hc : capCell k R 9 2=10)\n    (hd : capCell k R 9 1=6) :\n    capCell k R 9 5≤10 :=","pin":{"git_blob":"13c1f457f27c60e4bbdc973d943352900f0561c0","sha256":"c421488d875f21f9a64060d32c6279e130d1608a7df44fde54bfbba4bbd38579","bytes":323}}]},"runtime":{"lean_release":"leanprover/lean4:v4.19.0","compiler_sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","checker_sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","checker_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","checker_repository":"https://github.com/leanprover/lean4checker"},"limits":{"cpu_affinity_count":1,"threads":1,"address_space_bytes":8589934592,"proof_action_cpu_seconds":1200,"proof_action_wall_seconds":1210,"native_attempt_is_fresh":True},"storage":{"mode":"FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY","maximum_copy_bytes":25598848712,"minimum_free_after_bytes":268435456},"parent_ancestry":{"kind":"NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST","root_input":{"composition_profile_sha256":"04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb","intake_path":"research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py","intake_receipt_sha256":"ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3","intake_sha256":"c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231","modules_sha256":"5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0","pairs":622,"source_plan_sha256":"a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"},"forest":{"kind":"FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST","base_forest":{"kind":"FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST","base_forest":{"composition_layers":1,"kind":"FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST","maximum_effective_ancestry_depth":14,"maximum_original_chain_length":13,"original_chain_lengths":{"even":13,"local":13}},"base_effective_ancestry_depth":14,"original_chain_lengths":{"mass":14,"boundary":14,"charge":14},"maximum_input_ancestry_depth":14,"composition_layers":1,"maximum_effective_ancestry_depth":15},"base_effective_ancestry_depth":15,"original_chain_lengths":{"scalar":14},"maximum_input_ancestry_depth":15,"composition_layers":1,"maximum_effective_ancestry_depth":16},"serial_native_edges":3,"maximum_effective_ancestry_depth":19},"derived_required_order":["P196.Drafts.Agent120NeutralBandCalibration.A120Base","P196.Drafts.Agent120NeutralBandCalibration.A120Template","P196.LatticeBand.Band","P196.LatticeBand.Digits","P196.MovingWall.Norm","P196.LatticeBand.Pairs","P196.MovingWall.NineWireCore","P196.NeutralNineCap.FrontierZeroCycle","P196.N152CarrySeparation.CarrySeparation","P196.N152CarrySeparation.TraceExit","P196.N152CarrySeparation.NeutralRunInverse","P196.N152CarrySeparation.NeutralEvenBarrier","P196.N152CarrySeparation.TerminalPrefixProduct","P196.N152CarrySeparation.TerminalPrefixConstruct","P196.N152CarrySeparation.SevenFrameEntry","P196.N152CarrySeparation.SevenFrameConstruct","P196.N152CarrySeparation.SevenFrameLiteralBridge","P196.N152CarrySeparation.TwoColumnJoin","P196.N152CarrySeparation.PhaseSevenCutJoin","P196.N152CarrySeparation.PhaseSevenRenewalHead","P196.N152CarrySeparation.PhaseSevenTwelve","P196.N152CarrySeparation.WidthEighteenRepair","P196.N152CarrySeparation.RenewalPrefixBarrier","P196.MovingWall.Step","P196.Drafts.Agent120NeutralBandCalibration.A120Certificate","P196.MovingWall.Cert","P196.LatticeBand.Step","P196.LatticeBand.Cert","P196.Agent2SaturatedProfile.ExteriorCharge","P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge","P196.RootedAllPhaseMod11.Core","P196.PaperMod11.Words","P196.N76AssemblyMod11.Core","P196.N76AssemblyMod11.Data","P196.N76CycleLift.PhaseFacts","P196.N76CycleLift.BorderData","P196.P8UniversalPump.Data","P196.V3JunctionClosure.Phases","P196.V3JunctionClosure.Step","P196.N76CycleLift.Normalization","P196.N76CycleLift.Junction","P196.N76CycleLift.Window","P196.N76CycleLift.BorderChecks","P196.N76CycleLift.BorderBlock00","P196.N76CycleLift.BorderBlock01","P196.N76CycleLift.BorderBlock02","P196.N76CycleLift.BorderBlock03","P196.N76CycleLift.BorderBlock04","P196.N76CycleLift.BorderBlock05","P196.N76CycleLift.BorderBlock06","P196.N76CycleLift.BorderBlock07","P196.N76CycleLift.BorderBlock08","P196.N76CycleLift.BorderBlock09","P196.N76CycleLift.BorderBlock10","P196.N76CycleLift.BorderBlock11","P196.N76CycleLift.BorderBlock12","P196.N76CycleLift.BorderBlock13","P196.N76CycleLift.BorderBlock14","P196.N76CycleLift.BorderBlock15","P196.N76CycleLift.BorderBlock16","P196.N76CycleLift.BorderBlock17","P196.N76CycleLift.BorderBlock18","P196.N76CycleLift.BorderFacts","P196.N76CycleLift.Acceptance","P196.N76CycleLift.VariableWindow","P196.N76CycleLift.VariableAcceptance","P196.N76CycleLift.Assembly","P196.N76CycleLift.Lift","P196.N76CycleLift.VariableLift","P196.N76DeterministicSuccessor.WidthControl","P196.N76WidthFourExclusion.WidthFourFrames","P196.N76LiteralBridge.Adapter","P196.N228CycleLift.PhaseReduction","P196.N228CycleLift.Target","P196.N76LiteralBridge.PeriodicAdapter","P196.N152CarrySeparation.AlternateEntry","P196.N152CarrySeparation.RepairedEntry","P196.N152CarrySeparation.RepairedUniform","P196.UniformCapGluing.Core","P196.UniformCapGluing.Collar","P196.N152CycleLift.Target","P196.N152CycleLift.Lift","P196.N152CycleLift.Assembly","P196.N228CycleLift.ClosedAssembly","P196.N228CycleLift.Assembly","P196.UniformCapGluing.First228","P196.PeriodicCapGluing.Core","P196.NeutralNineCap.EightBulkRotation","P196.NeutralNineCap.EightBulkTwoColumnGraph","P196.NeutralNineCap.EightBulkPrefixLift","P196.UniformCapAccounting.Charge","P196.NeutralNineCap.EightBulkMass","P196.UniformCapGluing.SixChecker","P196.UniformCapGluing.Right114","P196.NeutralNineCap.EightBulkCuts","P196.NeutralNineCap.EightBulkPeriod","P196.NeutralNineCap.EightBulkCutPeriod","P196.NeutralNineCap.EightBulkWidth","P196.NeutralNineCap.EightBulkPrefixReturn","P196.NeutralNineCap.EightBulkLocalColumns","P196.NeutralNineCap.EightBulkEvenTerminalBoundary","P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction","P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction","P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"],"compatibility":{"verifier":{"git_blob":"b2a5deee82b22f1bc8680535b70334a93c2f4db8","sha256":"94d78d3cf3fd6f13aa7a62a9faa66d8eb9eb072f87413fc1eb4e2a8617197e3a","bytes":4863},"checks":{"git_blob":"e5a9654dc0648614965d56ab0ece7a555b85899c","sha256":"b8298cb4ce5189cbfa5820bb976144c6fb0c6829f07c26f1fd92f0fa207756fb","bytes":561646},"count":2053},"helpers":{"original_validator":{"git_blob":"279f66538bac846a5d49278ae81989fc8f0a1c80","sha256":"20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8","bytes":95776},"historical_c6":{"git_blob":"c6b42d5dfd25c7e5918db7cbe5920ff422b264eb","sha256":"e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858","bytes":90387},"historical_c458":{"git_blob":"c45838dcea434ff52728e78acfd5a5039999550d","sha256":"54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26","bytes":78898},"storage_source":{"git_blob":"93da374a0261b5067cbf1add984bd06b7d1a3ee9","sha256":"c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231","bytes":65768}},"composition":{"output_pairs":626,"only_appended_module":"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound","single_output_parent_pairs":625,"original_fifth_native_input_pairs":624,"original_native_input_relabelled":False,"original_master_or_plan_rewritten":False,"native_edge_above625":False,"composition_layers":1,"maximum_effective_ancestry_depth":20,"compilers_invoked":0,"checkers_invoked":0,"graph_queries_invoked":0,"actual626":None},"references":{"required104":{"git_blob":"19ecc5c39ac11a685644763c6bb28268f90ad05f","sha256":"b248ed0c1da6175b8af6328cad7e2936d32e7c2bf4f7ba880bba46348c280ecf","bytes":157792},"fifth_admission":{"git_blob":"d4d4472e3721a8ad41d9468ea83c820f976acbdf","sha256":"c79319a4fc278a6fb5d22247268d583d9c23562cfdb9cf9fae0e910537b84bc3","bytes":9965},"parent_admission":{"git_blob":"4c4f7cf43b6241a160b932460bf96300f943fcd4","sha256":"8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06","bytes":11741},"validation_plan":{"git_blob":"e36fae5037bd300e729b28a4b8d1f7f59aa27459","sha256":"4c4fc753cf96e7d661740c9fd9235725a47ef2d29f248a260c7009bca9a1c350","bytes":3704}}}
VALIDATION_RESULT = {"pairs":625,"accepted_target_count":1,"reused_existing_pair_count":624,"parent_master_status":"passed","execution_sha256":"66a4d985da48755db42b6bd098671de7549e1c1592f9ed82bd00f151a990b871","gate_manifest_sha256":"aa47180baf482d88590bea314ef5a00e24738b611d48d1ea3b31289b5c636191","native_context_sha256":"86891d99b83610d10f85fa6a8319b2e429c205cf5eb2604cd4ba5c54e5eb1077","native_run_id":"e8-native-fixed-carry624-phase_nine_fifth-52250327590","accepted_endpoint_count":2,"excluded_target_order":[],"unaccepted_objects":{}}
PLAN_STATIC = {"schema":"e8-fixed-fifth-on-sixth625-original-results-intake-plan-v1","binding_status":"FROZEN_READY","repository":"taco-jpg/p196-algorithm","branch":"research/e8-fifth-after-sixth625-intake01","workflow_path":".github/workflows/research-e8-fifth-after-sixth625-intake01.yml","helpers":{"base_content":{"bytes":9720,"path":"research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py","sha256":"fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"},"base_parts":{"bytes":3696,"path":"research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py","sha256":"c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218"},"delta_content":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/restore_sixth625.py","sha256":"4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3","bytes":15491},"delta_parts":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/reassemble_sixth625.py","sha256":"547b25338f99d1ce8a2cea871bb29f5b4302f5e968e671ef8dd05f41a9b40a5d","bytes":6094},"result_content":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_fifth626_content_transport_v1.py","sha256":"05bb66be5c8b4802920291921490ddbecdb41e028901251a7b3759b60dd9749c","bytes":15476},"result_parts":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/reassemble_fifth_original.py","sha256":"fff3a8027fe98b9c8c8b8255671a74b97a13cc5b7353527616777239b51944e0","bytes":10307},"historical_result_intake":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_c458_history.py","sha256":"54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26","bytes":78898},"historical_parent_reuse_intake":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_c6b42d5_history.py","sha256":"e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858","bytes":90387},"original_validator":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_279f_history.py","sha256":"20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8","bytes":95776},"append_controller":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_fifth_after_sixth625_v1.py","sha256":"b59f8686bbd06d5ae561d1cffc9930031ee0921db4db0970fda8b0ef4ce89bb7","bytes":47089}},"artifacts":{"base":{"archive":{"bytes":50903004,"sha256":"d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"},"manifest_sha256":"6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2","parts_manifest":{"bytes":2393,"path":"research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json","sha256":"6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22"}},"delta":{"archive":{"bytes":321264118,"sha256":"f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"},"manifest_sha256":"943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955","parts_manifest":{"path":"reports/research/EightSixthAfterCarry624Intake02/52231329807/original_member_parts/18025342376/packed/intake_delta_content.zip/PARTS.json","sha256":"bf5dbb651927574437b00253804a4ffdc9c347a963736f164adfd9b86574ae97","bytes":32955}},"original_result":{"archive":{"bytes":26043013,"sha256":"a6e85725e48f27d6cbe328e92bcf0d72761bb0349ca06979357012373f9e3c4c"},"file":{"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/result_packet/native_result.zip","sha256":"a6e85725e48f27d6cbe328e92bcf0d72761bb0349ca06979357012373f9e3c4c","bytes":26043013,"git_blob":"0a4e902982d77f9fcf1fb1ecea0b06bac228beda"},"outer_manifest":{"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_archives/18033256766/PARTS.json","sha256":"a0cd878b2151b143c887fc0d2fb766944dadad72906af33903ff40c9f2b9257d","bytes":9625},"directory":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/ORIGINAL_ARCHIVE_DIRECTORY.json","sha256":"f4042ec09daba443b84eed1e0ad180eb30c6bbe76fd37c60b6e4e825a9a625c0","bytes":645136}}},"source":{"base_commit":"d788998ed6ac44d7ec5c3549ab48990e47ec417d","base_tree":"920207a90fd9c0209ec66ab9059bd149e27a532f","commit":"6428242b7134ae9138d8f7e5ab6cb1695b6a089f","tree":"2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf","bundle":{"path":"reports/research/EightPhaseNineFifthCarry624Native03/52250327590/original_output/result_packet/native_source/native_source.bundle","sha256":"fb2c5d116f595b8a7944fc70420540b2909f4298ae762ea425d346d262ab8123","bytes":5328691},"proof_plan_path":"research/ci/e8_prefix_certificate_recovery/phase_nine_fifth_carry62403_source_pins.json","proof_plan_sha256":"3781860f8683469c69bcfd1e9298080d82662462a62117ff5964c9894a6b4b78","proof_plan_bytes":295737},"original_intake":{"controller_sha256":"e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858","legacy_sha256":"b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95","plan":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/original_carry/source_pins.json","sha256":"17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff","bytes":3687},"utility_sha256":"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"},"result_intake":{"controller_path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_after_scalar_moving622_279f_history.py","controller_sha256":"20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8","controller_bytes":95776,"utility_sha256":"3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9","legacy_sha256":"b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95","plan":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/FIFTH_ORIGINAL_CONTEXT_PLAN.json","sha256":"4c4fc753cf96e7d661740c9fd9235725a47ef2d29f248a260c7009bca9a1c350","bytes":3704}},"append_intake":{"controller":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/intake_fifth_after_sixth625_v1.py","sha256":"b59f8686bbd06d5ae561d1cffc9930031ee0921db4db0970fda8b0ef4ce89bb7","bytes":47089},"plan":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/APPEND626_SOURCE_PINS.json","sha256":"2135d07415998415276ca04f94184ff4fa003c86cc47cd083a43f3d00ae45090","bytes":3600},"profile":{"path":"research/ci/e8_prefix_certificate_recovery/fifth_on_sixth626_profile_v1.json","sha256":"7d71a083e462644d143d4ac2cd79ff3f56153950fb092b5836528041b00a39eb","bytes":21439}},"actual_parent_plan":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/actual_parent/source_pins.json","sha256":"e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc","bytes":3656},"accepted_parent":{"pairs":625,"source_plan_sha256":"e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc","intake_receipt_sha256":"288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff","modules_sha256":"82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"},"original_native_input":{"pairs":624,"source_plan_sha256":"17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff","intake_receipt_sha256":"d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348","modules_sha256":"798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713"},"expected_result":{"pairs":626,"accepted_target_count":1,"reused_existing_pair_count":625,"parent_master_status":"passed","accepted_endpoint_count":2,"original_native_input_pairs":624,"only_appended_module":"P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound","composition_layers":1,"maximum_effective_ancestry_depth":20,"native_edge_above625":False},"validation_result":{"pairs":625,"accepted_target_count":1,"reused_existing_pair_count":624,"parent_master_status":"passed","execution_sha256":"66a4d985da48755db42b6bd098671de7549e1c1592f9ed82bd00f151a990b871","gate_manifest_sha256":"aa47180baf482d88590bea314ef5a00e24738b611d48d1ea3b31289b5c636191","native_context_sha256":"86891d99b83610d10f85fa6a8319b2e429c205cf5eb2604cd4ba5c54e5eb1077","native_run_id":"e8-native-fixed-carry624-phase_nine_fifth-52250327590","accepted_endpoint_count":2,"excluded_target_order":[],"unaccepted_objects":{}},"approvals":{"fifth":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/references/accepted_fifth.json","sha256":"c79319a4fc278a6fb5d22247268d583d9c23562cfdb9cf9fae0e910537b84bc3","bytes":9965},"parent":{"path":"research/ci/e8_fifth_after_sixth625_intake01_v1/references/accepted_sixth625.json","sha256":"8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06","bytes":11741}},"limits":{"address_space_bytes":8589934592,"cpu_affinity_count":1,"cpu_seconds":1200,"wall_seconds":1260,"intake_wall_seconds":3600}}
PLAN_KEYS = set(PLAN_STATIC) | {"runner"}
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
    for path in (controls, repo, root):
        need(path == path.resolve() and not path.is_symlink() and path.is_dir(), "Aliased or missing root")
    for x, y in ((root, controls), (root, repo)):
        need(not x.is_relative_to(y) and not y.is_relative_to(x), "Overlapping roots")
    need(controls != repo and not controls.is_relative_to(repo), "Source checkout contains controls")
    if repo.is_relative_to(controls):
        need(repo == controls / "e8-fifth-after-sixth625-intake01-source", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256), "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and all(p[k] == v for k, v in PLAN_STATIC.items()),
         "Exact original/native-parent/append plan binding changed")
    need(p["runner"]["path"] == CONTROL_PREFIX + "/hosted_prefix_intake.py" and
         pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    for binding in HELPERS.values():
        pinned(controls, binding)
    result_contract(controls, p)
    fifth, parent = (read_json(pinned(controls, APPROVALS[k])) for k in ("fifth", "parent"))
    need(fifth["status"] == "ACCEPTED_STRICT_NATIVE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT" and
         fifth["module"] == ACCEPTED_TARGET_ORDER[0] and
         fifth["input"]["map"]["sha256"] == PARENT["modules_sha256"] and
         fifth["input"]["plan"]["sha256"] == PARENT["source_plan_sha256"] and
         fifth["input"]["receipt"]["sha256"] == PARENT["intake_receipt_sha256"] and
         [r["name"] for r in fifth["public_types"]] == APPEND_PROFILE["fifth"]["expected_complete_record"]["endpoints"],
         "Admitted Fifth must retain its original Carry624 context and two endpoints")
    need(parent["actual_input"]["pairs"] == 625 and
         parent["actual_input"]["map"]["sha256"] == OUTPUT_PARENT["modules_sha256"] and
         parent["actual_input"]["receipt"]["sha256"] == OUTPUT_PARENT["intake_receipt_sha256"] and
         parent["actual_input"]["plan"]["sha256"] == OUTPUT_PARENT["source_plan_sha256"] and
         parent["parent"]["all624_complete_records_unchanged"] is True,
         "The single output parent must be exact admitted Sixth625")
    for item in ARTIFACTS.values():
        pinned(controls, item["parts_manifest"])
    pinned(controls, SOURCE_BINDING["bundle"]); pinned(controls, ORIGINAL_INTAKE["plan"])
    pinned(controls, ACTUAL_PARENT_PLAN)
    for binding in (APPEND_CONTROL["controller"], APPEND_CONTROL["plan"], APPEND_CONTROL["profile"]):
        pinned(controls, binding)
    output_plan = read_json(pinned(controls, APPEND_CONTROL["plan"]))
    need(output_plan["intake_sha256"] == APPEND_CONTROL["controller"]["sha256"] and
         output_plan["common_parent"] == OUTPUT_PARENT and
         output_plan["cohorts"][0]["original_native_input"] == PARENT,
         "Append plan must distinguish output625 and original native624")
    for key in ("composition_profile", "required_evidence", "fifth_acceptance", "parent_acceptance", "validation_plan"):
        pinned(controls, output_plan[key])
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH,
         "Wrong original workflow repository or branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only original attempt is permitted")
    run = os.environ.get("GITHUB_RUN_ID", "")
    need(re.fullmatch(r"[1-9][0-9]{0,19}", run), "Invalid actual run ID")
    context = {"repository": REPO, "branch": BRANCH, "workflow_path": WORKFLOW,
        "workflow_source_commit": digest(os.environ.get("GITHUB_SHA", ""), 40), "run_id": run, "run_attempt": "1"}
    evidence = root / "evidence"
    need(evidence.is_dir() and evidence == evidence.resolve(), "Missing owned evidence root")
    preflight = read_json(regular(root, "evidence/JOB_STARTED.json"))
    need(preflight["status"] == "STARTED" and preflight["wrapper_plan_sha256"] == a.plan_sha256 and
         all(preflight["context"].get(k) == v for k, v in context.items()), "Preflight binding differs")
    identity = {"context": context, "wrapper_plan_sha256": a.plan_sha256,
                "controls": str(controls), "source_repo": str(repo), "work_root": str(root)}
    if a.phase == "restore":
        for name in ("inputs", "accepted625", "validated_fifth", "prefix_intake", "packed"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity, "Runner context differs")
    return {"controls": controls, "source_repo": repo, "root": root,
            "evidence": evidence, "context": identity, "plan": p, "phase": a.phase}


def result_contract(controls, plan):
    """All input and output bindings are fixed before the first attempt."""
    need(plan["artifacts"] == {**ARTIFACTS, "original_result": RESULT_ARTIFACT}, "Artifact identities changed")
    result = plan["artifacts"]["original_result"]
    pinned(controls, result["outer_manifest"]); pinned(controls, result["directory"])
    archive = result["archive"]
    need(set(archive) == {"bytes", "sha256"} and type(archive["bytes"]) is int and
         0 < archive["bytes"] <= 2 * 1024**3, "Unbound or oversized original result")
    need(result["file"] == ORIGINAL_RESULT_FILE and
         archive == {k: ORIGINAL_RESULT_FILE[k] for k in ("bytes", "sha256")}, "Original result identity changed")
    digest(archive["sha256"]); digest(result["file"]["git_blob"], 40)
    pinned(controls, {k: result["file"][k] for k in ("path", "sha256", "bytes")})
    need(plan["result_intake"] == PLAN_STATIC["result_intake"] and
         plan["append_intake"] == APPEND_CONTROL and plan["expected_result"] == EXPECTED_RESULT and
         plan["validation_result"] == VALIDATION_RESULT, "Original validator or append selection changed")
    pinned(controls, plan["result_intake"]["plan"])
    need(VALIDATION_RESULT["pairs"] == PARENT["pairs"] + 1 == 625 and
         EXPECTED_RESULT["pairs"] == OUTPUT_PARENT["pairs"] + 1 == 626 and
         TARGET_COUNTS["modules"] == 1 and TARGET_COUNTS["new_endpoints"] == 2 and
         EXPECTED_RESULT["original_native_input_pairs"] == 624 and
         EXPECTED_RESULT["native_edge_above625"] is False,
         "Fixed branch/cardinality/provenance contract changed")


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
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 90387},
         "Original Fifth03 batch control/input/profile mismatch")


def intake_plan(c):
    path = pinned(c["controls"], c["plan"]["result_intake"]["plan"])
    plan = read_json(path)
    need(set(plan) == set(RESULT_PLAN_CONTROL) | {"status", "transport_artifact"},
         "Result intake plan keys changed")
    need(all(plan[k] == value for k, value in RESULT_PLAN_CONTROL.items()),
         "Fixed after622 result intake controls/runtime/limits changed")
    need(plan["status"] == "ORIGINAL_FIFTH03_CARRY624_CONTEXT_VALIDATION_ONLY_NOT_RUNTIME_PARENT",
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
    expected = c["plan"]["validation_result"]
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
         "Original passed Fifth03 prefix changed")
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
    """Validate the admitted625 parent without changing Fifth's separate original624 contract."""
    plan = read_json(pinned(c["controls"], ACTUAL_PARENT_PLAN))
    need(plan["intake_sha256"] == CURRENT_RESULT_INTAKE and plan["intake_path"] == PARENT_INTAKE_PATH,
         "Exact Sixth625 recovery selection changed")
    need(sha(regular(accepted, "source_pins.json")) == OUTPUT_PARENT["source_plan_sha256"] and
         read_json(accepted / "source_pins.json") == plan, "Exact Sixth625 plan changed")
    helper_path = pinned(c["controls"], HELPERS["original_validator"])
    spec = importlib.util.spec_from_file_location("unchanged_actual_sixth625", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": CURRENT_RESULT_INTAKE, "input": str(accepted), "context": c["context"]})
    try:
        os.chdir(c["source_repo"])
        with (c["evidence"] / "original-recovered.stdout.log").open("x") as out, \
             (c["evidence"] / "original-recovered.stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            utility = helper.utility(c["source_repo"], plan)
            actual = helper.recovered(accepted, plan, utility)
        need(len(actual["modules"]) == OUTPUT_PARENT["pairs"] and
             sha(actual["receipt_path"]) == OUTPUT_PARENT["intake_receipt_sha256"] and
             sha(accepted / "modules.json") == OUTPUT_PARENT["modules_sha256"],
             "Exact Sixth625 full recovery mismatch")
        need(actual["forest_ancestry"] == actual["receipt"]["ancestry"] == OUTPUT_PARENT_ANCESTRY and
             actual["forest_ancestry"]["serial_native_edges"] == 3 and
             actual["forest_ancestry"]["maximum_effective_ancestry_depth"] == 19 and
             "chain_length" not in actual["receipt"], "Exact Sixth625 inherited forest changed")
        for name, field in (("source_pins.json", "source_plan_sha256"),
                            ("intake_receipt.json", "intake_receipt_sha256"), ("modules.json", "modules_sha256")):
            need(sha(regular(accepted / "parent_intake", name)) == PARENT[field],
                 "Retained original Carry624 subtree changed")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": CURRENT_RESULT_INTAKE, "accepted_parent": OUTPUT_PARENT,
             "original_fifth_native_input": PARENT, "input": str(accepted), "context": c["context"], "proof_actions": 0})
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
    need(not os.path.lexists(delta), "Preserve previous Sixth625 reconstruction")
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
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", str(OUTPUT_PARENT["pairs"]),
        "--source-plan-sha256", OUTPUT_PARENT["source_plan_sha256"],
        "--intake-receipt-sha256", OUTPUT_PARENT["intake_receipt_sha256"],
        "--modules-sha256", OUTPUT_PARENT["modules_sha256"], "--output", str(c["root"] / "accepted625")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted625/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == OUTPUT_PARENT and rec["producer_sha256"] == INPUT_TRANSPORT, "Original delta restore failed")
    original_recovered(c, c["root"] / "accepted625/intake")
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_SIXTH625_RESTORED", "accepted_parent": OUTPUT_PARENT,
            "original_sixth625_recovered_invoked": True, "original_receipts_rewritten": False}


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
    rec = read_json(out / "intake_receipt.json")
    modules = read_json(out / "modules.json")
    plan = read_json(pinned(c["controls"], APPEND_CONTROL["plan"]))
    need(rec["schema"] == "e8-fixed-fifth-on-sixth626-receipt-v1" and rec["status"] == INTAKE_STATUS and
         rec["pairs"] == len(modules) == 626 and rec["accepted_target_count"] == 1 and
         rec["reused_existing_pair_count"] == 625 and rec["new_mathematical_results_in_this_intake"] == 0,
         "The fixed single-parent append did not pass")
    need(rec["compilers_invoked"] == rec["checkers_invoked"] == rec["graph_queries_invoked"] == 0,
         "Unexpected proof/query activity")
    need(rec["source_plan_sha256"] == sha(out / "source_pins.json") == APPEND_CONTROL["plan"]["sha256"] and
         read_json(out / "source_pins.json") == plan and rec["modules_sha256"] == sha(out / "modules.json") and
         rec["base_forest_intake"] == OUTPUT_PARENT and rec["original_fifth_native_input"] == PARENT,
         "Current recovery or original native-context binding changed")
    parent = read_json(c["root"] / "accepted625/intake/modules.json")
    name = ACCEPTED_TARGET_ORDER[0]
    need(len(parent) == 625 and name not in parent and set(modules) == set(parent) | {name} and
         all(modules[n] == record for n, record in parent.items()),
         "Output must preserve every625 complete parent record")
    need(modules[name] == APPEND_PROFILE["fifth"]["expected_complete_record"] and
         len(modules[name]["endpoints"]) == 2, "Admitted Fifth record changed")
    need(rec["only_appended_module"] == name and rec["native_edge_above625"] is False and
         rec["unchanged_original_validator_sha256"] == CURRENT_RESULT_INTAKE,
         "Original proof was rebased or original validator changed")
    ancestry = rec["ancestry"]
    need("master" not in rec and "chain_length" not in rec and
         ancestry["kind"] == "FIXED_FIFTH_FROM_CARRY624_APPENDED_TO_ACTUAL_SIXTH625" and
         ancestry["single_output_parent"] == OUTPUT_PARENT and ancestry["original_fifth_native_input"] == PARENT and
         ancestry["parent_ancestry"] == OUTPUT_PARENT_ANCESTRY and
         ancestry["composition_layers"] == 1 and ancestry["maximum_effective_ancestry_depth"] == 20 and
         ancestry["native_edge_above625"] is False, "Fixed composition ancestry changed")
    root = out / "provenance/cohorts/fifth/proof_basis"
    need(sha(regular(root, "execution.json")) == APPEND_PROFILE["fifth"]["master"]["sha256"] and
         sha(regular(root, "source_pins.json")) == SOURCE_PLAN_SHA and
         sha(regular(root, "target-0.json")) == APPEND_PROFILE["fifth"]["target_receipt"]["sha256"],
         "Original Fifth master/plan/target receipts changed")
    return {"pairs": 626, "source_plan_sha256": APPEND_CONTROL["plan"]["sha256"],
            "intake_receipt_sha256": sha(out / "intake_receipt.json"), "modules_sha256": sha(out / "modules.json")}


def intake(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_SIXTH625_RESTORED")
    check_source(c, "intake-source")
    archive = result_archive(c)
    path, plan = intake_plan(c)
    validation = c["root"] / "validated_fifth"
    out = c["root"] / "prefix_intake"
    need(not os.path.lexists(validation) and not os.path.lexists(out), "Preserve every earlier validation/append attempt")
    command(c, "original-carry624-fifth-validation",
        [sys.executable, str(pinned(c["controls"], HELPERS["original_validator"])),
         "--artifact", str(archive), "--pins", str(path), "--pins-sha256", c["plan"]["result_intake"]["plan"]["sha256"],
         "--parent-intake", str(c["root"] / "accepted625/intake/parent_intake"), "--out", str(validation)],
        c["source_repo"], LIMITS["intake_wall_seconds"])
    need(read_json(validation / "intake_receipt.json")["status"] ==
         "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION",
         "Original Fifth validation did not pass")
    command(c, "fixed-fifth-on-sixth625-append",
        [sys.executable, str(pinned(c["controls"], APPEND_CONTROL["controller"])),
         "--pins", str(pinned(c["controls"], APPEND_CONTROL["plan"])),
         "--pins-sha256", APPEND_CONTROL["plan"]["sha256"],
         "--parent-intake", str(c["root"] / "accepted625/intake"),
         "--child-intake", "fifth=" + str(validation),
         "--references-root", str(c["controls"]), "--out", str(out)],
        c["source_repo"], LIMITS["intake_wall_seconds"])
    bindings = actual_intake(c)
    exact_archive(archive, c["plan"]["artifacts"]["original_result"]["archive"])
    check_source(c, "intake-final")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", bindings)
    return {"status": "FIXED_FIFTH_ON_SIXTH625_APPEND_PASS", "actual_intake": bindings,
            "accepted_target_count": 1, "original_fifth_native_input": PARENT,
            "original_master_status": "passed", "new_mathematical_results_in_this_intake": 0}


def pack(c):
    prior = prior_phase(c, "intake", "FIXED_FIFTH_ON_SIXTH625_APPEND_PASS")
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




