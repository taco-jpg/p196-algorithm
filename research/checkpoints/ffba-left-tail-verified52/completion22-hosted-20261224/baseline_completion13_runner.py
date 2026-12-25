#!/usr/bin/env python3
"""Reuse exact284; check thirteen pending sources and24 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted284-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "715c64a9ac6c1fb75447ff5e8ca42efa2f1028b3a5a012b967ea2d9ad2a43e3c"
INTAKE_REVIEW_SHA = "409a31f07414120c0a0f1c5b6e5d6d5b4874620ea02c1e9b0207062b8b41589a"
SOURCE_REVIEW_SHA = "1da87ad2bc09155dff602a84e3316caa8eb19873bbd7d7c272a53df718c3254b"
MANIFEST_SHA = "ad19f11d4014836600d545732525ae564214579ef2d93806290e6977556afc82"
REGISTRY_SHA = "e1ed777caf510be300f73c4d45c582dd580d53314b4f646986a58196dd886caf"
SOURCE_TREE_BINDING_SHA = "ef1877ff44b09e665a1099cd41aefc6cd4048da3603bc93ba4e03c26aa40b29c"
SOURCE_COMMIT = "20f25deb45fad32c06d4fe9391ac1e329e55c10e"
SOURCE_TREE = "c1bcb3aeaf794daee74e0b5149654aaa1f4fca19"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion13-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 284,13,24
ACCEPTED_CONTEXT = json.loads("{\"accepted284_core_sha256\":\"127a57a447e38dfe51aaec10e84a95d04e87ee7f5a56971742b3e72701187417\",\"accepted_core_path\":\"accepted284_core.json\",\"previous_accepted_count\":278,\"accepted278_core_sha256\":\"5dc2cfc0c18d81afe8786cf9e05f586f31aa67061f9e600b054451c33899f246\",\"prior_accepted278_lineage\":{\"accepted278_core_sha256\":\"5dc2cfc0c18d81afe8786cf9e05f586f31aa67061f9e600b054451c33899f246\",\"accepted_core_path\":\"accepted278_core.json\",\"previous_accepted_count\":270,\"accepted270_core_sha256\":\"d1559374bf2c7ba33851ef100a13a1eb7dce2626d50b5715175216c89543ebcf\",\"original_accepted270_lineage\":{\"original_accepted_count\":255,\"original_accepted255_core_sha256\":\"e23d0ddfa22939f76b47dfca3192bc2d0e9e733742abe20bf0236311d2308606\",\"accepted270_core_sha256\":\"d1559374bf2c7ba33851ef100a13a1eb7dce2626d50b5715175216c89543ebcf\",\"accepted_core_path\":\"accepted270_core.json\",\"whole_prior_gates_passed\":false,\"reused_new_successes\":15,\"reused_new_endpoint_audits\":34,\"cohorts\":[{\"label\":\"completion16\",\"run\":51649747803,\"job\":159652486107,\"artifact\":{\"bytes\":118186420,\"id\":17793178484,\"sha256\":\"5edefd8a41d0f6b20dfa53614a43c4774304f3bf2983fff4606d59faa8e91e70\"},\"passed\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthTwoOpening\",\"P196.UniformCapLeftTailDynamics.RootEightFifthTwoIntersection\",\"P196.UniformCapLeftTailDynamics.RootEightFifthTwoSixthExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightFifthSixHighZeroArithmetic\",\"P196.UniformCapLeftTailDynamics.RootEightFifthSixHighZeroOpening\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourArithmetic\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourEarly\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourMiddle\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourLate\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFour\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveWitness\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixPrecedingWitnesses\"],\"passed_endpoints\":30,\"failed\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFifthDomain\"],\"blocked\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThreeTwelveFifthDomain\"],\"gate_sha256\":\"bba55aa2fd79a6ed3752f3c046c88842bc26899b970496f821078e89eb3d6dd0\"},{\"label\":\"coupling3\",\"run\":51651540049,\"job\":159658538970,\"artifact\":{\"bytes\":114588559,\"id\":17795185617,\"sha256\":\"e77a75edb6be91df145679017af783c6057b13a816c347a63f832075032993ee\"},\"passed\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthFourSixthDomain\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges\"],\"passed_endpoints\":4,\"failed\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling\"],\"blocked\":[],\"gate_sha256\":\"56d424d7d7e8fb265369832fe65e70d12e686ce67049d05ce5a1619889b32af4\"}],\"object_intake_review\":\"Separate parent-owned accepted270 adapter; this packet neither copies nor runs an accepted object.\"},\"completion12\":{\"run\":51655579941,\"job\":159671996133,\"artifact_id\":17797076364,\"artifact_sha256\":\"9d43a496e471ee9a240041f3de2cad7d26856b31b002782e00ce4c28e66e049b\",\"artifact_bytes\":126447082,\"source_commit\":\"fe39bd10cd80d475190c0f8b5090a8ec4c1913a3\",\"original_gate_sha256\":\"7a31ff2eccb79ddebcc73e748e33d97f1e2433275cebd479b4997ebbc8ebf32d\",\"individual_passes\":8,\"individual_endpoint_audits\":17,\"failed_modules\":[{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThreeTwelveFifthDomain\",\"receipt_member\":\"lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThreeTwelveFifthDomain/20261224T194703933188Z/receipt.json\",\"receipt_sha256\":\"a1549c97d4e77707531f3a1622909aa03a1f40bd9ee8679f539892a6d66db715\",\"steps\":[{\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-o\",\"/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseThreeTwelveFifthDomain.olean\",\"/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseThreeTwelveFifthDomain.lean\"],\"exit_code\":1,\"log\":\"/home/runner/work/_temp/p196_exact270_completion12/lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThreeTwelveFifthDomain/20261224T194703933188Z/compile.log\",\"log_sha256\":\"35a0a874d409346a2532968a2b9c3f1023731f8c8056a24a131478f9629e1508\",\"maxrss_kib\":495720,\"name\":\"compile\",\"seconds\":0.41780004299999973}]},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling\",\"receipt_member\":\"lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixCoupling/20261224T194712633938Z/receipt.json\",\"receipt_sha256\":\"59ddb898e9d84d3f1b4690130b7e4459b273579c8f8ff304aff7aa3c21d73735\",\"steps\":[{\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-o\",\"/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixCoupling.olean\",\"/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixCoupling.lean\"],\"exit_code\":1,\"log\":\"/home/runner/work/_temp/p196_exact270_completion12/lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixCoupling/20261224T194712633938Z/compile.log\",\"log_sha256\":\"25632cab905bfc5301bf114612d3cd8694b8096f719f2bf83deef4c2ff4daf04\",\"maxrss_kib\":578632,\"name\":\"compile\",\"seconds\":0.7182408279999919}]},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventhEdges\",\"receipt_member\":\"lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixSeventhEdges/20261224T194713586837Z/receipt.json\",\"receipt_sha256\":\"c359816d1d0a7451ec7b86e1862e47da122630d9008e29a95ffcb540165028d9\",\"steps\":[{\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-o\",\"/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.olean\",\"/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.lean\"],\"exit_code\":1,\"log\":\"/home/runner/work/_temp/p196_exact270_completion12/lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixSeventhEdges/20261224T194713586837Z/compile.log\",\"log_sha256\":\"11c3f2432d620b88f7a1bd232201a5deaf1db13aa550289d4739be6d841dba24\",\"maxrss_kib\":578632,\"name\":\"compile\",\"seconds\":0.5179746190000003}]}],\"blocked_modules\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh\"],\"whole_original_gate_passed\":false},\"accepted8_increment_sha256\":\"34c0516a4e329220ba35b90e6e36cca4b2261d15301f354bfe915d1be4a768f5\",\"object_intake_review\":\"Separate parent/environment-owned accepted278 adapter. This source packet neither installs nor runs any accepted object.\"},\"completion10\":{\"run\":51660501871,\"job\":159688278282,\"source_commit\":\"1e2e2dc7ea86f2c8f0063aa0396035c25b6b7e61\",\"artifact_id\":17798558060,\"artifact_sha256\":\"5e7e308ca0a613b94d9f22b6da7f5ad5b96ce3fab304d276aa014733d7b5303f\",\"artifact_bytes\":129939336,\"original_gate_sha256\":\"59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d\",\"terminal_evidence_commit\":\"14ba7f9efb1dabf82a790ad13c6cec7ae47f4b88\",\"individual_passes\":6,\"individual_endpoint_audits\":10,\"failed_modules\":[{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventhEdges\",\"receipt_member\":\"lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixSeventhEdges/20261224T202056020464Z/receipt.json\",\"receipt_sha256\":\"5c1dcb322a72833a7b79ec901dc5cde9e563e68b3680d10b7510b02efb5a95a0\",\"steps\":[{\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-o\",\"/home/runner/work/_temp/p196_exact278_completion10/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.olean\",\"/home/runner/work/_temp/p196_exact278_completion10/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.lean\"],\"exit_code\":1,\"log\":\"/home/runner/work/_temp/p196_exact278_completion10/lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixSeventhEdges/20261224T202056020464Z/compile.log\",\"log_sha256\":\"12eaa2f90d389374d46fd28d9075baeeaae79c7ce6a1bb33305800e0b88632d3\",\"maxrss_kib\":492096,\"name\":\"compile\",\"seconds\":0.5170537120000063}]},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefix\",\"receipt_member\":\"lean/verification/P196_UniformCapLeftTailDynamics_RootEightFifthOneLowPrefix/20261224T202101415629Z/receipt.json\",\"receipt_sha256\":\"1a6e581f8af20e50caa001c19aea206072428aebb40d88fc809e84d909a3aedb\",\"steps\":[{\"command\":[\"/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean\",\"-j1\",\"-o\",\"/home/runner/work/_temp/p196_exact278_completion10/lean/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefix.olean\",\"/home/runner/work/_temp/p196_exact278_completion10/lean/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefix.lean\"],\"exit_code\":1,\"log\":\"/home/runner/work/_temp/p196_exact278_completion10/lean/verification/P196_UniformCapLeftTailDynamics_RootEightFifthOneLowPrefix/20261224T202101415629Z/compile.log\",\"log_sha256\":\"05463472e6017148e9455d5b0dde3d02d93bdc553048912d4fb0fa3b1b64936e\",\"maxrss_kib\":499412,\"name\":\"compile\",\"seconds\":0.7177752879999986}]}],\"blocked_modules\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefix\"],\"whole_original_gate_passed\":false},\"original_bindings_path\":\"completion10_original_bindings.json\",\"original_bindings_sha256\":\"603e472caee61f82d27a570aa93901473cf31f9db664b0ef629e54262b5816e7\",\"object_intake_review\":\"Separate parent/environment-owned accepted284 adapter. This source packet neither installs nor runs an accepted object.\"}")
TARGET_SCOPE = json.loads("{\"repaired_failed\":2,\"previously_blocked_unchanged\":2,\"new_fifth_one_closing_seventh\":1,\"new_fifth_six_double_high\":2,\"new_fifth_six_double_high_eighth\":1,\"new_fifth_six_relay\":3,\"later_low_arm_drafts_excluded\":true,\"source_selection_frozen\":true,\"accepted_proof_compilations\":0,\"accepted_proof_replays\":0,\"queries\":0,\"p196_decided\":false,\"new_fifth_six_double_high_obstruction\":2,\"preventive_eighth_overlay_in_existing_module\":1,\"original_completion11_frozen_unchanged\":true,\"new_factor_and_obstruction_precede_relay\":true}")
REVIEWED_TARGET_ROWS = json.loads("[{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventhEdges\",\"source_sha256\":\"9feb443059e27fde6c1fe9405cf7f9e5d97590cf8d2bfc421222187449259579\",\"source_utf8_bytes\":7501,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.lean\",\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\"],\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixCoupling.phase226_two_inward_operands\"],\"provenance\":{\"scope\":\"repaired_failed\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_source_sha256\":\"b2ba95bb3c9ae9ecc4bc3cbdd8eb15659f2904d89bcf7db9813c1917d3699dbe\",\"original_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d\",\"original_receipt_sha256\":\"5c1dcb322a72833a7b79ec901dc5cde9e563e68b3680d10b7510b02efb5a95a0\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefix\",\"source_sha256\":\"317d150548e930605e5943d4fff76d4edca8d7fa3db0ce21322bd1e5f0b21fba\",\"source_utf8_bytes\":6214,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefix.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefix.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixEdges\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOneSeventh\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_prefix\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_prefix\"],\"provenance\":{\"scope\":\"repaired_failed\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_source_sha256\":\"72c251293ab522960aae2bd32911659d36eb24c8cfaed6e91ac8c4b4e25c9b98\",\"original_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d\",\"original_receipt_sha256\":\"1a6e581f8af20e50caa001c19aea206072428aebb40d88fc809e84d909a3aedb\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh\",\"source_sha256\":\"4e9ef1146f428750f8b30ff873225fd1aa3fe07ddaeb480612ed8ed5b2a74391\",\"source_utf8_bytes\":13635,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventh.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventh.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventhEdges\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_seventh\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_seventh\"],\"provenance\":{\"scope\":\"unchanged_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_source_sha256\":\"4e9ef1146f428750f8b30ff873225fd1aa3fe07ddaeb480612ed8ed5b2a74391\",\"original_status\":\"BLOCKED_NOT_ATTEMPTED\",\"original_gate_sha256\":\"59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefix\",\"source_sha256\":\"1d2ed89a2428ddbdbb5da972b5be125710951e425139d9e6d61a2b7beb5c99b0\",\"source_utf8_bytes\":7808,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixNextPrefix.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixNextPrefix.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefixEdges\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_next_prefix\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_next_prefix\"],\"provenance\":{\"scope\":\"unchanged_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_source_sha256\":\"1d2ed89a2428ddbdbb5da972b5be125710951e425139d9e6d61a2b7beb5c99b0\",\"original_status\":\"BLOCKED_NOT_ATTEMPTED\",\"original_gate_sha256\":\"59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneClosingSeventh\",\"source_sha256\":\"4649b574cc042cf2ed5b5221a5b233751fd438b50181b178d32f1130d9bc64f4\",\"source_utf8_bytes\":3771,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneClosingSeventh.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneClosingSeventh.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingOnePrefix\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOneSeventh\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_closing_seventh\"],\"provenance\":{\"scope\":\"new_fifth_one_closing_seventh\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEdges\",\"source_sha256\":\"5215088b6892018a414ec419e50036836b151be7a5ac3b864c508b7f3a1b91ad\",\"source_utf8_bytes\":8434,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighEdges.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighEdges.lean\",\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\"],\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixDoubleHigh.phase2_nine_nine_prefix\",\"UniformCapLeftTailDynamics.ClosingSixDoubleHigh.phase3_zero_four_prefix\",\"UniformCapLeftTailDynamics.ClosingSixDoubleHigh.phase4_zero_nine_prefix\"],\"provenance\":{\"scope\":\"new_fifth_six_double_high\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh\",\"source_sha256\":\"29f7dedb8c07c027ab935b8b16b9aa1fdc5b8f7dfb4b2d195058084095072311\",\"source_utf8_bytes\":14207,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHigh.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHigh.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEdges\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixObstruction\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_double_high\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_double_high\"],\"provenance\":{\"scope\":\"new_fifth_six_double_high\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighFactor\",\"source_sha256\":\"877170f3f3c9d23ea64cce0429af4069e21bd5287455f2cf860ecad04856e99d\",\"source_utf8_bytes\":1724,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighFactor.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighFactor.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges\",\"P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts\"],\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixDoubleHigh.opening_nine_six_factor\"],\"provenance\":{\"scope\":\"new_fifth_six_double_high_obstruction\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"72fcd8daaceaed70676bb5f099238e7d3d804dae\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"source_sha256\":\"1648c6f1b216bdb66e2affb6df26a544b48a1f7b5223582d503b23e55e47f5b4\",\"source_utf8_bytes\":15845,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighEighth.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighEighth.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_double_high_root\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_double_high_root\"],\"provenance\":{\"scope\":\"new_fifth_six_double_high_eighth\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"preventive_delta\":{\"predecessor_source_sha256\":\"1ad05c16657fc45bffbabbfb056a29e998accbde0a5a20d560453a368c439c32\",\"own_failure\":\"NONE\",\"basis\":\"Actual sibling LowPrefix suffix-normalization failure\",\"review_sha256\":\"9fd6402c007c595ec257b28f8b935d0be7c1a990284e40ce7a5cc3578c9ed84d\",\"historical_packet_commit\":\"4c3f6912d01cf287e37e17ddc6876d1f0fa93771\"}}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighObstruction\",\"source_sha256\":\"d3d1c16806855c19e7148a7769fc967f97fdb8bd4bbd60b83ac21371fa1c1f5b\",\"source_utf8_bytes\":6516,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighObstruction.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighObstruction.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighFactor\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_next_inlet_zero\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_next_inlet_zero\"],\"provenance\":{\"scope\":\"new_fifth_six_double_high_obstruction\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"72fcd8daaceaed70676bb5f099238e7d3d804dae\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixRelayEdges\",\"source_sha256\":\"d7cbfbc96ae7f27ae5e64214ff21dcef2be5eb283de6d5b1e39f5120c55718a8\",\"source_utf8_bytes\":9006,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixRelayEdges.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixRelayEdges.lean\",\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\"],\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixRelay.phase5_nine_fourteen_prefix\",\"UniformCapLeftTailDynamics.ClosingSixRelay.phase6_zero_ten_prefix\",\"UniformCapLeftTailDynamics.ClosingSixRelay.phase7_one_three_prefix\"],\"provenance\":{\"scope\":\"new_fifth_six_relay\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixRelayHeads\",\"source_sha256\":\"d32db823a399564c6b3682523b3a58323314600c99194ab770f09e52bc0e09de\",\"source_utf8_bytes\":3533,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixRelayHeads.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixRelayHeads.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixRelayEdges\",\"P196.UniformCapLeftTailDynamics.RootEightClosingOneArithmetic\"],\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixRelay.relay_aligned_head\"],\"provenance\":{\"scope\":\"new_fifth_six_relay\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"}},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighRelay\",\"source_sha256\":\"4640620e3adf276e07ff2e238e9189b0e66881295e05f101dc8e9398e507a235\",\"source_utf8_bytes\":5926,\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighRelay.lean.txt\",\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighRelay.lean\",\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixRelayHeads\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_double_high_relay\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_double_high_relay\"],\"provenance\":{\"scope\":\"new_fifth_six_relay\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"}}]")

def load_intake():
    path = INTAKE_DIR/"intake_reuse284.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed284 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion13_intake",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

intake_adapter = load_intake()
helpers = intake_adapter.helpers
original = helpers.original
sha,digest,require,pinned = helpers.sha,helpers.digest,helpers.require,helpers.pinned
put,atomic_json,timestamp = helpers.put,helpers.atomic_json,helpers.timestamp
load_python,validate_imports = helpers.load_python,helpers.validate_imports
check_sources,check_objects = helpers.check_sources,helpers.check_objects
run_process,parse_axioms,ALLOWED_AXIOMS = helpers.run_process,helpers.parse_axioms,helpers.ALLOWED_AXIOMS
BUILD_SHA,PARSER_SHA = helpers.BUILD_SHA,helpers.PARSER_SHA
LEAN_SHA,CHECKER_SHA,LIMITS = helpers.LEAN_SHA,helpers.CHECKER_SHA,helpers.LIMITS
PRIOR_GATE_SHA = intake_adapter.GATE_SHA
retain_builder_record,quarantine_target = helpers.retain_builder_record,helpers.quarantine_target

def reviews():
    s = json.loads(pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA))
    r = json.loads(pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA))
    require(s["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and s["manifest_sha256"] == MANIFEST_SHA and s["registry_sha256"] == REGISTRY_SHA
            and s["accepted284_core_sha256"] == intake_adapter.CORE284_SHA
            and s["scope"]["accepted_pairs"] == ACCEPTED_COUNT
            and s["scope"]["new_modules"] == NEW_MODULES
            and s["scope"]["new_endpoint_audits"] == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_CODE_AND_ORIGINAL_RECEIPT_BINDING_ONLY"
            and r["adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["core284_sha256"] == intake_adapter.CORE284_SHA
            and r["original_gate_sha256"] == PRIOR_GATE_SHA
            and r["cohort_binding_sha256"] == intake_adapter.CONFIG_SHA
            and r["original_bindings_sha256"] == "603e472caee61f82d27a570aa93901473cf31f9db664b0ef629e54262b5816e7",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL72_EXACT_REMOTE_READBACKS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["sole_parent"] == "72b9f05e6fd945cf2fab545f0a97a45ce9d651eb"
            and b["base_tree"] == "40448b0948e8b4c6fa6c1140f1c03165a640a079"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted284_core_sha256"] == intake_adapter.CORE284_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and b["new_registry_roots"] == 4 and b["accepted_direct_dependencies"] == 11
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 72
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 621624
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 72
            and all(f["exact"] is True for f in b["actual_tree_file_readbacks"])
            and b["commit_parent_and_tree_fetched_exactly"] is True
            and b["branch_or_ref_updated"] is False
            and all(b[key] == 0 for key in ["accepted_modules_selected","compiler_calls",
                "official_checker_calls","numeric_or_cap_queries","object_files_written"])
            and b["all_new_proof_checks"] == "PENDING"
            and b["p196_decided"] is False,"Immutable source tree binding differs")
    return s,r

def target_rows(target,registry,accepted):
    review,_ = reviews()
    require(target["schema"] == "p196-source-only-completion13-v1"
            and target["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and target["accepted_count"] == ACCEPTED_COUNT
            and target["new_module_count"] == len(target["targets"]) == NEW_MODULES
            and target["endpoint_audit_count"] == NEW_ENDPOINTS
            and target["total_module_count"] == ACCEPTED_COUNT+NEW_MODULES,"Cohort scope differs")
    require(target["accepted_context"] == ACCEPTED_CONTEXT,"Original acceptance lineage differs")
    require(target["scope"] == TARGET_SCOPE,"Mathematical boundary differs")
    by_name = {r["module"]:r for r in accepted}
    require(len(accepted) == len(by_name) == ACCEPTED_COUNT,"Accepted count differs")
    direct = target["accepted_direct_dependencies"]
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 11,
            "Reviewed direct boundary differs")
    for row in direct:
        require(row["module"] in by_name and all(row[k] == by_name[row["module"]][k]
            for k in ["module","source_sha256","object_sha256","imports"]),
            "Accepted dependency tuple differs")
    names = set(by_name)
    rows,endpoints = copy.deepcopy(target["targets"]),[]
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in names
                and row["target_source_path"] == name.replace(".","/")+".lean"
                and row["source_path"] == "source_text/"+row["target_source_path"]+".txt",
                "New target path/name differs")
        require(all(not d.startswith("P196.") or d in names for d in row["imports"]),
                "New source dependency order differs")
        require(row["endpoints"] and all(original.MODULE_RE.fullmatch(e)
                for e in row["endpoints"]),"Invalid registered endpoint")
        names.add(name)
        endpoints.extend(row["endpoints"])
    reviewed_projection = [dict({k:r[k] for k in ["module","source_sha256",
        "source_utf8_bytes","imports","endpoints"]},scope=r["provenance"]["scope"]) for r in rows]
    require(rows == REVIEWED_TARGET_ROWS and reviewed_projection == review["source_bindings"],
            "Reviewed sources or full frozen provenance differ")
    needed = {d for row in rows for d in row["imports"] if d in by_name}
    require(needed == {r["module"] for r in direct},"Direct dependency set differs")
    require(set(registry) == {"Completion13"},"Unexpected registry group")
    entry = registry["Completion13"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact24 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact284-completion13-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core284_sha256":intake_adapter.CORE284_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion10_original_bindings_sha256":"603e472caee61f82d27a570aa93901473cf31f9db664b0ef629e54262b5816e7",
        "prior_artifact_id":intake_adapter.ARTIFACT_ID,"prior_artifact_sha256":intake_adapter.ARTIFACT_SHA,
        "target_manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "source_interface_review_sha256":SOURCE_REVIEW_SHA,"intake_review_sha256":INTAKE_REVIEW_SHA,
        "source_tree_binding_sha256":SOURCE_TREE_BINDING_SHA,
        "source_commit":SOURCE_COMMIT,"source_tree":SOURCE_TREE,
        "trusted_build_sha256":BUILD_SHA,"accepted_to_restore":[],
        "accepted_source_compilations":0,"accepted_object_replays":0,"limits":LIMITS,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS}

def prepare(args):
    work,package = Path(args.work).resolve(),Path(args.target_package).resolve()
    for frozen in [HERE,INTAKE_DIR,package]:
        require(work != frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    target_raw = pinned(package/"manifest.json",MANIFEST_SHA)
    registry_raw = pinned(package/"registry.json",REGISTRY_SHA)
    target,registry = json.loads(target_raw),json.loads(registry_raw)
    reviews()
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA,"Pinned tools differ")
    intake_adapter.prepare(SimpleNamespace(artifact=args.prior_artifact,work=str(work)))
    put(work/"reuse_prepare_status.json",(work/"prepare_status.json").read_bytes())
    intake_sha = sha(work/"intake.json")
    accepted = intake_adapter.read_intake(work,intake_sha)
    rows = target_rows(target,registry,accepted)
    root = work/"lean"
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion13_parser")
    for row in rows:
        raw = pinned(original.safe_path(package,row["source_path"]),row["source_sha256"])
        require(len(raw) == row["source_utf8_bytes"],"New source byte count differs")
        validate_imports(parser,raw,row["imports"],new=True)
        put(root/row["target_source_path"],raw)
    for name,raw in [("target_manifest.json",target_raw),("registry.json",registry_raw),
            ("source_interface_review.json",pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA)),
            ("intake_independent_review.json",pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA)),
            ("source_tree_binding.json",pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))]:
        put(work/"evidence"/name,raw)
    plan = dict(plan_binding(work),created_utc=timestamp(),intake_receipt_sha256=intake_sha,
        accepted=accepted,new_targets=rows,
        tools={"lean":str(lean),"lean_sha256":LEAN_SHA,"checker":str(checker),"checker_sha256":CHECKER_SHA})
    atomic_json(work/"plan.json",plan)
    check_sources(root,plan)
    check_objects(root,{r["module"]:r["object_sha256"] for r in accepted})
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":sha(work/"plan.json"),"intake_receipt_sha256":intake_sha,
        "exact_reused_pairs":ACCEPTED_COUNT,"accepted_to_compile":0,"accepted_replays":0,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work = Path(args.work).resolve()
    plan = json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(all(plan[k] == v for k,v in plan_binding(work).items()),"Plan/control binding differs")
    accepted = intake_adapter.read_intake(work,plan["intake_receipt_sha256"])
    target = json.loads(pinned(work/"evidence/target_manifest.json",MANIFEST_SHA))
    registry = json.loads(pinned(work/"evidence/registry.json",REGISTRY_SHA))
    pinned(work/"evidence/source_interface_review.json",SOURCE_REVIEW_SHA)
    pinned(work/"evidence/intake_independent_review.json",INTAKE_REVIEW_SHA)
    pinned(work/"evidence/source_tree_binding.json",SOURCE_TREE_BINDING_SHA)
    rows = target_rows(target,registry,accepted)
    require(plan["accepted"] == accepted and plan["new_targets"] == rows,"Target plan differs")
    require(plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and sha(plan["tools"]["lean"]) == LEAN_SHA
            and sha(plan["tools"]["checker"]) == CHECKER_SHA,"Proof tools changed")
    builder = load_python(work/"trusted_build.py",BUILD_SHA,"p196_exact_original_builder")
    builder.ROOT = work/"lean"
    builder.LEAN = Path(plan["tools"]["lean"])
    builder.CHECKER = Path(plan["tools"]["checker"])
    builder.ENV = dict(os.environ,LEAN_PATH=str(builder.ROOT),
        LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1")
    return work,plan,builder

def gate_targets(args):
    work,plan,builder = read_plan(args)
    directory = work/"new_target_gate"
    directory.mkdir(exist_ok=False)
    receipt = {"schema":"p196-new-cohort-independent-target-gate/v1","status":"INCOMPLETE",
               "plan_sha256":args.plan_sha256,"started_utc":timestamp(),
               "intake_receipt_sha256":plan["intake_receipt_sha256"],
               "prior_gate_receipt_sha256":PRIOR_GATE_SHA,
               "accepted_dependency_compilations_in_this_gate":0,"accepted_dependency_replays":0,
               "requested_new_modules":[r["module"] for r in plan["new_targets"]],
               "requested_endpoint_audits":NEW_ENDPOINTS,"targets":[],"p196_decided":False}
    atomic_json(directory/"receipt.json",receipt)
    objects = {r["module"]:r["object_sha256"] for r in plan["accepted"]}
    try:
        check_sources(builder.ROOT,plan)
        check_objects(builder.ROOT,objects)
        for row in plan["new_targets"]:
            name = row["module"]
            target = builder.ROOT/(name.replace(".","/")+".olean")
            require(not target.exists(),"New target already has an object; no silent restart")
            record = {"module":name,"source_sha256":row["source_sha256"],
                      "endpoints":row["endpoints"],"status":"INCOMPLETE"}
            receipt["targets"].append(record)
            missing = [d for d in row["imports"] if d.startswith("P196.") and d not in objects]
            if missing:
                record.update({"status":"BLOCKED_MISSING_ACCEPTED_IMPORTS","missing_imports":missing})
                atomic_json(directory/"receipt.json",receipt)
                print(json.dumps({"module":name,"status":record["status"],
                                  "missing_imports":missing}),flush=True)
                continue
            atomic_json(directory/"receipt.json",receipt)
            try:
                builder.build(name)
                built = retain_builder_record(builder,row,record)
                require(built is not None and built["passed"] is True
                        and built["source_unchanged"] is True
                        and built["olean_sha256"] == sha(target)
                        and set(built["axioms"]) == set(row["endpoints"]),
                        "Strict build/replay or registered compile audit differs")
                require([s["name"] for s in built["steps"]] == ["compile","official_kernel_replay"]
                        and all(s["exit_code"] == 0 for s in built["steps"]),
                        "Build/replay steps are incomplete")
                object_sha = sha(target)
                audit_source = directory/(name.replace(".","_")+"_audit.lean")
                audit_source.write_text("import "+name+"\n"+
                    "".join("#print axioms "+endpoint+"\n" for endpoint in row["endpoints"]),
                    encoding="utf-8")
                audit_log = audit_source.with_suffix(".log")
                audit_step = run_process(builder,[str(builder.LEAN),"-j1",str(audit_source)],audit_log)
                observed = parse_axioms(audit_log.read_text(encoding="utf-8"))
                record.update({"object_sha256":object_sha,"imported_endpoint_audit":audit_step,
                               "imported_endpoint_axioms":observed})
                atomic_json(directory/"receipt.json",receipt)
                require(audit_step["exit_code"] == 0 and set(observed) == set(row["endpoints"])
                        and all(set(values) <= ALLOWED_AXIOMS for values in observed.values()),
                        "Imported endpoint axiom audit failed")
                require(sha(target) == object_sha,"New object changed during imported audit")
                check_sources(builder.ROOT,plan)
                check_objects(builder.ROOT,objects)
                target.chmod(0o444)
                objects[name] = object_sha
                record["status"] = "PASSED"
            except (Exception,SystemExit) as exc:
                record.update({"status":"FAILED_NOT_ACCEPTED","error_class":type(exc).__name__,
                               "error":str(exc)[:500]})
                retain_builder_record(builder,row,record)
                quarantine_target(target,directory,name,record)
                require(name not in objects,"Failed object entered the accepted dependency set")
                check_sources(builder.ROOT,plan)
                check_objects(builder.ROOT,objects)
            atomic_json(directory/"receipt.json",receipt)
            print(json.dumps({"module":name,"status":record["status"],
                              "builder_receipt_sha256":record.get("builder_receipt_sha256"),
                              "object_sha256":record.get("object_sha256")}),flush=True)
        check_sources(builder.ROOT,plan)
        check_objects(builder.ROOT,objects)
        passed = [r for r in receipt["targets"] if r["status"] == "PASSED"]
        failed = [r["module"] for r in receipt["targets"] if r["status"] == "FAILED_NOT_ACCEPTED"]
        blocked = [r["module"] for r in receipt["targets"] if r["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS"]
        audits = sum(len(r["imported_endpoint_axioms"]) for r in passed)
        complete = len(receipt["targets"]) == len(passed) == NEW_MODULES and audits == NEW_ENDPOINTS
        receipt.update({"status":"PASSED" if complete else "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
                        "accepted_object_pairs_unchanged":ACCEPTED_COUNT,"new_objects_checked":len(passed),
                        "endpoint_audits_checked":audits,"failed_modules":failed,
                        "blocked_modules":blocked,"finished_utc":timestamp()})
        atomic_json(directory/"receipt.json",receipt)
        print(json.dumps({"status":receipt["status"],"new_targets_passed":len(passed),
                          "endpoint_audits":audits,"failed":failed,"blocked":blocked,
                          "receipt_sha256":sha(directory/"receipt.json")}),flush=True)
    except BaseException as exc:
        receipt.update({"status":"ABORTED_NOT_WHOLE_GATE_ACCEPTED",
                        "error_class":type(exc).__name__,"error":str(exc)[:500]})
        atomic_json(directory/"receipt.json",receipt)
        raise
    if receipt["status"] != "PASSED":
        raise SystemExit(1)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode",required=True)
    p = sub.add_parser("prepare")
    for key in ["prior-artifact","target-package","work","lean","checker"]:
        p.add_argument("--"+key,required=True)
    p = sub.add_parser("targets")
    p.add_argument("--work",required=True)
    p.add_argument("--plan-sha256",required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args)
    else:
        gate_targets(args)

if __name__ == "__main__":
    main()

