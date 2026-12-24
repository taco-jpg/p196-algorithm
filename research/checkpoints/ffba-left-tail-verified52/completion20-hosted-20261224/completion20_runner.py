#!/usr/bin/env python3
"""Reuse exact311; check 19 pending sources and39 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted311-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "7fe7ffd72bb643efb0a72eb1362b8365b611a81fb74000967982f6a3e9e3d7c0"
INTAKE_REVIEW_SHA = "737673fad11d01928db0de810ab5620a97db46e0c27c94bc954e491fe9325cba"
SOURCE_REVIEW_SHA = "37f357435a21e41baea683d4a38f900e115ef7cef8b7d0a1d22b2d9ff826b6b9"
MANIFEST_SHA = "6350854d5c85512a239b88a4f47c34bb77bec0c2bef584ae1a7630d7f7337826"
REGISTRY_SHA = "fd0e345101a54fed064fdb3c7987796499a0b58cf415c1588109695fceed7e39"
SOURCE_TREE_BINDING_SHA = "63f6c62944a62d131652341000197300742b429f7d2698f54fb6d5ae439881d6"
SOURCE_COMMIT = "2f4e128f14167f9cb686d6b14a7143e031fc1653"
SOURCE_TREE = "e2d9c8324ee8d8296aa4d5e2c8f5ad35e9f91703"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion20-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 311,19,39
ACCEPTED_CONTEXT = json.loads("{\"accepted311_core_sha256\":\"1fa83f479fab340dbf528b8ff229efdae3c6cc8a9a34a3f13ac52429ef53394a\",\"all_selected_proof_checks\":\"PENDING\",\"completion19\":{\"new_original_endpoint_audits\":25,\"new_original_passes\":13,\"original_artifact\":17806888762,\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_job\":159748091018,\"original_run\":51678555727,\"previous_accepted_count\":298,\"whole_original_gate_passed\":false},\"native_prepare_calls\":0,\"native_read_intake_calls\":0}")
TARGET_SCOPE = json.loads("{\"accepted13_selected\":0,\"previously_blocked_targets\":3,\"remaining_completion19_targets\":6,\"repaired_actual_failures\":3,\"reviewed_new_sources\":13,\"same_original_returning_family\":true}")
REVIEWED_TARGET_ROWS = json.loads("[{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_carry_cases\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_carry_cases\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowCarryCases\",\"provenance\":{\"original_completion19_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_module_origin\":{\"origin\":{\"commit\":\"028fdcabe9d805799503abf920c29960ee8ed287\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/first-low-carry-cases-source-20261224/RootEightClosingSixFirstLowCarryCases.lean.txt\"},\"original_source_sha256\":\"0374ea046c9293d01287dbf796a8079d1004855e10ef612b6cb9dc797a1f553c\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"same_original_returning_family_consumer\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"432eafcde234d2d123a4999a777f04ae31ede37e\",\"original_source_sha256\":\"0374ea046c9293d01287dbf796a8079d1004855e10ef612b6cb9dc797a1f553c\",\"repair_review_sha256\":\"ab9393bf6bdac6ea9ab4318a11d719147d47ab113454cf9e8cfe7d685a04b56f\",\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowCarryCases.lean.txt\",\"source_sha256\":\"2536541dff134500910c76b95a7a1930108818555b3bb87da945ff8cc6a1ec79\",\"source_utf8_bytes\":5258,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowCarryCases.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseNineOtherArithmetic.late_six_pair\",\"UniformCapLeftTailDynamics.PhaseNineOtherArithmetic.late_nine_pair\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\",\"provenance\":{\"original_completion19_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_module_origin\":{\"origin\":{\"commit\":\"69ff4f1d7915f0f561125d2e700565d26fb1cb4d\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/phase-nine-other-pairs-source-20261224/RootEightPhaseNineOtherArithmetic.lean.txt\"},\"original_source_sha256\":\"a1f61c3aa22db468fdefbf24ba618645b9ebf18e9ad3ef09cbae7c55285e591f\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"new_conditional_arithmetic\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"432eafcde234d2d123a4999a777f04ae31ede37e\",\"original_source_sha256\":\"a1f61c3aa22db468fdefbf24ba618645b9ebf18e9ad3ef09cbae7c55285e591f\",\"repair_review_sha256\":\"e0221dd01495f6fa5f9909ec6a7196c3f455b9b1fa555cbc521936621493a249\",\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherArithmetic.lean.txt\",\"source_sha256\":\"650f55a563ae8f111cd0500c9487bd73d8534df177bef23b7157a7f87921a684\",\"source_utf8_bytes\":5799,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherArithmetic.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_fourteen_nine_rejected\",\"UniformCapLeftTailDynamics.checked_phase5_fourteen_nine_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine\",\"provenance\":{\"original_completion19_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_module_origin\":{\"origin\":{\"commit\":\"647dc6f7105a0911002046f9d6da90f5587c1df5\",\"directory\":\"phase5-fourteen-nine-namespace-20261224\"},\"scope\":\"generic_actual_phase5_fourteen_nine_exclusion\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"432eafcde234d2d123a4999a777f04ae31ede37e\",\"original_source_sha256\":\"e3bf6b446f8a9bf9316f8a34e6f1eb2f661c1c02fbb6c15af5ced5480b970331\",\"repair_review_sha256\":\"1d15d27930decb90dfd5bef16c40eb4c6eb2ef2aa23491263f69d20ea0641d37\",\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveFourteenNine.lean.txt\",\"source_sha256\":\"089cf3989fd6897d51b0812cef20ccaaa5079c0376cdc03bce933413ab00f8aa\",\"source_utf8_bytes\":8429,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveFourteenNine.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFourteenMoving.phase7_eighteen_eleven_prefix\",\"UniformCapLeftTailDynamics.returning_phase7_eighteen_eleven_fifth\"],\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\",\"P196.UniformCapLeftTailDynamics.OpeningSixthProjection\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenMoving\",\"provenance\":{\"origin\":{\"bytes\":3535,\"commit\":\"b9328b87c0c446ed2b24a5f38ecb1e8fde4c7cf0\",\"git_blob_sha\":\"eebc213638802f093447e53a8b7a5b5e917960e1\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-fourteen-moving-source-20261224/RootEightClosingSixFourteenMoving.lean\",\"sha256\":\"99deddc8bb5f8b4fc563e50a211aaf3e37bb9fd11051e880a206d4946d81f249\"},\"original_manifest_sha256\":\"3a6e101c40ddc78a846a368a761406260d9eaaf1bf901143dcefa97d719e5a74\",\"original_registry_sha256\":\"f7bf3b7ccf0082bc64afbd75f9563e8e271c1006ecc35799d17938e5971ebd4b\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenMoving.lean.txt\",\"source_sha256\":\"99deddc8bb5f8b4fc563e50a211aaf3e37bb9fd11051e880a206d4946d81f249\",\"source_utf8_bytes\":3535,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenMoving.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFourteenPrefix.phase5_ten_nine_prefix\",\"UniformCapLeftTailDynamics.ClosingSixFourteenPrefix.phase4_one_fourteen_previous_last\",\"UniformCapLeftTailDynamics.ClosingSixFourteenPrefix.aligned_one_zero_ports_last_nine\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowZero\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenPrefix\",\"provenance\":{\"origin\":{\"bytes\":7791,\"commit\":\"e2aeede273901a1929b2b59a5d818ade15df2355\",\"git_blob_sha\":\"3bf8852658782ebbf3b6d19c163bd212b110df2a\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-fourteen-exclusion-source-20261224/source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenPrefix.lean.txt\",\"sha256\":\"f94cf9aa9ff0df7ef13a10f3a4f20314349b163ea4ae9168b456fa346ff20722\"},\"original_manifest_sha256\":\"bac157f4f98aaef5bee05a4795a5206e475fb99cb16ff63f30e4f8c7ad42886c\",\"original_registry_sha256\":\"73dc767782f23a17d845fcaa283e7cb719a5b41184890647bcfc9ed167e2c171\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenPrefix.lean.txt\",\"source_sha256\":\"f94cf9aa9ff0df7ef13a10f3a4f20314349b163ea4ae9168b456fa346ff20722\",\"source_utf8_bytes\":7791,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenPrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase8_zero_phase9_five_nine_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.OpeningSixthProjection\",\"P196.UniformCapLeftTailDynamics.OpeningSixthEarlyEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseEightZeroNineFiveExclusion\",\"provenance\":{\"origin\":{\"commit\":\"dca67b8bb6845e215df5f5e25da3f34f261fdacb\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-twelve-root-exclusion-source-20261224\"},\"scope\":\"new_reviewed_e13_generic_or_same_return_root_exclusion\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseEightZeroNineFiveExclusion.lean.txt\",\"source_sha256\":\"bc6fd25c3d85108812a0d4d18113f1800cb55e1ae7d1d4f3832474c3b38136a6\",\"source_utf8_bytes\":6600,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseEightZeroNineFiveExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase9_six_pair\",\"UniformCapLeftTailDynamics.returning_phase9_nine_pair\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\"],\"original_completion19_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_module_origin\":{\"origin\":{\"commit\":\"69ff4f1d7915f0f561125d2e700565d26fb1cb4d\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/phase-nine-other-pairs-source-20261224/RootEightPhaseNineOtherPairs.lean.txt\"},\"original_source_sha256\":\"362653e9d43acb8e7bb84d16b5a4fdbca832e0df613770bd2ff956f07cfb3f66\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"actual_generic_physical_consequence\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"432eafcde234d2d123a4999a777f04ae31ede37e\",\"original_source_sha256\":\"362653e9d43acb8e7bb84d16b5a4fdbca832e0df613770bd2ff956f07cfb3f66\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherPairs.lean.txt\",\"source_sha256\":\"362653e9d43acb8e7bb84d16b5a4fdbca832e0df613770bd2ff956f07cfb3f66\",\"source_utf8_bytes\":9028,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherPairs.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_carry_one\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_carry_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixLater\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixCarry\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine\"],\"original_completion19_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_module_origin\":{\"origin\":{\"commit\":\"915ee40cb7d59b78210964c3cb3a95bdac83c777\",\"directory\":\"fifth-one-low-carry-one-source-20261224\"},\"scope\":\"same_actual_fifth_one_low_arm_carry_one\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"432eafcde234d2d123a4999a777f04ae31ede37e\",\"original_source_sha256\":\"b704ab6259d4313161a04b85dca2b660874b063cedb6240eb06dd9a213dc8de6\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefixCarry.lean.txt\",\"source_sha256\":\"b704ab6259d4313161a04b85dca2b660874b063cedb6240eb06dd9a213dc8de6\",\"source_utf8_bytes\":3284,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefixCarry.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_first_low_third_inlet_one\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_first_low_third_inlet_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowZero\",\"P196.UniformCapLeftTailDynamics.ShiftedNinePrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowInletOne\",\"provenance\":{\"origin\":{\"bytes\":16161,\"commit\":\"6bbb8be0ebfd144b22d359e0cb1831fc8e5f260a\",\"git_blob_sha\":\"f8296646e0f7cfe09c78f4318ef531ad5ad4aec8\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-inlet-one-source-20261224/source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowInletOne.lean.txt\",\"sha256\":\"858798d682f4346d0b852ec6817885360a4a40c439da7c570622cbb970abb3f5\"},\"original_manifest_sha256\":\"a5d86d42047d3fbca6afddde40dc47bdca526746e7477dc481551e99be87e5b7\",\"original_registry_sha256\":\"fa178ceb1ca7eb8530c819abb182df499ed4a0b0c07fca89cf861319f6650d10\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowInletOne.lean.txt\",\"source_sha256\":\"858798d682f4346d0b852ec6817885360a4a40c439da7c570622cbb970abb3f5\",\"source_utf8_bytes\":16161,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowInletOne.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_ten_one_bounded_fourth_pins\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\",\"P196.UniformCapLeftTailDynamics.OpeningSixthProjection\",\"P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenOnePins\",\"provenance\":{\"origin\":{\"bytes\":9065,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"8038e408958a62f0ad436e091bf98a0a9dd75ed2\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-thirteen-fourteen-source-20261224/RootEightPhaseFiveTenOnePins.lean\",\"sha256\":\"f3c2cb5a7af7fa3e45c86e059aaa7179756a9e4d14ca4abb6ecf54293240bfdd\"},\"original_manifest_sha256\":\"1c462313fd56eb9576969b9f82356bd400bff036a9e5f205e2a3ca68c5df3644\",\"original_registry_sha256\":\"ebcd9e467c5b62a54690d4fe165c6bd436e933cfa91ea3a031c16f14d12b9303\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenOnePins.lean.txt\",\"source_sha256\":\"f3c2cb5a7af7fa3e45c86e059aaa7179756a9e4d14ca4abb6ecf54293240bfdd\",\"source_utf8_bytes\":9065,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenOnePins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_nine_ten_phase9_pair\",\"UniformCapLeftTailDynamics.returning_phase5_nine_ten_late_cases\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTenLate\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\"],\"original_completion19_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"61357865f7a35009d65a431dbc11a581191bd26ca9363a19e661daba2ec0eda5\",\"original_module_origin\":{\"origin\":{\"commit\":\"bd933b0ccebdcd18714d89e210df1cd40fb812d3\",\"directory\":\"phase-five-nine-ten-late-source-20261224\"},\"scope\":\"same_actual_phase5_nine_ten_late_bridge\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"432eafcde234d2d123a4999a777f04ae31ede37e\",\"original_source_sha256\":\"145ed7c1d9061771a52f33f53c3567362468abd0f809d324d47da244bd598c5a\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveNineTenLate.lean.txt\",\"source_sha256\":\"145ed7c1d9061771a52f33f53c3567362468abd0f809d324d47da244bd598c5a\",\"source_utf8_bytes\":6479,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveNineTenLate.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase8_four_five_zero_late\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_late\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_late\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixCarry\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixMoving\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate\",\"provenance\":{\"origin\":{\"commit\":\"7d04e60567c66c15cc9acfc8f38ba44618fc2bf3\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-low-late-source-20261224\"},\"original_manifest_sha256\":\"e88cae5618728e9f5360b5149bce1275d1402ddaef06ead5b2c78d027223461a\",\"scope\":\"new_reviewed_same_fifth_one_low_arm_late_consumer\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowLate.lean.txt\",\"source_sha256\":\"f8c9b5fd7569ce9971f30242673a2677c16fb9bae15ef6694dc64bb245c0a0b4\",\"source_utf8_bytes\":6470,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneLowLate.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase9_five_zero_outlet11_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins\",\"provenance\":{\"origin\":{\"commit\":\"160febe11833c4620d31ec23d4bff6148c4b3e2a\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/phase-nine-five-zero-pins-source-20261224\"},\"scope\":\"new_reviewed_generic_actual_phase9_pin\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineFiveZeroPins.lean.txt\",\"source_sha256\":\"1b2eb794fd6ab39261fed123d43e602b532098116c9383b5f841bbf95f3ff1e2\",\"source_utf8_bytes\":2361,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineFiveZeroPins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_ten_zero_prefix_pins\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTenLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenZeroPins\",\"provenance\":{\"origin\":{\"bytes\":7752,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"5464acc7c0f0d31735c09832e34987dae37640fe\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-phase-five-one-source-20261224/RootEightPhaseFiveTenZeroPins.lean\",\"sha256\":\"15558bcb6a2a1ec9037c519f26e1a0b1d320532ffc18932dccf2c1072d8e9c55\"},\"original_manifest_sha256\":\"c4a5a878436c443148bf2d70796ac44133dea62778ebecbe2d46035e7eb152c8\",\"original_registry_sha256\":\"29a823a21e642d2628e5b3c4cb24b6d20959821914fa46918d64131852d225d1\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenZeroPins.lean.txt\",\"source_sha256\":\"15558bcb6a2a1ec9037c519f26e1a0b1d320532ffc18932dccf2c1072d8e9c55\",\"source_utf8_bytes\":7752,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenZeroPins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase4_one_last_lower\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_phase5_inlet_one\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_phase5_inlet_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenZeroPins\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowZero\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPhaseFiveOne\",\"provenance\":{\"origin\":{\"bytes\":4384,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"d032aa15648c356fdb32cfbcedbb214aa3af4126\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-phase-five-one-source-20261224/RootEightClosingSixFirstLowPhaseFiveOne.lean\",\"sha256\":\"5f35b3796acf007b80110493cb8dc5643e711d93efe784e1eff2c95981b6e700\"},\"original_manifest_sha256\":\"c4a5a878436c443148bf2d70796ac44133dea62778ebecbe2d46035e7eb152c8\",\"original_registry_sha256\":\"29a823a21e642d2628e5b3c4cb24b6d20959821914fa46918d64131852d225d1\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowPhaseFiveOne.lean.txt\",\"source_sha256\":\"5f35b3796acf007b80110493cb8dc5643e711d93efe784e1eff2c95981b6e700\",\"source_utf8_bytes\":4384,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowPhaseFiveOne.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_late_nine_arm\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_late_nine_arm\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowInletOne\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPhaseFiveOne\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLateNineArm\",\"provenance\":{\"origin\":{\"bytes\":4657,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"63a4d67ba16b1856af517d09eb6c590604135424\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-late-nine-arm-source-20261224/RootEightClosingSixLateNineArm.lean\",\"sha256\":\"3405c3404d01537c7f617eba8af83085d8df249c7fa65e3dd56ab65b573e75a0\"},\"original_manifest_sha256\":\"37090b1239a4a715c6444c4e21b022c4a8327ec200938aec1001e5d7a4ec6390\",\"original_registry_sha256\":\"d4f7a2845071de7dbf63bc1a42f44a489ae90612c819efb78232b36da0f4c1e9\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixLateNineArm.lean.txt\",\"source_sha256\":\"3405c3404d01537c7f617eba8af83085d8df249c7fa65e3dd56ab65b573e75a0\",\"source_utf8_bytes\":4657,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixLateNineArm.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase4_one_last_upper\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenOnePins\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLateNineArm\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixThirteenFourteenArm\",\"provenance\":{\"origin\":{\"bytes\":4122,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"8e71bf5cbb1d6b2b0353024c7e7b7509f638344b\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-thirteen-fourteen-source-20261224/RootEightClosingSixThirteenFourteenArm.lean\",\"sha256\":\"859e1b50f0790525f6a133e575833a64d0dfdd9046764e81104abf48b3c39b58\"},\"original_manifest_sha256\":\"1c462313fd56eb9576969b9f82356bd400bff036a9e5f205e2a3ca68c5df3644\",\"original_registry_sha256\":\"ebcd9e467c5b62a54690d4fe165c6bd436e933cfa91ea3a031c16f14d12b9303\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixThirteenFourteenArm.lean.txt\",\"source_sha256\":\"859e1b50f0790525f6a133e575833a64d0dfdd9046764e81104abf48b3c39b58\",\"source_utf8_bytes\":4122,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixThirteenFourteenArm.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_fourteen_ten_zero_prefix_rejected\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_thirteen_arm\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_thirteen_arm\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenMoving\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixThirteenFourteenArm\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenExclusion\",\"provenance\":{\"origin\":{\"bytes\":10201,\"commit\":\"e2aeede273901a1929b2b59a5d818ade15df2355\",\"git_blob_sha\":\"944c9973c8b070d58a4598691dd1a95403ba0257\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-fourteen-exclusion-source-20261224/source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenExclusion.lean.txt\",\"sha256\":\"9dffd70aa81a59d159c3c228bdde083c69aacfef070ca328b4f070d07b8ba1e3\"},\"original_manifest_sha256\":\"bac157f4f98aaef5bee05a4795a5206e475fb99cb16ff63f30e4f8c7ad42886c\",\"original_registry_sha256\":\"73dc767782f23a17d845fcaa283e7cb719a5b41184890647bcfc9ed167e2c171\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenExclusion.lean.txt\",\"source_sha256\":\"9dffd70aa81a59d159c3c228bdde083c69aacfef070ca328b4f070d07b8ba1e3\",\"source_utf8_bytes\":10201,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_rejected\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseEightZeroNineFiveExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenExclusion\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveExclusion\",\"provenance\":{\"origin\":{\"commit\":\"dca67b8bb6845e215df5f5e25da3f34f261fdacb\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-twelve-root-exclusion-source-20261224\"},\"scope\":\"new_reviewed_e13_generic_or_same_return_root_exclusion\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixTwelveExclusion.lean.txt\",\"source_sha256\":\"4af93caced965bd7c1f38447e5aa9f4a64d7e3e6d27547c8c26300569ed87244\",\"source_utf8_bytes\":1841,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixTwelveExclusion.lean\"}]")

def load_intake():
    path = INTAKE_DIR/"intake_reuse311.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed311 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion20_intake",path)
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
            and s["accepted311_core_sha256"] == intake_adapter.CORE311_SHA
            and s["scope"]["accepted_pairs"] == ACCEPTED_COUNT
            and s["scope"]["new_modules"] == NEW_MODULES
            and s["scope"]["new_endpoint_audits"] == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION"
            and r["pins"]["intake_adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["pins"]["accepted311_core_sha256"] == intake_adapter.CORE311_SHA
            and r["original_evidence"]["gate_sha256"] == PRIOR_GATE_SHA
            and r["pins"]["config_sha256"] == intake_adapter.CONFIG_SHA
            and r["pins"]["original_bindings_sha256"] == "e46ba9f04c92dec66c4cf5e244b3fb046336e1cc68ea6bfdd8202aac1e8dd72a",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["sole_parent"] == "f0062724fe3ec4da66818c7462d2abb4d7f40f8e"
            and b["base_tree"] == "b117e4a917ed12b417901bc8dd095ced069cff41"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted311_core_sha256"] == intake_adapter.CORE311_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and b["new_registry_roots"] == 4 and b["accepted_direct_dependencies"] == 13
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 117
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 767146
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 117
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
    require(target["schema"] == "p196-source-only-completion20-v1"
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
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 13,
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
    require(set(registry) == {"Completion20"},"Unexpected registry group")
    entry = registry["Completion20"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact39 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact311-completion20-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core311_sha256":intake_adapter.CORE311_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion19_original_bindings_sha256":"e46ba9f04c92dec66c4cf5e244b3fb046336e1cc68ea6bfdd8202aac1e8dd72a",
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
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion20_parser")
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

