#!/usr/bin/env python3
"""Reuse exact439; check36 pending sources and68 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted439-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "5cefefe9c6d68643f849b60886929f4a8abb7f44fe94da6ec74a5985dfeac504"
INTAKE_REVIEW_SHA = "753eb3615d097f4db4e208b14eb6955d79a5b968d6177b69ba3baf1a1ae711e6"
SOURCE_REVIEW_SHA = "2f54ca59f6619e9b894e2e68e9d35cc682aba06a6a953e9c7b0a6cc882fd46d2"
MANIFEST_SHA = "5450bc568e07bd0d284c6d645ac79eefcb16f7b903539fa41a2f42f4db8e68e0"
REGISTRY_SHA = "49f14ef45602e8801ee0e7cec52b46e9e368641e88201c964b3d1cb739b0c025"
SOURCE_TREE_BINDING_SHA = "dd32019fa4a55c0c3b5fb23551acd6c147d20114903894af01856c694f0ef5a4"
SOURCE_COMMIT = "b8564636841ec2179f752f78686f480c374dacac"
SOURCE_TREE = "d76bd8d6369564f19ab4dfa437d20a1a5debfe7e"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion30-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 439,36,68
ACCEPTED_CONTEXT = json.loads("{\"accepted439_core_sha256\":\"dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7\",\"completion29\":{\"original_run\":51744705349,\"original_job\":159963522560,\"original_head\":\"464b6e8c81be46b9ff41dd1fa865d95deb4fd440\",\"original_run_attempt\":1,\"original_artifact\":17834065800,\"original_artifact_bytes\":339026645,\"original_artifact_sha256\":\"9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d\",\"original_gate_sha256\":\"b796752d9d8446c7757b419d48c5332a3d8e99d1767c54f2da6efd35b2b9d79e\",\"root_original_validation_review_sha256\":\"105d1cf8cbe73313932e075cf4698a4007e815407b55149db49c8b4609ad6260\",\"previous_accepted_count\":426,\"new_original_passes\":13,\"new_original_endpoint_audits\":24,\"original_failed_modules\":5,\"original_blocked_modules\":9,\"whole_original_gate_passed\":false,\"accepted_compilations\":0,\"accepted_object_replays\":0},\"metadata_execution_context\":\"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE\",\"all_selected_proof_checks\":\"PENDING\",\"compiler_calls\":0,\"checker_calls\":0,\"numeric_queries\":0,\"native_prepare_calls\":0,\"native_read_intake_calls\":0}")
TARGET_SCOPE = json.loads("{\"remaining_completion29_targets\":14,\"repaired_actual_failures\":5,\"unchanged_blocked_targets\":9,\"reviewed_new_sources\":22,\"original29_accepted13_selected\":0,\"same_original_returning_family\":true,\"full_actual_forward_reverse_carries_retained\":true,\"word_only_lemmas_do_not_assert_physical_return_existence\":true,\"no_complete_P196_decision_claimed\":true,\"unreviewed_new_research_outside30\":true}")
REVIEWED_TARGET_ROWS = json.loads("[{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecondPhysical\",\"source_sha256\":\"6b8e32abafe6ccd23fecb25cdda3929e253677b35670220e772dbcd9386451ae\",\"source_utf8_bytes\":4711,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecond\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_nine_second\",\"UniformCapLeftTailDynamics.returning_phase12_two_head_nine_second\"],\"provenance\":{\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"fc0a12c404f7881ee7807e180a9eee33fbdc237f63c1e61a0b7ee74654554c79\",\"original_completion29_status\":\"FAILED_NOT_ACCEPTED\",\"original_builder_receipt_sha256\":\"00ae3c032ba75e36d74789c9381521e8d5b2ac84cc59af38352330d6641a1fd8\",\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFifteenNineSecondPhysical/gate_record.json\",\"independent_repair_review_sha256\":\"42f896a395cd9f1278b8478b24c78caff8c6f32a23154646019b793b58febe74\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineSecondPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineSecondPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion\",\"source_sha256\":\"db5634cc8178e4d80b949023ff7840dc7f3a6794fbc525c6712d9dc101d6aeee\",\"source_utf8_bytes\":6289,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineEdges\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase29_nine_fourteen_second_lower\",\"UniformCapLeftTailDynamics.phase29_nine_head_excluded\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase29_nine_excluded\"],\"provenance\":{\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"c504e25ea71b21f663d3a16faed17732e2c7a668c4f482eddd4bf7f8a10c66cc\",\"original_completion29_status\":\"FAILED_NOT_ACCEPTED\",\"original_builder_receipt_sha256\":\"bcd9609bf543900a9a21fe69d1380f118295a4efd60fc6e350851bb2d328706f\",\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTwentyNineNineExclusion/gate_record.json\",\"independent_repair_review_sha256\":\"5574eaca787e21b67dc7e40fb36ded89731aa693247d88425637495e15744fb5\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineNineExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineNineExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTwelveSecond\",\"source_sha256\":\"cc979ea04f164fe4b9a4e406a92432cbf451b047a9a291a5524b607495af594e\",\"source_utf8_bytes\":8525,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFourteenHeadTwelveSecond.phase14_head_twelve_second_states\",\"UniformCapLeftTailDynamics.PhaseFourteenHeadTwelveSecond.head_twelve_two_cell_guard_control\"],\"provenance\":{\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"6af8e4070c29a15898c12bdb1d18fe27d778b3b4e006bd4400313808cbdbfaee\",\"original_completion29_status\":\"FAILED_NOT_ACCEPTED\",\"original_builder_receipt_sha256\":\"16f8dfd708e5a333b75f85255001c3bdeddf966688c123d83be72c52e318db99\",\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFourteenHeadTwelveSecond/gate_record.json\",\"independent_repair_review_sha256\":\"8b0f2c9711869539fc7f95d5a3b5bfbcac5257cd15c5c86669fbb05cd3e2a651\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadTwelveSecond.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadTwelveSecond.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond\",\"source_sha256\":\"61cf7e5f380964403f7cfc6b2cb845ae8d8135a4e3fb5489c3f6c55a07e20a8b\",\"source_utf8_bytes\":18099,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.phase16_twelve_one_second_states\"],\"provenance\":{\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"238a46e4d5cd18d828e347cf295129c78a2accd484c7d22aa296daa9d4fff76a\",\"original_completion29_status\":\"FAILED_NOT_ACCEPTED\",\"original_builder_receipt_sha256\":\"8235816494f5764d3c6adbc6982f9d129b96e3fb53c4e4bb35d0dc284f6f7775\",\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFifteenTwelveOneSecond/gate_record.json\",\"independent_repair_review_sha256\":\"8b0f2c9711869539fc7f95d5a3b5bfbcac5257cd15c5c86669fbb05cd3e2a651\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveOneSecond.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveOneSecond.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixFourteenPredecessor\",\"source_sha256\":\"522c44d7ad7c5c66ab3117d0fc76d75242ce025b67d630b8c079e99bc9a260ed\",\"source_utf8_bytes\":7462,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEnds\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTwelveSixFourteen.phase12_six_fourteen_predecessor\",\"UniformCapLeftTailDynamics.PhaseTwelveSixFourteen.returning_phase10_six_fourteen_predecessor\"],\"provenance\":{\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"7fe597a00e60be807ecfdbf0a226e2c1af1c937cc7d4f2d05469ce5c9015877e\",\"original_completion29_status\":\"FAILED_NOT_ACCEPTED\",\"original_builder_receipt_sha256\":\"e622258276331bcfd37d69d91de5aaccc98cdb4012707cddd143853fc20f59b0\",\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTwelveSixFourteenPredecessor/gate_record.json\",\"independent_repair_review_sha256\":\"42f896a395cd9f1278b8478b24c78caff8c6f32a23154646019b793b58febe74\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSixFourteenPredecessor.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSixFourteenPredecessor.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenNineShift\",\"source_sha256\":\"4b60c56c4c4eee6c3653a8b876a06d2bcfecf75f538148efc24e82a86392de3f\",\"source_utf8_bytes\":3182,\"imports\":[\"P196.N152CarrySeparation.NeutralRunInverse\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenNineShift.nineShift_no_reverse_zero\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"114cd9e635eaef7011913efebd83700280d77c0a\",\"independent_review_sha256\":\"a41ac335c8ad85edee7721a136bbf95ed70586c7352498cba17439984be5c7a0\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenNineShift.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenNineShift.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion\",\"source_sha256\":\"21c085441f8098d17fb57dc92426f5497fb1383575d0dbca2fb3edab5ca01673\",\"source_utf8_bytes\":14995,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEnds\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenTwoEightExclusion.phase10_twelve_two_eight_rejected\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"0bd46346a0af09816d29e69c24224628c2280b20\",\"independent_review_sha256\":\"f8d7bfe30932357ec8c9872caf33c989f9748eed5ec9cb36c0ecaaeea7b2b1ee\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoEightExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoEightExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion\",\"source_sha256\":\"c2387d37d91af91c9e2c0d36e7abc9938f0a0902a3f83b186b2b7f28a3888176\",\"source_utf8_bytes\":8402,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.phase12_six_thirteen_third_lower\",\"UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.phase14_six_thirteen_third_upper\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"70b4a2f2127cbb25fa10c785a1cb2a1b31f99ae0\",\"independent_review_sha256\":\"9a59cdfc1b233de4c719f1c6fc0d02f7ab33fe8cdc54e1caae93078b5e17258f\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSixThirteenExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSixThirteenExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixEdges\",\"source_sha256\":\"87c3006ebab8e0c54fb96241e2da9384ccacd890ca433c21810cb1069b8eb247\",\"source_utf8_bytes\":16321,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase23_six_zero_loose_bound_control\",\"UniformCapLeftTailDynamics.phase23_six_zero_second_support\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"313c7ca7fb7c5d3ec11b53a30d8156e1104dcf4b\",\"independent_review_sha256\":\"292de5968118431d84a82d14d45c5d7c515325c5a755324d11788dd6b7ef4248\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyThreeSixEdges.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyThreeSixEdges.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTwoThird\",\"source_sha256\":\"21ef970582d880239f3d2d104522ebbf8edcc214e35d9b688f49aac624dec579\",\"source_utf8_bytes\":10298,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFourteenHeadTwoThird.phase14_head_two_twelve_third_states\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"9be2a250bedbe18de925c9978856284f0a7d116e\",\"independent_review_sha256\":\"44abbe8b3e55378ea8acc67aa7cd2e04df61482f48c94c74c4f7fee74eeb0cbf\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadTwoThird.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadTwoThird.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyInterior\",\"source_sha256\":\"ade21e57ec94c5eb1085aa5aedcd4f9ef7af0c3e84571e976f6df394bae78596\",\"source_utf8_bytes\":5981,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseThirtyInterior.phase30_zero_head_terminal_factor\",\"UniformCapLeftTailDynamics.PhaseThirtyInterior.phase32_eight_seventeen_terminal_factor\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"99deae4c0668bfc6ded8dd4eb110dee562f41d9e\",\"independent_review_sha256\":\"58be1c41cbf0ae3b5ce08d9d212501d3b678c55bff2a90e37f61ede9f2443953\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyInterior.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyInterior.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadNineExclusion\",\"source_sha256\":\"9f8a35315028165b6d4de808be431964e768705c60da76783c82030c8da81c7f\",\"source_utf8_bytes\":5263,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineLater\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecondPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_nine_rejected\",\"UniformCapLeftTailDynamics.returning_phase12_two_heads_ten_twelve\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"9f8a35315028165b6d4de808be431964e768705c60da76783c82030c8da81c7f\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFifteenHeadNineExclusion/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadNineExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadNineExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges\",\"source_sha256\":\"7a057fceadcb769ae189519339c7feb2dade0e87631cda9dd00e1441c5d0aaff\",\"source_utf8_bytes\":18449,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase22_six_seven_second_upper\",\"UniformCapLeftTailDynamics.phase29_fourteen_head_excluded\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"7a057fceadcb769ae189519339c7feb2dade0e87631cda9dd00e1441c5d0aaff\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTwentyNineFourteenEdges/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineFourteenEdges.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineFourteenEdges.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenPredecessor\",\"source_sha256\":\"053dcee646c20f9c28e8c7739eb5a69f128dc691fe64572270c7a305c5eb83b6\",\"source_utf8_bytes\":5553,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixFourteenPredecessor\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenSixFourteen.phase10_eleven_fourteen_predecessor\",\"UniformCapLeftTailDynamics.PhaseTenSixFourteen.returning_phase10_six_fourteen_earlier_heads\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"053dcee646c20f9c28e8c7739eb5a69f128dc691fe64572270c7a305c5eb83b6\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTenSixFourteenPredecessor/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenSixFourteenPredecessor.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenSixFourteenPredecessor.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenPhysical\",\"source_sha256\":\"fc312c7263f54154f30ca6067021d9e73e9ce658ef069d8eabdbfd4336235556\",\"source_utf8_bytes\":3426,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.returning_phase12_head_ten_six_thirteen_rejected\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"70b4a2f2127cbb25fa10c785a1cb2a1b31f99ae0\",\"independent_review_sha256\":\"9a59cdfc1b233de4c719f1c6fc0d02f7ab33fe8cdc54e1caae93078b5e17258f\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSixThirteenPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSixThirteenPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoThreeExclusion\",\"source_sha256\":\"2c477687f105b2bd7b172b71220258a482afdeb87f25543d1c2aed33550f9bc2\",\"source_utf8_bytes\":17420,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenTwoThreeExclusion.phase10_twelve_two_three_rejected\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"70b4a2f2127cbb25fa10c785a1cb2a1b31f99ae0\",\"independent_review_sha256\":\"2507adce2945449b58c81440c93d74cd7ffa851ff525091dd3dd5bab7b3f948d\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoThreeExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoThreeExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenInterior\",\"source_sha256\":\"6d3593fec5b34a35179782e2aa99b9bdf2c7a9012e8856709bee65c5ad80711f\",\"source_utf8_bytes\":10441,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyInterior\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneTerminal\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase29_ten_head_terminal_interior\",\"UniformCapLeftTailDynamics.returning_phase29_ten_head_terminal_interior\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"99deae4c0668bfc6ded8dd4eb110dee562f41d9e\",\"independent_review_sha256\":\"58be1c41cbf0ae3b5ce08d9d212501d3b678c55bff2a90e37f61ede9f2443953\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineTenInterior.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineTenInterior.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTerminal\",\"source_sha256\":\"5d3cba3632043bb15f4c5c1860f435d62faa5e4f76cf5287f5d8e4be9eab2f2d\",\"source_utf8_bytes\":8799,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyInterior\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds\",\"P196.UniformCapLeftTailDynamics.DomainCertificate\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPenultimate\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase33_aligned_terminal_pair\",\"UniformCapLeftTailDynamics.returning_phase33_terminal_pair\",\"UniformCapLeftTailDynamics.phase32_interior_terminal_pullback\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"c56e5ce05ef8b1764d812bf3ceacba7f21d48d28\",\"independent_review_sha256\":\"5ba307166a53ef51e0d2f5ec2b2f5c3c205f2005da560812d8de72f2e405c8eb\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyThreeTerminal.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyThreeTerminal.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion\",\"source_sha256\":\"47ba5b4022dc54ea491623ce5d466a860ef1cfa5d89d84b6d2c4a19c07b9b189\",\"source_utf8_bytes\":5838,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroLater\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadNineExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_twelve_zero_rejected\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase19_head_thirteen\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"47ba5b4022dc54ea491623ce5d466a860ef1cfa5d89d84b6d2c4a19c07b9b189\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFifteenTwelveZeroExclusion/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveZeroExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveZeroExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoThreePhysical\",\"source_sha256\":\"f2e6bf538a09a80c13312b1a76501e5a5fe473f224fd83cfe8d14ae539a720ad\",\"source_utf8_bytes\":3696,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoThreeExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenTwoThreeExclusion.returning_phase10_head_ten_two_three_rejected\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"70b4a2f2127cbb25fa10c785a1cb2a1b31f99ae0\",\"independent_review_sha256\":\"2507adce2945449b58c81440c93d74cd7ffa851ff525091dd3dd5bab7b3f948d\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoThreePhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoThreePhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenPenultimate\",\"source_sha256\":\"15c3c0a2f99bdb50dcf03e4654a9cad779335c976efb0395f2b5fbfc6b249a0c\",\"source_utf8_bytes\":5300,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTerminal\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineTenInterior\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase29_ten_interior_penultimate\",\"UniformCapLeftTailDynamics.returning_phase29_ten_interior_penultimate\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"c56e5ce05ef8b1764d812bf3ceacba7f21d48d28\",\"independent_review_sha256\":\"5ba307166a53ef51e0d2f5ec2b2f5c3c205f2005da560812d8de72f2e405c8eb\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineTenPenultimate.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineTenPenultimate.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeadPhysical\",\"source_sha256\":\"5a4919cf831f7b5910e36da8d62b5c5f52fe2c9eeaaf2ad0333f0b65d230fb93\",\"source_utf8_bytes\":4316,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase12_two_phase23_head_states\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"5a4919cf831f7b5910e36da8d62b5c5f52fe2c9eeaaf2ad0333f0b65d230fb93\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTwentyThreeHeadPhysical/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyThreeHeadPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyThreeHeadPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwelveSecondPhysical\",\"source_sha256\":\"0979c2af57a99c2521c5157f24173c795164fbe0c90f5e04b8f5da24480667f3\",\"source_utf8_bytes\":6519,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTwelveSecond\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSecondBound\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_twelve_second\",\"UniformCapLeftTailDynamics.returning_phase12_two_six_head_second_states\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"0979c2af57a99c2521c5157f24173c795164fbe0c90f5e04b8f5da24480667f3\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFifteenHeadTwelveSecondPhysical/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadTwelveSecondPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadTwelveSecondPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical\",\"source_sha256\":\"e580e710b752f3dcfdab56e3bcc234fc5d2679a8ce7ab652277579180da0b03e\",\"source_utf8_bytes\":8826,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwelveSecondPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeads\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_twelve_one_second_trace\",\"UniformCapLeftTailDynamics.returning_phase12_two_twelve_one_second_states\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"e580e710b752f3dcfdab56e3bcc234fc5d2679a8ce7ab652277579180da0b03e\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseFifteenTwelveOneSecondPhysical/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveOneSecondPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveOneSecondPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenPhysical\",\"source_sha256\":\"a05f8d039be40bb7e98ad4dfdd9fc6e1f9aeb018685148f11e211979ad4c4eec\",\"source_utf8_bytes\":4575,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenEdges\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeHeadPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase12_two_phase29_ten_trace\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"a05f8d039be40bb7e98ad4dfdd9fc6e1f9aeb018685148f11e211979ad4c4eec\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTwentyNineFourteenPhysical/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineFourteenPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineFourteenPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightPhysical\",\"source_sha256\":\"8d49d609ace2f48a320e5df20c7d671d551568cb72015b198fb923a33f800929\",\"source_utf8_bytes\":3339,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwelveSecondPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase10_two_eight_guard_rejected\",\"UniformCapLeftTailDynamics.returning_phase10_head_twelve_two_second_four\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"0bd46346a0af09816d29e69c24224628c2280b20\",\"independent_review_sha256\":\"f8d7bfe30932357ec8c9872caf33c989f9748eed5ec9cb36c0ecaaeea7b2b1ee\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoEightPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoEightPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion\",\"source_sha256\":\"ee9743cd045b3fea96dd9c8612a762a3e7c89b1aa48852eeb381e2a07829e730\",\"source_utf8_bytes\":11443,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenPredecessor\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.phase10_five_nine_tail_head\",\"UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.phase14_six_fourteen_nine_second_lower\",\"UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.returning_phase10_five_nine_six_fourteen_rejected\",\"UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion.returning_phase10_six_fourteen_two_predecessors\"],\"provenance\":{\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"original_run\":51744705349,\"original_job\":159963522560,\"original_source_commit\":\"8c8604051a1a44181c3cfbb11b3bf114b6847ed4\",\"original_source_sha256\":\"ee9743cd045b3fea96dd9c8612a762a3e7c89b1aa48852eeb381e2a07829e730\",\"original_completion29_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_builder_receipt_sha256\":null,\"original_gate_record_path\":\"lineage/original29/RootEightPhaseTenFiveNineExclusion/gate_record.json\",\"independent_repair_review_sha256\":null},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenFiveNineExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenFiveNineExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixPhysical\",\"source_sha256\":\"e57531f5c7855a3e3ed3925e0c6f7d8ddf5e1c69416260e345165aa4751f7778\",\"source_utf8_bytes\":5218,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixEdges\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineFourteenPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.phase23_six_from_earlier_trace\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase23_six_second_trace\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"313c7ca7fb7c5d3ec11b53a30d8156e1104dcf4b\",\"independent_review_sha256\":\"292de5968118431d84a82d14d45c5d7c515325c5a755324d11788dd6b7ef4248\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyThreeSixPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyThreeSixPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwoThirdPhysical\",\"source_sha256\":\"926f7ad1fcfd7422b53ee19779a9c76b92fc83ca10871879e726d1a7ab4e1854\",\"source_utf8_bytes\":5970,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTwoThird\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_twelve_one_head_two_third\",\"UniformCapLeftTailDynamics.returning_phase12_two_head_two_third_states\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"9be2a250bedbe18de925c9978856284f0a7d116e\",\"independent_review_sha256\":\"44abbe8b3e55378ea8acc67aa7cd2e04df61482f48c94c74c4f7fee74eeb0cbf\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadTwoThirdPhysical.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadTwoThirdPhysical.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenEighteenThird\",\"source_sha256\":\"00b64fdebf0586aabbc61516565cf655db7689c73d74c229f1f9a750c29de28d\",\"source_utf8_bytes\":8458,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenEighteenThird.returning_phase12_eleven_fourteen_tail_nine_rejected\",\"UniformCapLeftTailDynamics.PhaseTenEighteenThird.phase10_eighteen_third_nine\",\"UniformCapLeftTailDynamics.PhaseTenEighteenThird.returning_phase10_six_fourteen_three_cell_predecessors\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"a996aca367d7f7a8f0635b5d2de58dd3af17ee34\",\"independent_review_sha256\":\"a0d5fc75b8400595db93326abf65efd2534f7cb19c9f1391669631b3c7b5bca8\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenEighteenThird.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenEighteenThird.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEightTailZero\",\"source_sha256\":\"07aa6e860d592cfb50f94894c1edfa4abf3f778cc199c972cf1a3c0829f8cbaa\",\"source_utf8_bytes\":9849,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenFiveNineExclusion\",\"Lean.PrivateName\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseElevenEightTailZero.phase12_eleven_fourteen_eight_third\",\"UniformCapLeftTailDynamics.PhaseElevenEightTailZero.phase14_six_fourteen_seven_eight_second\",\"UniformCapLeftTailDynamics.PhaseElevenEightTailZero.returning_phase12_eight_tail_zero_second_states\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"5ff9f7612ed9784968b5db6cadfcd0e02eddf5a8\",\"independent_review_sha256\":\"d1a7da391f349aa77a31969712e7a0b5639e9a9c9b0f24d659c4eac918e8ca0a\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseElevenEightTailZero.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseElevenEightTailZero.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoFourPrefix\",\"source_sha256\":\"ca2e2bbab6b3c776ae3f672f8a5991908e2cce5d591fedf65656e2569d7ad765\",\"source_utf8_bytes\":16812,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoEightPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTwoThirdPhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenTwoFourPrefix.phase10_twelve_two_four_predecessor\",\"UniformCapLeftTailDynamics.returning_phase10_twelve_one_head_two_four_prefix\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"7b2049911465823f3be8f32bc71badaf8ffa807b\",\"independent_review_sha256\":\"9d50377f70ab98b6786cf43fe4e4f7a4135a9bcdce016dd019179142f583b316\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoFourPrefix.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwoFourPrefix.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenJoint\",\"source_sha256\":\"8285bcaef865bf2ab18ad65a2cab30e7b2fcb709b314b7e2545d5b12fda9be49\",\"source_utf8_bytes\":2459,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenEighteenThird\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseElevenEightTailZero\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenSixFourteenJoint.returning_phase10_six_fourteen_joint_tail_states\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"5d8a317e93ab5d1c6f7fd7a178a7596a090edd07\",\"independent_review_sha256\":\"23eb08abcc2baea90379adbb83c97a55dda031484c45f05f44fb346df151f2ae\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenSixFourteenJoint.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenSixFourteenJoint.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenExclusion\",\"source_sha256\":\"de3b3c70978ce10360c7adc2004bd4b17fc0c39edd90a98bc47bf004326ce8a5\",\"source_utf8_bytes\":3297,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenNineShift\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenJoint\"],\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTenSixFourteenExclusion.phase10_three_cell_nine_shift\",\"UniformCapLeftTailDynamics.PhaseTenSixFourteenExclusion.returning_phase10_six_fourteen_rejected\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"114cd9e635eaef7011913efebd83700280d77c0a\",\"independent_review_sha256\":\"1036487d6994339885b18e25dba59800fbb7684642d98c522599e7d30b00f5d4\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenSixFourteenExclusion.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenSixFourteenExclusion.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneTwoFour\",\"source_sha256\":\"dfe50aee44a785abb2c6e6234fa99d303d79d0aeb9a4a22c2c8c7bab41d18108\",\"source_utf8_bytes\":5756,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoFourPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenExclusion\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase10_twelve_one_two_four_trace\",\"UniformCapLeftTailDynamics.returning_phase10_twelve_one_two_four_states\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"d3df6b6ccb91279578754998c2bfbd8e637ea555\",\"independent_review_sha256\":\"1d5ba81a9a3c2e2bb56192db81ed492dff23f5254be3ae259227cfd9115c9033\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwelveOneTwoFour.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenTwelveOneTwoFour.lean.txt\"},{\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenEarlyTwoBranches\",\"source_sha256\":\"7c87f85e36f324ae34cbf4c94b58d32330daca6f6d5c3553bc1dcce39a57963d\",\"source_utf8_bytes\":4776,\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneTwoFour\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoThreePhysical\"],\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase10_head_ten_two_seven\",\"UniformCapLeftTailDynamics.returning_phase10_two_early_branch_states\"],\"provenance\":{\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\",\"source_commit\":\"ad146a063bdd93e7ee023d493348ef6b22c98451\",\"independent_review_sha256\":\"8d677c8a29423e801d10e04937de7a0a6bb22f8a5e9b0dc5d44b5c080f4681a0\"},\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTenEarlyTwoBranches.lean\",\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTenEarlyTwoBranches.lean.txt\"}]")

def load_intake():
    path = INTAKE_DIR/"intake_reuse439.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed439 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion30_intake",path)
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
            and s["accepted439_core_sha256"] == intake_adapter.CORE439_SHA
            and s["scope"] == TARGET_SCOPE
            and s["accepted_context"] == ACCEPTED_CONTEXT
            and len(s["source_bindings"]) == NEW_MODULES
            and sum(len(row["endpoints"]) for row in s["source_bindings"]) == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and r["pins"]["intake_adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["pins"]["accepted439_core_sha256"] == intake_adapter.CORE439_SHA
            and r["original_evidence"]["gate_sha256"] == PRIOR_GATE_SHA
            and r["pins"]["config_sha256"] == intake_adapter.CONFIG_SHA
            and r["pins"]["original_bindings_sha256"] == "9b2d365cd07518f0382a72aeb66205787175fb85fa87b5bb7a0b3358fee7949d",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["parents"] == ["3118bbc53f4dea2bf8b5d8bbe714d3bfb73e3512"]
            and b["base_tree"] == "dea04ed9b9219490871656371aba1379b5b63594"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted439_core_sha256"] == intake_adapter.CORE439_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and len(b["new_registry_roots"]) == 3
            and b["new_registry_roots"] == s["source_packet"]["roots"]
            and len(b["accepted_direct_dependencies"]) == 24
            and b["accepted_direct_dependencies"] == s["accepted_direct_dependencies"]
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 117
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 1309626
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 117
            and all(f["exact"] is True for f in b["actual_tree_file_readbacks"])
            and b["commit_parent_and_tree_fetched_exactly"] is True
            and b["branch_or_ref_updated"] is False
            and b["schema"] == "p196-completion30-source-immutable-tree-binding/v1"
            and all(b[key] == 0 for key in ["accepted_modules_selected","compiler_calls",
                "checker_calls","numeric_queries","intake_calls","accepted_object_reads","accepted_proof_reruns"])
            and b["source_frozen_bytes_modified"] is False
            and b["all_selected_proof_checks"] == "PENDING"
            and b["math_credit"] == "Source transport, complete public declaration interfaces, original outcome lineage, and exact immutable content binding only. Selected Lean proofs and endpoint audits remain pending."
            and s["p196_decided"] is False,"Immutable source tree binding differs")
    return s,r

def target_rows(target,registry,accepted):
    review,_ = reviews()
    require(target["schema"] == "p196-source-only-completion30-v1"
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
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 24,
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
    require(set(registry) == {"Completion30"},"Unexpected registry group")
    entry = registry["Completion30"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact68 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact439-completion30-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core439_sha256":intake_adapter.CORE439_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion29_original_bindings_sha256":"9b2d365cd07518f0382a72aeb66205787175fb85fa87b5bb7a0b3358fee7949d",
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
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion30_parser")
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

