#!/usr/bin/env python3
"""Reuse exact321; check 24 pending sources and54 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted321-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "9221b9cbf8729836d95fca3cc69fe3fc882aaf6c6cf6483880200ffa12cd7594"
INTAKE_REVIEW_SHA = "5d397f607f4ee5e11221955fb44b4a8eff765eb8b5322708d902121fbe14587f"
SOURCE_REVIEW_SHA = "d13b772ec2f034a17a5cc11accca8511951435e81592138d63ac6b4ba21d17a6"
MANIFEST_SHA = "7ed475dbae87c4b836537870a942cb7a7a7fe77f697f8370846fa5d1bc71e252"
REGISTRY_SHA = "474103886b3409f5cc6530f7f437bb13d33701230654792645527eb8ad6bc5f4"
SOURCE_TREE_BINDING_SHA = "b7c89cf6c4d68659ca8a572cac87889fcabfb53fd9f87affb90acde741b3fc70"
SOURCE_COMMIT = "4fd75f63073c6c05d5c21f476bbfd037f7f79572"
SOURCE_TREE = "6953ba2fcf0877a0b65f4c033b3af46681d102c4"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion21-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 321,24,54
ACCEPTED_CONTEXT = json.loads("{\"accepted321_core_sha256\":\"32cbd8bc64f3e8229d05074b3fce998f3e6db8c404d8766aed7a034252011e62\",\"all_selected_proof_checks\":\"PENDING\",\"completion20\":{\"new_original_endpoint_audits\":20,\"new_original_passes\":10,\"original_artifact\":17809249828,\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_job\":159769800144,\"original_run\":51685153463,\"previous_accepted_count\":311,\"whole_original_gate_passed\":false},\"native_prepare_calls\":0,\"native_read_intake_calls\":0}")
TARGET_SCOPE = json.loads("{\"accepted10_selected\":0,\"previously_blocked_targets\":5,\"remaining_completion20_targets\":9,\"repaired_actual_failures\":4,\"reviewed_new_sources\":15,\"same_original_returning_family\":true,\"scalar_counterexample_endpoint_is_not_a_return_witness\":true}")
REVIEWED_TARGET_ROWS = json.loads("[{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_ten_one_bounded_fourth_pins\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\",\"P196.UniformCapLeftTailDynamics.OpeningSixthProjection\",\"P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenOnePins\",\"provenance\":{\"actual_builder_receipt_sha256\":\"2dffc347105b7a8509f74335047368310687bbf7922cc60da1d757006f221485\",\"original_completion20_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"bytes\":9065,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"8038e408958a62f0ad436e091bf98a0a9dd75ed2\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-thirteen-fourteen-source-20261224/RootEightPhaseFiveTenOnePins.lean\",\"sha256\":\"f3c2cb5a7af7fa3e45c86e059aaa7179756a9e4d14ca4abb6ecf54293240bfdd\"},\"original_manifest_sha256\":\"1c462313fd56eb9576969b9f82356bd400bff036a9e5f205e2a3ca68c5df3644\",\"original_registry_sha256\":\"ebcd9e467c5b62a54690d4fe165c6bd436e933cfa91ea3a031c16f14d12b9303\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"f3c2cb5a7af7fa3e45c86e059aaa7179756a9e4d14ca4abb6ecf54293240bfdd\",\"repair_origin\":{\"commit\":\"d20284f74467b597abda29ba2e4c525d5a39851a\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/ten-one-bounded-timeout-repair-20261224\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenOnePins.lean.txt\",\"source_sha256\":\"40c4e2f5ea01e3e61a6d0b221f549c35e3a5e838802db9fcbe09fc9e56d47edc\",\"source_utf8_bytes\":10914,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenOnePins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase8_four_five_zero_late\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_late\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_late\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixCarry\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixMoving\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate\",\"provenance\":{\"actual_builder_receipt_sha256\":\"0904517dfa8831e746726ad33654cc2cd949a40c96ea8fb4375faa0fc13e6fd9\",\"original_completion20_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"commit\":\"7d04e60567c66c15cc9acfc8f38ba44618fc2bf3\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-low-late-source-20261224\"},\"original_manifest_sha256\":\"e88cae5618728e9f5360b5149bce1275d1402ddaef06ead5b2c78d027223461a\",\"scope\":\"new_reviewed_same_fifth_one_low_arm_late_consumer\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"f8c9b5fd7569ce9971f30242673a2677c16fb9bae15ef6694dc64bb245c0a0b4\",\"repair_origin\":{\"commit\":\"b49772a6f4c06cbb7d949b1079540fbf8e8e7d77\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/completion20-root-proof-repairs-20261224\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowLate.lean.txt\",\"source_sha256\":\"38fcb6871e1fcf033f1528d5d8579959111a452da992f1806c9851a557a5329d\",\"source_utf8_bytes\":6533,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneLowLate.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase9_five_zero_outlet11_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins\",\"provenance\":{\"actual_builder_receipt_sha256\":\"f2b9dc27052998bc3f1d35d219d3d0b635b50c7bd7182fb33333de4200791fee\",\"original_completion20_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"commit\":\"160febe11833c4620d31ec23d4bff6148c4b3e2a\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/phase-nine-five-zero-pins-source-20261224\"},\"scope\":\"new_reviewed_generic_actual_phase9_pin\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"1b2eb794fd6ab39261fed123d43e602b532098116c9383b5f841bbf95f3ff1e2\",\"repair_origin\":{\"commit\":\"b49772a6f4c06cbb7d949b1079540fbf8e8e7d77\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/completion20-root-proof-repairs-20261224\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineFiveZeroPins.lean.txt\",\"source_sha256\":\"5661b0742f450150272d7722c0c0abc303a08cf4408dea2a09f593fe61a960b8\",\"source_utf8_bytes\":2546,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineFiveZeroPins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_ten_zero_prefix_pins\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTenLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenZeroPins\",\"provenance\":{\"actual_builder_receipt_sha256\":\"e9dda167982a110485d6427555253f8cce33e7db208882465b23ae9e33ad33b0\",\"original_completion20_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"bytes\":7752,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"5464acc7c0f0d31735c09832e34987dae37640fe\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-phase-five-one-source-20261224/RootEightPhaseFiveTenZeroPins.lean\",\"sha256\":\"15558bcb6a2a1ec9037c519f26e1a0b1d320532ffc18932dccf2c1072d8e9c55\"},\"original_manifest_sha256\":\"c4a5a878436c443148bf2d70796ac44133dea62778ebecbe2d46035e7eb152c8\",\"original_registry_sha256\":\"29a823a21e642d2628e5b3c4cb24b6d20959821914fa46918d64131852d225d1\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"15558bcb6a2a1ec9037c519f26e1a0b1d320532ffc18932dccf2c1072d8e9c55\",\"repair_origin\":{\"commit\":\"a9a7aecc9a0c6eaefd78b7162b1092ea7be09f46\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/ten-zero-scalar-proof-repair-20261224\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenZeroPins.lean.txt\",\"source_sha256\":\"6c532c350b9167b005c5601ced9ba796ec305404632121d6d6c793a3942c126e\",\"source_utf8_bytes\":8740,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveTenZeroPins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase11_nine_zero_fifteen_one_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.OpeningSixthProjection\",\"P196.UniformCapLeftTailDynamics.OpeningSixthEarlyEdges\",\"P196.UniformCapLeftTailDynamics.DomainCertificate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseElevenNineZeroExclusion\",\"provenance\":{\"origin\":{\"commit\":\"608a54e3b6e326ad55750ebf9d950eaee1f61606\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-low-exclusion-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseElevenNineZeroExclusion.lean.txt\",\"source_sha256\":\"f25ac8d12b5cdb9c424c12d5d9de7039f4e621c45bb8ef22143e183de811e180\",\"source_utf8_bytes\":3831,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseElevenNineZeroExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_closing_prefix\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_closing_prefix\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingFifth\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges\",\"P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix\",\"provenance\":{\"origin\":{\"commit\":\"1121a2385bdb1ce568bc250bab93e22f725bc81f\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixGeneralPrefix.lean.txt\",\"source_sha256\":\"dc532dae894c4f6b328d22ee198cefe3af5ee4050434e7d409a8ae15ae2750f9\",\"source_utf8_bytes\":8847,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixGeneralPrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase226_fifth_prefix_identity\"],\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhase226FifthPrefix\",\"provenance\":{\"origin\":{\"commit\":\"147a932bd6cf11eea7820592f6be1d4221e2422b\",\"complete_source_preserved_in_this_packet\":true,\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-seventeen-seventh-source-20261224\",\"review_commit\":\"967912248445e9dbe1d57d08c22b4d259aaad1c1\",\"source_manifest_sha256\":\"5f4dc34ce40f22646c3f6a6315f3da139dcc35838159e7b75c178b03d9b61483\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhase226FifthPrefix.lean.txt\",\"source_sha256\":\"2abe73d386bd225facc5632747a6631b6f25693749f4c31238a5c660819e9c0f\",\"source_utf8_bytes\":4596,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhase226FifthPrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixSeventeen.closing_seventeen_prefix_terminal\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"P196.UniformCapLeftTailDynamics.ShiftedNinePrefix\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenWord\",\"provenance\":{\"origin\":{\"commit\":\"147a932bd6cf11eea7820592f6be1d4221e2422b\",\"complete_source_preserved_in_this_packet\":true,\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-seventeen-seventh-source-20261224\",\"review_commit\":\"967912248445e9dbe1d57d08c22b4d259aaad1c1\",\"source_manifest_sha256\":\"5f4dc34ce40f22646c3f6a6315f3da139dcc35838159e7b75c178b03d9b61483\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSeventeenWord.lean.txt\",\"source_sha256\":\"d0ec415d477f23cb29106d27b1da64086294a0552380436dc452fe19fee99bb5\",\"source_utf8_bytes\":12272,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSeventeenWord.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_eighteen_opening\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_eighteen_opening\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenOpening\",\"provenance\":{\"origin\":{\"commit\":\"58ef800267609d59386637447ee784e67a5da8fd\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/sixth-eighteen-correlated-opening-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixEighteenOpening.lean.txt\",\"source_sha256\":\"27bd0b9f81a074c530842190edb38d71b890f7b1810a101110244e834363c1b4\",\"source_utf8_bytes\":7270,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixEighteenOpening.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase6_small_two_phase9_sixteen_ports\",\"UniformCapLeftTailDynamics.checked_phase6_small_two_phase9_sixteen_ports\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixSmallTwoSixteenPorts\",\"provenance\":{\"origin\":{\"commit\":\"58ef800267609d59386637447ee784e67a5da8fd\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/sixth-eighteen-correlated-opening-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseSixSmallTwoSixteenPorts.lean.txt\",\"source_sha256\":\"1e31d45eae801d7c9ee1fbb002b8e311c1d2a1b0857f20bdead4fe9e39c4fefa\",\"source_utf8_bytes\":8070,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseSixSmallTwoSixteenPorts.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase4_six_four_refined_fields\",\"UniformCapLeftTailDynamics.returning_phase4_six_four_refined\",\"UniformCapLeftTailDynamics.checked_phase4_six_four_refined\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFour\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseEightZeroNineFiveExclusion\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourRefined\",\"provenance\":{\"origin\":{\"commit\":\"a690d8f5db34704ea2ac732cd53dac70158e59bf\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-complete-exclusion-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFourSixFourRefined.lean.txt\",\"source_sha256\":\"6148d547ac2d66b7d742b188f8369126e00efb4dfe199ce205c55e5e5f0395ce\",\"source_utf8_bytes\":8433,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFourSixFourRefined.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase9_sixteen_low_four_scalar_counterexample\",\"UniformCapLeftTailDynamics.returning_phase9_sixteen_pairs\",\"UniformCapLeftTailDynamics.checked_phase9_sixteen_pairs\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineSixteenPairs\",\"provenance\":{\"origin\":{\"commit\":\"b265c34d7f7504da24025dbe7827a9fb06967913\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/completion21-tail-review-adoption-20261224/phase9\"},\"scope\":\"new_reviewed_phase9_sixteen_physical_cases_and_scalar_counterexample\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineSixteenPairs.lean.txt\",\"source_sha256\":\"f82a9fc7372ae5556e7173441910029bc2516b100e49fe78cf5f5f7e91651cfb\",\"source_utf8_bytes\":8741,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineSixteenPairs.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase4_one_last_lower\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_phase5_inlet_one\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_phase5_inlet_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenZeroPins\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowZero\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPhaseFiveOne\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenZeroPins\"],\"original_completion20_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"bytes\":4384,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"d032aa15648c356fdb32cfbcedbb214aa3af4126\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-phase-five-one-source-20261224/RootEightClosingSixFirstLowPhaseFiveOne.lean\",\"sha256\":\"5f35b3796acf007b80110493cb8dc5643e711d93efe784e1eff2c95981b6e700\"},\"original_manifest_sha256\":\"c4a5a878436c443148bf2d70796ac44133dea62778ebecbe2d46035e7eb152c8\",\"original_registry_sha256\":\"29a823a21e642d2628e5b3c4cb24b6d20959821914fa46918d64131852d225d1\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"5f35b3796acf007b80110493cb8dc5643e711d93efe784e1eff2c95981b6e700\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowPhaseFiveOne.lean.txt\",\"source_sha256\":\"5f35b3796acf007b80110493cb8dc5643e711d93efe784e1eff2c95981b6e700\",\"source_utf8_bytes\":4384,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowPhaseFiveOne.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_phase11_prefix\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_phase11_prefix\",\"UniformCapLeftTailDynamics.returning_phase8_fifth_small_phase11_pins\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOnePhaseElevenPins\",\"provenance\":{\"origin\":{\"commit\":\"f1959a81dae16f64a0881fb4bba065e7c1c724e8\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOnePhaseElevenPins.lean.txt\",\"source_sha256\":\"02561f3677f43bc07c0d762d855089516165d2818ccf84d56c7813870204fdf3\",\"source_utf8_bytes\":11986,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOnePhaseElevenPins.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_seventeen_seventh\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_seventeen_seventh\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhase226FifthPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenWord\",\"P196.UniformCapLeftTailDynamics.RootEightClosingOneEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventeenSeventh\",\"provenance\":{\"origin\":{\"commit\":\"147a932bd6cf11eea7820592f6be1d4221e2422b\",\"complete_source_preserved_in_this_packet\":true,\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-seventeen-seventh-source-20261224\",\"review_commit\":\"967912248445e9dbe1d57d08c22b4d259aaad1c1\",\"source_manifest_sha256\":\"5f4dc34ce40f22646c3f6a6315f3da139dcc35838159e7b75c178b03d9b61483\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventeenSeventh.lean.txt\",\"source_sha256\":\"5942b905b037671dab2e701142e3ba6bb84deddc4c7833a875cc06ee61a7331b\",\"source_utf8_bytes\":6898,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventeenSeventh.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_eighteen_late_ports\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_eighteen_late_ports\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenOpening\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixSmallTwoSixteenPorts\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenLatePorts\",\"provenance\":{\"origin\":{\"commit\":\"58ef800267609d59386637447ee784e67a5da8fd\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/sixth-eighteen-correlated-opening-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixEighteenLatePorts.lean.txt\",\"source_sha256\":\"f0319e084e4267a587618cc6ff6c40f8514970ee54f97d81561f5f56afde02a1\",\"source_utf8_bytes\":4718,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixEighteenLatePorts.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_late_nine_arm\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_late_nine_arm\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowInletOne\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPhaseFiveOne\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLateNineArm\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPhaseFiveOne\"],\"original_completion20_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"bytes\":4657,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"63a4d67ba16b1856af517d09eb6c590604135424\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-late-nine-arm-source-20261224/RootEightClosingSixLateNineArm.lean\",\"sha256\":\"3405c3404d01537c7f617eba8af83085d8df249c7fa65e3dd56ab65b573e75a0\"},\"original_manifest_sha256\":\"37090b1239a4a715c6444c4e21b022c4a8327ec200938aec1001e5d7a4ec6390\",\"original_registry_sha256\":\"d4f7a2845071de7dbf63bc1a42f44a489ae90612c819efb78232b36da0f4c1e9\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"3405c3404d01537c7f617eba8af83085d8df249c7fa65e3dd56ab65b573e75a0\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixLateNineArm.lean.txt\",\"source_sha256\":\"3405c3404d01537c7f617eba8af83085d8df249c7fa65e3dd56ab65b573e75a0\",\"source_utf8_bytes\":4657,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixLateNineArm.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_seventeen_low_rejected\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_seventeen_low_rejected\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_rejected\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOnePhaseElevenPins\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseElevenNineZeroExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightWidthSix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowExclusion\",\"provenance\":{\"origin\":{\"commit\":\"608a54e3b6e326ad55750ebf9d950eaee1f61606\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-low-exclusion-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowExclusion.lean.txt\",\"source_sha256\":\"ee1d2f839c14939a608bff81f71ea6b7ac3ee15b6f8b520f0a5da585dd275536\",\"source_utf8_bytes\":3525,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneLowExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_eighteen_phase9_pairs\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_eighteen_phase9_pairs\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenLatePorts\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineSixteenPairs\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPhaseNinePairs\",\"provenance\":{\"origin\":{\"commit\":\"b265c34d7f7504da24025dbe7827a9fb06967913\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/completion21-tail-review-adoption-20261224/phase9\"},\"scope\":\"new_reviewed_phase9_sixteen_physical_cases_and_scalar_counterexample\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixEighteenPhaseNinePairs.lean.txt\",\"source_sha256\":\"78d709e441c978c613852a8d78679bb59f4a2566c66794d147bdc1513674309c\",\"source_utf8_bytes\":2017,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixEighteenPhaseNinePairs.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase4_one_last_upper\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_thirteen_fourteen_arm\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenOnePins\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLateNineArm\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixThirteenFourteenArm\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenOnePins\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLateNineArm\"],\"original_completion20_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"bytes\":4122,\"commit\":\"6ef14e15e398facafa21a7804b1656baa6df62f1\",\"git_blob_sha\":\"8e71bf5cbb1d6b2b0353024c7e7b7509f638344b\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-thirteen-fourteen-source-20261224/RootEightClosingSixThirteenFourteenArm.lean\",\"sha256\":\"859e1b50f0790525f6a133e575833a64d0dfdd9046764e81104abf48b3c39b58\"},\"original_manifest_sha256\":\"1c462313fd56eb9576969b9f82356bd400bff036a9e5f205e2a3ca68c5df3644\",\"original_registry_sha256\":\"ebcd9e467c5b62a54690d4fe165c6bd436e933cfa91ea3a031c16f14d12b9303\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"859e1b50f0790525f6a133e575833a64d0dfdd9046764e81104abf48b3c39b58\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixThirteenFourteenArm.lean.txt\",\"source_sha256\":\"859e1b50f0790525f6a133e575833a64d0dfdd9046764e81104abf48b3c39b58\",\"source_utf8_bytes\":4122,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixThirteenFourteenArm.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_fourteen_ten_zero_prefix_rejected\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_thirteen_arm\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_thirteen_arm\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenMoving\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixThirteenFourteenArm\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenExclusion\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixThirteenFourteenArm\"],\"original_completion20_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"bytes\":10201,\"commit\":\"e2aeede273901a1929b2b59a5d818ade15df2355\",\"git_blob_sha\":\"944c9973c8b070d58a4598691dd1a95403ba0257\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-fourteen-exclusion-source-20261224/source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenExclusion.lean.txt\",\"sha256\":\"9dffd70aa81a59d159c3c228bdde083c69aacfef070ca328b4f070d07b8ba1e3\"},\"original_manifest_sha256\":\"bac157f4f98aaef5bee05a4795a5206e475fb99cb16ff63f30e4f8c7ad42886c\",\"original_registry_sha256\":\"73dc767782f23a17d845fcaa283e7cb719a5b41184890647bcfc9ed167e2c171\",\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"9dffd70aa81a59d159c3c228bdde083c69aacfef070ca328b4f070d07b8ba1e3\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenExclusion.lean.txt\",\"source_sha256\":\"9dffd70aa81a59d159c3c228bdde083c69aacfef070ca328b4f070d07b8ba1e3\",\"source_utf8_bytes\":10201,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFourteenExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_rejected\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseEightZeroNineFiveExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenExclusion\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveExclusion\",\"provenance\":{\"missing_imports_at_original_attempt\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenExclusion\"],\"original_completion20_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5\",\"original_module_origin\":{\"origin\":{\"commit\":\"dca67b8bb6845e215df5f5e25da3f34f261fdacb\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-twelve-root-exclusion-source-20261224\"},\"scope\":\"new_reviewed_e13_generic_or_same_return_root_exclusion\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_commit\":\"2f4e128f14167f9cb686d6b14a7143e031fc1653\",\"original_source_sha256\":\"4af93caced965bd7c1f38447e5aa9f4a64d7e3e6d27547c8c26300569ed87244\",\"scope\":\"unchanged_original_blocked_target\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixTwelveExclusion.lean.txt\",\"source_sha256\":\"4af93caced965bd7c1f38447e5aa9f4a64d7e3e6d27547c8c26300569ed87244\",\"source_utf8_bytes\":1841,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixTwelveExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase4_six_four_rejected\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_high_rejected\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_high_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourRefined\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFourteenExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOnePhaseFourRestriction\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneHighExclusion\",\"provenance\":{\"origin\":{\"commit\":\"a690d8f5db34704ea2ac732cd53dac70158e59bf\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-complete-exclusion-source-20261224\"},\"scope\":\"new_reviewed_actual_family_or_generic_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneHighExclusion.lean.txt\",\"source_sha256\":\"da1ad616c3801f24994b02631bc99b16a1bb6796437a2dc54873f238547d889f\",\"source_utf8_bytes\":4561,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneHighExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_rejected\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_rejected\",\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_two_four_six\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_two_four_six\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneHighExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightClosingOne\",\"P196.UniformCapLeftTailDynamics.RootEightFifthFinalDomain\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneExclusion\",\"provenance\":{\"origin\":{\"commit\":\"a690d8f5db34704ea2ac732cd53dac70158e59bf\",\"prefix\":\"research/checkpoints/ffba-left-tail-verified52/fifth-one-complete-exclusion-source-20261224\"},\"scope\":\"new_reviewed_same_return_fifth_one_exclusion_and_three_value_alphabet\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneExclusion.lean.txt\",\"source_sha256\":\"9f12571b0fd51a667b60ff9bf090af511b26e45f121c2a913978c8c62f722f74\",\"source_utf8_bytes\":3982,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneExclusion.lean\"}]")

def load_intake():
    path = INTAKE_DIR/"intake_reuse321.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed321 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion21_intake",path)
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
            and s["accepted321_core_sha256"] == intake_adapter.CORE321_SHA
            and s["scope"]["accepted_pairs"] == ACCEPTED_COUNT
            and s["scope"]["new_modules"] == NEW_MODULES
            and s["scope"]["new_endpoint_audits"] == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION"
            and r["pins"]["intake_adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["pins"]["accepted321_core_sha256"] == intake_adapter.CORE321_SHA
            and r["original_evidence"]["gate_sha256"] == PRIOR_GATE_SHA
            and r["pins"]["config_sha256"] == intake_adapter.CONFIG_SHA
            and r["pins"]["original_bindings_sha256"] == "a88662791eaa7ba82a3e48f2441b7abb698145afebe2633d44f9769b2c31efc2",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL110_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["sole_parent"] == "1eb3dda4ab00b9e60a1a86bacf7422e6e7144dc2"
            and b["base_tree"] == "9f69904567c477fe7953bceceaf8db4d2be063b1"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted321_core_sha256"] == intake_adapter.CORE321_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and b["new_registry_roots"] == 4 and b["accepted_direct_dependencies"] == 30
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 110
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 867259
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 110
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
    require(target["schema"] == "p196-source-only-completion21-v1"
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
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 30,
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
    require(set(registry) == {"Completion21"},"Unexpected registry group")
    entry = registry["Completion21"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact54 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact321-completion21-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core321_sha256":intake_adapter.CORE321_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion20_original_bindings_sha256":"a88662791eaa7ba82a3e48f2441b7abb698145afebe2633d44f9769b2c31efc2",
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
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion21_parser")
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

