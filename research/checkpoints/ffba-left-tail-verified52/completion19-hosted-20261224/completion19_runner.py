#!/usr/bin/env python3
"""Reuse exact298; check nineteen pending sources and37 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted298-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "db1eb9da764aeca786f4be73ae50327b7ea5341cb60bb89bdcc3cf89b33f1f03"
INTAKE_REVIEW_SHA = "5403aa9844efb488039ae19bd91a6b8c06acfde49e57230747f9f09e3fcae058"
SOURCE_REVIEW_SHA = "f7687a17aeedeee81aaae3db27870b927051d308e553732823cf245c18627b38"
MANIFEST_SHA = "a897199df1eb7bbb264bdc569ddb13caeb3c2cc605cd841a8732f25a33c2a3c2"
REGISTRY_SHA = "8bf07de8384a0f1fdcef4492b5486e71427eea0bbfb3ac8b86f8d98bbac4afb1"
SOURCE_TREE_BINDING_SHA = "fd8a585927dab4c423ab0379809e9e1ceaecbea91e1a1eb8a312efffac57ec5f"
SOURCE_COMMIT = "432eafcde234d2d123a4999a777f04ae31ede37e"
SOURCE_TREE = "8483d6c7e5175af951be394a0fef687ac3caba24"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion19-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 298,19,37
ACCEPTED_CONTEXT = json.loads("{\"accepted298_core_sha256\":\"ff6b2ba9fd6853d74550e3ce24d2c35e6552df701eb9613367d94ccce2887bd3\",\"completion18\":{\"accepted298_core_sha256\":\"ff6b2ba9fd6853d74550e3ce24d2c35e6552df701eb9613367d94ccce2887bd3\",\"new_original_endpoint_audits\":17,\"new_original_passes\":9,\"original_artifact\":17803468634,\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"previous_accepted_count\":289,\"previous_core_sha256\":\"d5476d2df7fb5e8d82930a5780b5972709ae907f4b91089609fdddf042981c30\",\"whole_original_gate_passed\":false},\"full_older_lineage_path\":\"lineage/completion18_packet/manifest.json\",\"original_bindings_path\":\"completion18_original_bindings.json\",\"original_bindings_sha256\":\"d41222802ea55b1656aa1336088e933745d8f2d92a682a1b55677bed7c114064\"}")
TARGET_SCOPE = json.loads("{\"accepted9_selected\":0,\"additional_reviewed_new_sources\":3,\"new_k0_k1_research_selected\":0,\"previously_blocked_targets\":6,\"prospective7\":7,\"remaining_completion18_targets\":9,\"repaired_actual_failures\":3,\"same_original_returning_family\":true}")
REVIEWED_TARGET_ROWS = json.loads("[{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_closing_seventh\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingOnePrefix\",\"P196.UniformCapLeftTailDynamics.RootEightFifthOneSeventh\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneClosingSeventh\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_receipt_sha256\":\"9d1a8b14de749e0c477efddf316b13871fd2b0bf521519da158f84a53aca9264\",\"original_run\":51674348198,\"original_source_sha256\":\"51d2d6afb3e45bc490d1f65d6324fd790206c1307ebcd6eaeb0df4b29ae90a26\",\"original_status\":\"FAILED_NOT_ACCEPTED\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"reviewed_proof_only_successor\":{\"own_compiler_failure_claimed\":true,\"review_path\":\"reviews/RootEightFifthOneClosingSeventh_delta.json\",\"review_sha256\":\"ea05120fc0bdda17e6cd3e98d7d34eb3061fca73ab8436c751bcb218100c850c\",\"source_sha256\":\"8368471926c2c53ac24382b7cbcf1eb5b09beb7fb6cbe471e65410333dccbb41\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneClosingSeventh.lean.txt\",\"source_sha256\":\"8368471926c2c53ac24382b7cbcf1eb5b09beb7fb6cbe471e65410333dccbb41\",\"source_utf8_bytes\":3886,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneClosingSeventh.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ShiftedNinePrefix.source_zero_target_one\"],\"imports\":[\"P196.N152CarrySeparation.NeutralRunInverse\"],\"module\":\"P196.UniformCapLeftTailDynamics.ShiftedNinePrefix\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_receipt_sha256\":\"ce96253871c2fd28f4f1f1135fbddc6e072b9e7bad3d862fdac91a3a086b4c75\",\"original_run\":51674348198,\"original_source_sha256\":\"a000cfe06edc213853ed869de47beb8c3524cbc9815a69e670d60657da9eb9cc\",\"original_status\":\"FAILED_NOT_ACCEPTED\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"reviewed_proof_only_successor\":{\"own_compiler_failure_claimed\":true,\"review_path\":\"reviews/ShiftedNinePrefix_delta.json\",\"review_sha256\":\"b3c1d5c4f78d50e781b43b8db04411a8460a39fc73e144703d24f810bf43a17f\",\"source_sha256\":\"ae8f89658fcbb398deaba3540cd46369b277f5f5ced374ccf61825baf55eca1b\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/ShiftedNinePrefix.lean.txt\",\"source_sha256\":\"ae8f89658fcbb398deaba3540cd46369b277f5f5ced374ccf61825baf55eca1b\",\"source_utf8_bytes\":4207,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/ShiftedNinePrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_double_high\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_double_high\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEdges\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixObstruction\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_receipt_sha256\":\"15f862be0183fc4bb7267f96fddc0e96c06a75fb69c4116efd9bdf4e52a78264\",\"original_run\":51674348198,\"original_source_sha256\":\"f4b07d8b14a9dc5b08aff1aa0a074f9533cc2684a3bf2db54f744f51550f9f63\",\"original_status\":\"FAILED_NOT_ACCEPTED\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"reviewed_proof_only_successor\":{\"own_compiler_failure_claimed\":true,\"review_path\":\"reviews/RootEightClosingSixDoubleHigh_delta.json\",\"review_sha256\":\"2a1552068583cb0ef13e0e15161f723de346f957bda37b2f400b47cbd7da5d37\",\"source_sha256\":\"45d7dc8599a2f3a0e96c75c8c60b401d9950ded7f22655adb2ccfe6f95fc21cd\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHigh.lean.txt\",\"source_sha256\":\"45d7dc8599a2f3a0e96c75c8c60b401d9950ded7f22655adb2ccfe6f95fc21cd\",\"source_utf8_bytes\":14827,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHigh.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_double_high_root\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_double_high_root\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"original_source_sha256\":\"7435910ab645206fe0ec0ad03c96fbbc068fa250653b8a23bdf4b39938117175\",\"original_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"reviewed_proof_only_successor\":{\"own_compiler_failure_claimed\":false,\"review_path\":\"reviews/RootEightClosingSixDoubleHighEighth_delta.json\",\"review_sha256\":\"5fbd92384888a155ef02fc8a84e925b36e3abc0ee4d4b6bad54bc24d45c4225f\",\"source_sha256\":\"037012a9b222fced4c1f1223fbca6fdb51604d03c9d11439b7c5029beaa0afa8\"},\"scope\":\"preventive_delta_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighEighth.lean.txt\",\"source_sha256\":\"037012a9b222fced4c1f1223fbca6fdb51604d03c9d11439b7c5029beaa0afa8\",\"source_utf8_bytes\":16117,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighEighth.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_next_inlet_zero\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_next_inlet_zero\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighFactor\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighObstruction\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"original_source_sha256\":\"d3d1c16806855c19e7148a7769fc967f97fdb8bd4bbd60b83ac21371fa1c1f5b\",\"original_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"scope\":\"unchanged_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighObstruction.lean.txt\",\"source_sha256\":\"d3d1c16806855c19e7148a7769fc967f97fdb8bd4bbd60b83ac21371fa1c1f5b\",\"source_utf8_bytes\":6516,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighObstruction.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_low_next\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_low_next\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextEdges\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighObstruction\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNext\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"original_source_sha256\":\"d411473d2a93514696a1eae4257982432ed26f6bd4f29a605fb28dc8413f32d8\",\"original_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"scope\":\"unchanged_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixLowNext.lean.txt\",\"source_sha256\":\"d411473d2a93514696a1eae4257982432ed26f6bd4f29a605fb28dc8413f32d8\",\"source_utf8_bytes\":6607,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixLowNext.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_first_inlet_zero\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_first_inlet_zero\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNext\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTwelveThirteen\",\"P196.UniformCapLeftTailDynamics.ShiftedNinePrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"original_source_sha256\":\"8823b3d06093d689778aff1248f5986b98ad4f6dac4abdb76a1bee50674758e4\",\"original_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"scope\":\"unchanged_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixLowNextObstruction.lean.txt\",\"source_sha256\":\"8823b3d06093d689778aff1248f5986b98ad4f6dac4abdb76a1bee50674758e4\",\"source_utf8_bytes\":4007,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixLowNextObstruction.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_seventh_six\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_seventh_six\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNext\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTwelveThirteen\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventhSix\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"original_source_sha256\":\"fb2057ce8610c0e84ca7c3949f8e3a16e04eee8ac65e4c2d76bf3df73a2e3760\",\"original_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"reviewed_proof_only_successor\":{\"own_compiler_failure_claimed\":false,\"review_path\":\"reviews/RootEightClosingSixSeventhSix_delta.json\",\"review_sha256\":\"7b25e2b294e38e265de73fe426a279862be862332cb43be0e08968b3792d62df\",\"source_sha256\":\"079190d84aada1bfe293c16a4b1f3a86260a80a22b803c80f1426e135adbb805\"},\"scope\":\"preventive_delta_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhSix.lean.txt\",\"source_sha256\":\"079190d84aada1bfe293c16a4b1f3a86260a80a22b803c80f1426e135adbb805\",\"source_utf8_bytes\":7971,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhSix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_double_high_relay\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_double_high_relay\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHigh\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixRelayHeads\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighRelay\",\"provenance\":{\"original_gate_sha256\":\"2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715\",\"original_job\":159734195725,\"original_run\":51674348198,\"original_source_sha256\":\"4640620e3adf276e07ff2e238e9189b0e66881295e05f101dc8e9398e507a235\",\"original_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"prior_provenance_path\":\"lineage/completion18_packet/manifest.json\",\"scope\":\"unchanged_previously_blocked\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighRelay.lean.txt\",\"source_sha256\":\"4640620e3adf276e07ff2e238e9189b0e66881295e05f101dc8e9398e507a235\",\"source_utf8_bytes\":5926,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixDoubleHighRelay.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase1_nine_six_low_prefix\",\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase2_eighteen_twelve_prefix\",\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase3_twelve_eleven_prefix\",\"UniformCapLeftTailDynamics.ClosingSixFirstLow.phase4_five_or_six_prefix\"],\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowEdges\",\"provenance\":{\"origin\":{\"commit\":\"fa24cd4c68a6dc97eb0b8a1e3300324df11f2b56\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-prefix-source-20261224/RootEightClosingSixFirstLowEdges.lean.txt\"},\"original_source_sha256\":\"274226fc78e597accb0c086de9e89925a7dad95281a2e5f5a54fda5e4dd72e96\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"complete_actual_prefix_edges\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowEdges.lean.txt\",\"source_sha256\":\"274226fc78e597accb0c086de9e89925a7dad95281a2e5f5a54fda5e4dd72e96\",\"source_utf8_bytes\":11462,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowEdges.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_first_low_prefix\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_first_low_prefix\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowEdges\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveGeneric\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPrefix\",\"provenance\":{\"origin\":{\"commit\":\"fa24cd4c68a6dc97eb0b8a1e3300324df11f2b56\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-prefix-source-20261224/RootEightClosingSixFirstLowPrefix.lean.txt\"},\"original_source_sha256\":\"7e51aa8f3801052c4c0146954012102e938dd2ce1e622ffe86e7d831882bc080\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"same_original_returning_family_consumer\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowPrefix.lean.txt\",\"source_sha256\":\"7e51aa8f3801052c4c0146954012102e938dd2ce1e622ffe86e7d831882bc080\",\"source_utf8_bytes\":7747,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowPrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_nine_ten_carry_cases\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveGeneric\",\"P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen\",\"provenance\":{\"origin\":{\"commit\":\"eab49503a06e6148dcbbb88a8b747e255cb42bcf\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/phase-five-nine-ten-source-20261224/RootEightPhaseFiveNineTen.lean.txt\"},\"original_source_sha256\":\"c41e246bd17327729877857ccca0948a769de98429a8d953865bb44226f3a26f\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"actual_generic_physical_consequence\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveNineTen.lean.txt\",\"source_sha256\":\"c41e246bd17327729877857ccca0948a769de98429a8d953865bb44226f3a26f\",\"source_utf8_bytes\":9200,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveNineTen.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_carry_cases\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_carry_cases\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixLowNextObstruction\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowCarryCases\",\"provenance\":{\"origin\":{\"commit\":\"028fdcabe9d805799503abf920c29960ee8ed287\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/first-low-carry-cases-source-20261224/RootEightClosingSixFirstLowCarryCases.lean.txt\"},\"original_source_sha256\":\"0374ea046c9293d01287dbf796a8079d1004855e10ef612b6cb9dc797a1f553c\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"same_original_returning_family_consumer\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowCarryCases.lean.txt\",\"source_sha256\":\"0374ea046c9293d01287dbf796a8079d1004855e10ef612b6cb9dc797a1f553c\",\"source_utf8_bytes\":5190,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowCarryCases.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseNineOtherArithmetic.late_six_pair\",\"UniformCapLeftTailDynamics.PhaseNineOtherArithmetic.late_nine_pair\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\",\"provenance\":{\"origin\":{\"commit\":\"69ff4f1d7915f0f561125d2e700565d26fb1cb4d\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/phase-nine-other-pairs-source-20261224/RootEightPhaseNineOtherArithmetic.lean.txt\"},\"original_source_sha256\":\"a1f61c3aa22db468fdefbf24ba618645b9ebf18e9ad3ef09cbae7c55285e591f\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"new_conditional_arithmetic\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherArithmetic.lean.txt\",\"source_sha256\":\"a1f61c3aa22db468fdefbf24ba618645b9ebf18e9ad3ef09cbae7c55285e591f\",\"source_utf8_bytes\":1991,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherArithmetic.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase9_six_pair\",\"UniformCapLeftTailDynamics.returning_phase9_nine_pair\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\",\"provenance\":{\"origin\":{\"commit\":\"69ff4f1d7915f0f561125d2e700565d26fb1cb4d\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/phase-nine-other-pairs-source-20261224/RootEightPhaseNineOtherPairs.lean.txt\"},\"original_source_sha256\":\"362653e9d43acb8e7bb84d16b5a4fdbca832e0df613770bd2ff956f07cfb3f66\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"scope\":\"actual_generic_physical_consequence\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherPairs.lean.txt\",\"source_sha256\":\"362653e9d43acb8e7bb84d16b5a4fdbca832e0df613770bd2ff956f07cfb3f66\",\"source_utf8_bytes\":9028,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseNineOtherPairs.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_six_twelve_first_low_zero\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_six_twelve_first_low_zero\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth\",\"P196.UniformCapLeftTailDynamics.RootEightClosingOneArithmetic\",\"Lean.PrivateName\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowZero\",\"provenance\":{\"origin\":{\"commit\":\"4a61920fb9dcce76069bbb405297d50ff6f0f1bb\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/closing-six-first-low-zero-source-20261224/source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowZero.lean.txt\"},\"original_source_sha256\":\"c93db35918659b1eab9a97562ec1cd95c34e110751af2ac505e1604f50448ec1\",\"prospective_packet_commit\":\"95356595055e59096830be25f71b061816ac8730\",\"reviewed_preventive_delta\":{\"kind\":\"CONGRARG_BETA_ONLY\",\"own_failure_claimed\":false,\"review_path\":\"reviews/RootEightClosingSixFirstLowZero_delta.json\",\"review_sha256\":\"7b25e2b294e38e265de73fe426a279862be862332cb43be0e08968b3792d62df\"},\"scope\":\"same_original_returning_family_consumer\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowZero.lean.txt\",\"source_sha256\":\"4963fe2b38ab1ae3ef2cc9d680a37382c67ca141b1abf039376d21fc4e4517bb\",\"source_utf8_bytes\":8094,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightClosingSixFirstLowZero.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_fourteen_nine_rejected\",\"UniformCapLeftTailDynamics.checked_phase5_fourteen_nine_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine\",\"provenance\":{\"origin\":{\"commit\":\"647dc6f7105a0911002046f9d6da90f5587c1df5\",\"directory\":\"phase5-fourteen-nine-namespace-20261224\"},\"scope\":\"generic_actual_phase5_fourteen_nine_exclusion\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveFourteenNine.lean.txt\",\"source_sha256\":\"e3bf6b446f8a9bf9316f8a34e6f1eb2f661c1c02fbb6c15af5ced5480b970331\",\"source_utf8_bytes\":8398,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveFourteenNine.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_left_root_eight_fifth_one_low_carry_one\",\"UniformCapLeftTailDynamics.checked_left_root_eight_fifth_one_low_carry_one\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixLater\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveFourteenNine\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightFifthOneLowPrefixCarry\",\"provenance\":{\"origin\":{\"commit\":\"915ee40cb7d59b78210964c3cb3a95bdac83c777\",\"directory\":\"fifth-one-low-carry-one-source-20261224\"},\"scope\":\"same_actual_fifth_one_low_arm_carry_one\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefixCarry.lean.txt\",\"source_sha256\":\"b704ab6259d4313161a04b85dca2b660874b063cedb6240eb06dd9a213dc8de6\",\"source_utf8_bytes\":3284,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightFifthOneLowPrefixCarry.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase5_nine_ten_phase9_pair\",\"UniformCapLeftTailDynamics.returning_phase5_nine_ten_late_cases\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTen\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherPairs\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTenLate\",\"provenance\":{\"origin\":{\"commit\":\"bd933b0ccebdcd18714d89e210df1cd40fb812d3\",\"directory\":\"phase-five-nine-ten-late-source-20261224\"},\"scope\":\"same_actual_phase5_nine_ten_late_bridge\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFiveNineTenLate.lean.txt\",\"source_sha256\":\"145ed7c1d9061771a52f33f53c3567362468abd0f809d324d47da244bd598c5a\",\"source_utf8_bytes\":6479,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFiveNineTenLate.lean\"}]")

def load_intake():
    path = INTAKE_DIR/"intake_reuse298.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed298 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion19_intake",path)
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
            and s["accepted298_core_sha256"] == intake_adapter.CORE298_SHA
            and s["scope"]["accepted_pairs"] == ACCEPTED_COUNT
            and s["scope"]["new_modules"] == NEW_MODULES
            and s["scope"]["new_endpoint_audits"] == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_SOURCE_AND_INDEPENDENT_DATA_VALIDATION"
            and r["input_pins"]["intake_reuse298.py"]["sha256"] == INTAKE_ADAPTER_SHA
            and r["input_pins"]["accepted298_core.json"]["sha256"] == intake_adapter.CORE298_SHA
            and r["original_gate_sha256"] == PRIOR_GATE_SHA
            and r["input_pins"]["cohort_binding.json"]["sha256"] == intake_adapter.CONFIG_SHA
            and r["input_pins"]["completion18_original_bindings.json"]["sha256"] == "d41222802ea55b1656aa1336088e933745d8f2d92a682a1b55677bed7c114064",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL259_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["sole_parent"] == "3e8a58c120fdc91c4ab15c9b485f76389e4f1328"
            and b["base_tree"] == "67b7096afeab7f7260c4b798437e1914f57d4f06"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted298_core_sha256"] == intake_adapter.CORE298_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and b["new_registry_roots"] == 7 and b["accepted_direct_dependencies"] == 17
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 259
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 2182655
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 259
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
    require(target["schema"] == "p196-source-only-completion19-v1"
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
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 17,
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
    require(set(registry) == {"Completion19"},"Unexpected registry group")
    entry = registry["Completion19"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact37 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact298-completion19-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core298_sha256":intake_adapter.CORE298_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion18_original_bindings_sha256":"d41222802ea55b1656aa1336088e933745d8f2d92a682a1b55677bed7c114064",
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
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion19_parser")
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

