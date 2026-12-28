#!/usr/bin/env python3
"""Bound source-only preparation for repaired Heads over admitted Seam625.
Restores the exact original624 plus accepted Seam input without any proof replay.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-heads-source03-seam625-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-heads-source03-seam625-source-prepare01.yml"
SCHEMA = "e8-heads-source03-seam625-source-prepare-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65"
SOURCE_TREE = "833df7342e067f751eae4d71c38719114c67d91d"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/local_columns02_source_pins.json"
SOURCE_PLAN_SHA = "a1aa9deeb730d2811a4b9fc4adc4db35ae8160965630e56d20ca6845836232a1"
SOURCE_PLAN_BYTES = 277829
BUNDLE_SHA = "79f4610880448862b2eb77835b310028cc62fd48733d2817272fe7611413533d"
BUNDLE_BYTES = 4899842
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
PARTITION_TRANSPORT = "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8"
INTAKE_STATUS = "EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION"
P6 = "research/ci/e8_hosted_native6_wrapper_v1"
MIB = 1048576
LIMITS = {
    "address_space_bytes": 8589934592,
    "cpu_affinity_count": 1,
    "cpu_seconds": 1200,
    "wall_seconds": 1260
}
PARENT = {
    "pairs": 615,
    "source_plan_sha256": "becd910aacde9e42e8d50095a0ea4f68c898116790cd6d4de2e0d62292279a70",
    "intake_receipt_sha256": "a5429fb6976d464acd6d594f43f53a466dbb45988b36e272b10069d09992d48e",
    "modules_sha256": "5924819c47e00376677b0a242f183a72d2ab2a03f645a00d88ba8cbaf2b8f6ae"
}
BASE_ZIP = {
    "bytes": 50903004,
    "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"
}
DELTA_ZIP = {"bytes": 316655631, "sha256": "f169c7c826afe6144f9e8a397608f3689c779d8a4807d62996dbea4fe8f5386b"}
RESULT_ZIP = {"bytes": 26923276, "sha256": "fc06e5f21f383ad52450b489a6a9930f9f84f2e08a865bf1955c1c2024320084"}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "d95cca81b39a7661b143f27768ac86276c29863ba015800fcb07031a6b5841d2"
MASTER = "96027de2b3f96132a7451882bf37636ecf521692cb6c525d583de5e9b0e3f16d"
GATE_MANIFEST = "5e80b372f550917ff204881ba328269dbebc79d01592d9766820b8826f946ecb"
NATIVE_CONTEXT = "bbc6b324038d0ccb378950445b2b432f9e3d065811c3d6e6076117b9d0a34075"
HELPERS = {"base_parts": {"path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py", "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218", "bytes": 3696}, "base_content": {"path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py", "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8", "bytes": 9720}, "delta_parts": {"path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/reassemble_seam625.py", "sha256": "b4ec92d55ff8b1b8fb05bb6a98393d9384c36d80b26f99ab1029865914aa06e7", "bytes": 6090}, "delta_content": {"path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/restore_seam625.py", "sha256": "f70d5b2973d09d7c20b4c95e259165fbee3bf14312a967f861c08bb249c38b93", "bytes": 15491}}
ARTIFACTS = {"base": {"archive": {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}, "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2", "parts_manifest": {"path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json", "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22", "bytes": 2393}}, "delta": {"archive": {"bytes": 316655631, "sha256": "f169c7c826afe6144f9e8a397608f3689c779d8a4807d62996dbea4fe8f5386b"}, "manifest_sha256": "d95cca81b39a7661b143f27768ac86276c29863ba015800fcb07031a6b5841d2", "parts_manifest": {"path": "reports/research/EightSeamAfterLEFT624Intake02/52274167039/original_member_parts/18042703440/packed/intake_delta_content.zip/PARTS.json", "sha256": "3d60902fb07a85e1d2ce867d5d5c6ef599abcb4a4c19c0b387edba6ed9b1e743", "bytes": 32431}, "logical_archive_path": "reports/research/EightSeamAfterLEFT624Intake02/52274167039/original_output/packed/intake_delta_content.zip"}}
SOURCE_BINDING = {
    "base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d",
    "base_tree": "920207a90fd9c0209ec66ab9059bd149e27a532f",
    "commit": "8e23fccf16d0e1326d8f7c7d0a2a8791f3c67d65",
    "tree": "833df7342e067f751eae4d71c38719114c67d91d",
    "bundle": {
        "path": "reports/research/EightLocalColumnsSource/51789822973/original_output/freeze/local_columns02_source.bundle",
        "sha256": "79f4610880448862b2eb77835b310028cc62fd48733d2817272fe7611413533d",
        "bytes": 4899842
    },
    "proof_plan_path": "research/ci/e8_prefix_certificate_recovery/local_columns02_source_pins.json",
    "proof_plan_sha256": "a1aa9deeb730d2811a4b9fc4adc4db35ae8160965630e56d20ca6845836232a1",
    "proof_plan_bytes": 277829
}
ORIGINAL_INTAKE = {"plan": {"path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/SEAM625_SOURCE_PINS.json", "sha256": "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8", "bytes": 3677}, "controller_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
C11 = "research/ci/e8_heads_source03_seam625_source_prepare01_v1"
ACCEPTED = {"intake_receipt_sha256": "708b65b4326653f872db45c1096c6abab8e67bc7659d0bce18811318393e828e", "modules_sha256": "359fe64d666ddd80daaa6cacad9d25dbfe4ea333b7cd99af89ec6c52eba62258", "pairs": 625, "source_plan_sha256": "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8"}
STATIC_INPUTS = {"path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/STATIC_FILES.json", "sha256": "b9e3b55e21bc97d9d1ea8a9852f96a15e7db11ce29f50b08be1b43bbbc90c2dc", "bytes": 4422}
INPUT_CHECKPOINT = "research/checkpoints/e8-heads-source03-seam625-source-prepare01"
STAGING = {"input_checkpoint_prefix": "research/checkpoints/e8-heads-source03-seam625-source-prepare01", "static_inputs": {"path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/STATIC_FILES.json", "sha256": "b9e3b55e21bc97d9d1ea8a9852f96a15e7db11ce29f50b08be1b43bbbc90c2dc", "bytes": 4422}, "source_branch": "e8-native-source/e8-heads-source03-seam625-01", "source_plan_path": "research/ci/e8_prefix_certificate_recovery/heads_source03_seam62501_source_pins.json", "proof_plan": {"path": "research/checkpoints/e8-heads-source03-seam625-source-prepare01/bundle/proof_plan.json", "sha256": "2ac2c7583a71679304d9207574d43593a81e92aa99f1d31d5ece5e4404feb892", "bytes": 296337}, "evidence_copies": [{"bundle_path": "history/CURRENT_SOURCE_PACKET.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/history__CURRENT_SOURCE_PACKET.json", "sha256": "571fa2f696771151e60d9561cb6fd38d450754a870ad75566b8aefcbed0809b3", "bytes": 7218}, {"bundle_path": "specification/CURRENT_SOURCE_API.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/specification__CURRENT_SOURCE_API.json", "sha256": "dece617321d97370abbf4bc54bca8d6548e22ecdc459714904194c587a3051f8", "bytes": 133520}, {"bundle_path": "dependencies/SOURCE_DEPENDENCIES.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/dependencies__SOURCE_DEPENDENCIES.json", "sha256": "4c49f37674cc575f6133710ab56ca3408d5a750cdcd501121a2b0087d029cd67", "bytes": 294900}, {"bundle_path": "reviews/CURRENT_SOURCE_GENUINE.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__CURRENT_SOURCE_GENUINE.json", "sha256": "bdce0c28c5f957da72cb55379b28cf68cf770d597d8c833747143459056ec74e", "bytes": 10198}, {"bundle_path": "reviews/CURRENT_SOURCE_CHECKS.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__CURRENT_SOURCE_CHECKS.json", "sha256": "b86f1a6c41928e3ebd8a93bfdf3c1f7044495a4ef15888e8306de5ec6aeb579e", "bytes": 33231}, {"bundle_path": "reviews/SOURCE_GENUINE_MANIFEST.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__SOURCE_GENUINE_MANIFEST.json", "sha256": "9a206c7b305c1987f3e3c83cc4ffb10cd8954e57f69a2038838edde26dabefcf", "bytes": 9072}, {"bundle_path": "reviews/SOURCE_GENUINE_CUSTODY.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__SOURCE_GENUINE_CUSTODY.json", "sha256": "adb954c74538e1bf632ba1dbe3e839338589c3a417fe86c232686de803905d76", "bytes": 1205}, {"bundle_path": "history/EXACT_SOURCE_INVERSE.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/history__EXACT_SOURCE_INVERSE.json", "sha256": "e740f5d0d48bbc974089caffbe805b8fe87b140f4610f795f3d31505522c5b72", "bytes": 2816}, {"bundle_path": "history/HISTORICAL_SOURCE_DESCRIPTOR.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/history__HISTORICAL_SOURCE_DESCRIPTOR.json", "sha256": "3fb7acc844bba74a6618f4084cddc15977dd73e853e398b47404deb43d112af4", "bytes": 2673}, {"bundle_path": "reviews/ACTUAL_SEAM625_ROOT_ADMISSION.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__ACTUAL_SEAM625_ROOT_ADMISSION.json", "sha256": "875e31f7ae526ca0690ec0f4a930bab096581de636f3a4581b4ad270f9397f2a", "bytes": 11834}, {"bundle_path": "reviews/SEAM_NATIVE_ACCEPTANCE.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__SEAM_NATIVE_ACCEPTANCE.json", "sha256": "609f2506eabcc88f30abf124d4cad35efd5fffbf329925067fd1fafab9f18fb6", "bytes": 11461}, {"bundle_path": "dependencies/CURRENT_REQUIRED102.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/dependencies__CURRENT_REQUIRED102.json", "sha256": "20d545f113807adcc43b806558cac04c15422c8bd0f42661ad78c09dc8becbf1", "bytes": 149389}, {"bundle_path": "dependencies/ORIGINAL_LEFT624_MODULES.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/dependencies__ORIGINAL_LEFT624_MODULES.json", "sha256": "1fe73f71d12a83ec19532f6e30cf6080f4b253ce9b1cc12f2db93a245300b518", "bytes": 1818958}, {"bundle_path": "component/CURRENT_INPUT_CONTRACT.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/component__CURRENT_INPUT_CONTRACT.json", "sha256": "b032b227676311bc35163fd9e5f88d3c2a52f19bf2d4b7161181984333ec3a7d", "bytes": 7356}, {"bundle_path": "specification/HEADS_TARGET_DESCRIPTOR.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/specification__HEADS_TARGET_DESCRIPTOR.json", "sha256": "d7bdd34177ef4898b5fa81830efc336bd2c8fa4f2e33163e65e282c0bc1eef7d", "bytes": 14951}, {"bundle_path": "reviews/CURRENT_SOURCE_ROOT_ADOPTION.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/reviews__CURRENT_SOURCE_ROOT_ADOPTION.json", "sha256": "9b6ed6c98b7c5a50421dcea090ec4cc8f1b9052fcbc1eabef387594958148730", "bytes": 2179}], "actual_metadata": [{"filename": "source_pins.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/actual_input__source_pins.json", "sha256": "9f21ff10793b2f8005df12ca74714242c1327d039c63a4ce2769038fbde70bf8", "bytes": 3677}, {"filename": "intake_receipt.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/actual_input__intake_receipt.json", "sha256": "708b65b4326653f872db45c1096c6abab8e67bc7659d0bce18811318393e828e", "bytes": 573593}, {"filename": "modules.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501/actual_input__modules.json", "sha256": "359fe64d666ddd80daaa6cacad9d25dbfe4ea333b7cd99af89ec6c52eba62258", "bytes": 1822243}], "required_project_dependency_count": 102, "required_project_dependency_names": ["P196.Agent2SaturatedProfile.ExteriorCharge", "P196.Drafts.Agent120NeutralBandCalibration.A120Base", "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate", "P196.Drafts.Agent120NeutralBandCalibration.A120Template", "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge", "P196.LatticeBand.Band", "P196.LatticeBand.Cert", "P196.LatticeBand.Digits", "P196.LatticeBand.Pairs", "P196.LatticeBand.Step", "P196.MovingWall.Cert", "P196.MovingWall.NineWireCore", "P196.MovingWall.Norm", "P196.MovingWall.Step", "P196.N152CarrySeparation.AlternateEntry", "P196.N152CarrySeparation.CarrySeparation", "P196.N152CarrySeparation.NeutralEvenBarrier", "P196.N152CarrySeparation.NeutralRunInverse", "P196.N152CarrySeparation.PhaseSevenCutJoin", "P196.N152CarrySeparation.PhaseSevenRenewalHead", "P196.N152CarrySeparation.PhaseSevenTwelve", "P196.N152CarrySeparation.RenewalPrefixBarrier", "P196.N152CarrySeparation.RepairedEntry", "P196.N152CarrySeparation.RepairedUniform", "P196.N152CarrySeparation.SevenFrameConstruct", "P196.N152CarrySeparation.SevenFrameEntry", "P196.N152CarrySeparation.SevenFrameLiteralBridge", "P196.N152CarrySeparation.TerminalPrefixConstruct", "P196.N152CarrySeparation.TerminalPrefixProduct", "P196.N152CarrySeparation.TraceExit", "P196.N152CarrySeparation.TwoColumnJoin", "P196.N152CarrySeparation.WidthEighteenRepair", "P196.N152CycleLift.Assembly", "P196.N152CycleLift.Lift", "P196.N152CycleLift.Target", "P196.N228CycleLift.Assembly", "P196.N228CycleLift.ClosedAssembly", "P196.N228CycleLift.PhaseReduction", "P196.N228CycleLift.Target", "P196.N76AssemblyMod11.Core", "P196.N76AssemblyMod11.Data", "P196.N76CycleLift.Acceptance", "P196.N76CycleLift.Assembly", "P196.N76CycleLift.BorderBlock00", "P196.N76CycleLift.BorderBlock01", "P196.N76CycleLift.BorderBlock02", "P196.N76CycleLift.BorderBlock03", "P196.N76CycleLift.BorderBlock04", "P196.N76CycleLift.BorderBlock05", "P196.N76CycleLift.BorderBlock06", "P196.N76CycleLift.BorderBlock07", "P196.N76CycleLift.BorderBlock08", "P196.N76CycleLift.BorderBlock09", "P196.N76CycleLift.BorderBlock10", "P196.N76CycleLift.BorderBlock11", "P196.N76CycleLift.BorderBlock12", "P196.N76CycleLift.BorderBlock13", "P196.N76CycleLift.BorderBlock14", "P196.N76CycleLift.BorderBlock15", "P196.N76CycleLift.BorderBlock16", "P196.N76CycleLift.BorderBlock17", "P196.N76CycleLift.BorderBlock18", "P196.N76CycleLift.BorderChecks", "P196.N76CycleLift.BorderData", "P196.N76CycleLift.BorderFacts", "P196.N76CycleLift.Junction", "P196.N76CycleLift.Lift", "P196.N76CycleLift.Normalization", "P196.N76CycleLift.PhaseFacts", "P196.N76CycleLift.VariableAcceptance", "P196.N76CycleLift.VariableLift", "P196.N76CycleLift.VariableWindow", "P196.N76CycleLift.Window", "P196.N76DeterministicSuccessor.WidthControl", "P196.N76LiteralBridge.Adapter", "P196.N76LiteralBridge.PeriodicAdapter", "P196.N76WidthFourExclusion.WidthFourFrames", "P196.NeutralNineCap.EightBulkCutPeriod", "P196.NeutralNineCap.EightBulkCuts", "P196.NeutralNineCap.EightBulkLocalColumns", "P196.NeutralNineCap.EightBulkMass", "P196.NeutralNineCap.EightBulkPeriod", "P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam", "P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts", "P196.NeutralNineCap.EightBulkPrefixLift", "P196.NeutralNineCap.EightBulkPrefixReturn", "P196.NeutralNineCap.EightBulkRotation", "P196.NeutralNineCap.EightBulkTwoColumnGraph", "P196.NeutralNineCap.EightBulkWidth", "P196.NeutralNineCap.FrontierZeroCycle", "P196.P8UniversalPump.Data", "P196.PaperMod11.Words", "P196.PeriodicCapGluing.Core", "P196.RootedAllPhaseMod11.Core", "P196.UniformCapAccounting.Charge", "P196.UniformCapGluing.Collar", "P196.UniformCapGluing.Core", "P196.UniformCapGluing.First228", "P196.UniformCapGluing.Right114", "P196.UniformCapGluing.SixChecker", "P196.V3JunctionClosure.Phases", "P196.V3JunctionClosure.Step"], "accepted_parent_module": "P196.NeutralNineCap.EightBulkLocalColumns", "accepted_parent_source_sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96", "accepted_LEFT_module": "P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts", "accepted_LEFT_input_only": True, "accepted_Seam_module": "P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam", "accepted_Seam_input_only": True, "context_only_Crop_module": "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock", "target_count": 1, "printed_endpoints": 3, "original_bundle_members": 18, "fresh_data_write_count": 21, "fresh_write_count": 30, "original_intake_main_invocations": 0, "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618", "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE", "source_modules": ["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"], "target_order": ["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"], "endpoint_counts": [3], "same_cohort_imports": [], "same_batch_predecessors_require_successful_strict_gates": True, "per_source_project_dependency_counts": {"P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions": 102}, "source_control_bindings": [{"role": "nested_sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_even_local_siblings_v1.py", "sha256": "56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b", "bytes": 55308}, {"role": "nested_sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/even_local_sibling_profile_v1.json", "sha256": "23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f", "bytes": 25057}, {"role": "sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_physical_width_compatible620_v1.py", "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058", "bytes": 65482}, {"role": "sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/physical_width_compatible620_profile_v1.json", "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b", "bytes": 49578}, {"role": "compatible", "path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_scalar_moving_compatible622_v1.py", "sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "bytes": 65768}, {"role": "compatible_profile", "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/scalar_moving_compatible622_profile_v1.json", "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "bytes": 44980}, {"role": "current_seam625_input_and_future_result_intake", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "control_path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py", "sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "bytes": 100759}, {"role": "unchanged_historical_after622_c458", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py", "control_path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_c458_history.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}, {"role": "unchanged_prior_df79_provider", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_df79_history.py", "control_path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_df79_history.py", "sha256": "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55", "bytes": 89911}], "native_result_intake": {"path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "bytes": 100759}, "heads_source": {"path": "source/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean", "git_blob": "abe7ef02df68ac3becf4b86f21830c40ab33d631", "sha256": "f9ccf3d24694c80cffc1514d7fcd31867aba5de663aeb45323735e3c9fc96865", "bytes": 14005}, "source_packet": {"path": "history/CURRENT_SOURCE_PACKET.json", "git_blob": "8293612baffe4ff180c14d5937183404e4ea6bfe", "sha256": "571fa2f696771151e60d9561cb6fd38d450754a870ad75566b8aefcbed0809b3", "bytes": 7218}, "source_api": {"path": "specification/CURRENT_SOURCE_API.json", "git_blob": "0ebaa5fb20d4edcb1cde1eb3d6f7d416a1853f3a", "sha256": "dece617321d97370abbf4bc54bca8d6548e22ecdc459714904194c587a3051f8", "bytes": 133520}, "source_dependencies": {"path": "dependencies/SOURCE_DEPENDENCIES.json", "git_blob": "9fa5a626353a5fd4a65f622d32e7a1ab0b3edd36", "sha256": "4c49f37674cc575f6133710ab56ca3408d5a750cdcd501121a2b0087d029cd67", "bytes": 294900}, "source_review": {"path": "reviews/CURRENT_SOURCE_GENUINE.json", "git_blob": "5bf4037fb96407d13eb18034423acb34fa406ce2", "sha256": "bdce0c28c5f957da72cb55379b28cf68cf770d597d8c833747143459056ec74e", "bytes": 10198}, "source_review_checks": {"path": "reviews/CURRENT_SOURCE_CHECKS.json", "git_blob": "a1189ef550f5cfcdfaaa009b8075bdabb007baec", "sha256": "b86f1a6c41928e3ebd8a93bfdf3c1f7044495a4ef15888e8306de5ec6aeb579e", "bytes": 33231}, "source_author_manifest": {"path": "reviews/SOURCE_GENUINE_MANIFEST.json", "git_blob": "4889d155eec833b00935d59f90cfd73612615e16", "sha256": "9a206c7b305c1987f3e3c83cc4ffb10cd8954e57f69a2038838edde26dabefcf", "bytes": 9072}, "source_author_custody": {"path": "reviews/SOURCE_GENUINE_CUSTODY.json", "git_blob": "9904376bd47c8fc2065b55603af63c1e960ed197", "sha256": "adb954c74538e1bf632ba1dbe3e839338589c3a417fe86c232686de803905d76", "bytes": 1205}, "source_inverse": {"path": "history/EXACT_SOURCE_INVERSE.json", "git_blob": "1e2bf1a7da7ee906a5a7ecf6ed015d879386eec4", "sha256": "e740f5d0d48bbc974089caffbe805b8fe87b140f4610f795f3d31505522c5b72", "bytes": 2816}, "historical_source_descriptor": {"path": "history/HISTORICAL_SOURCE_DESCRIPTOR.json", "git_blob": "1ba1784c92b292bc756ec1a59280e5046c8b883c", "sha256": "3fb7acc844bba74a6618f4084cddc15977dd73e853e398b47404deb43d112af4", "bytes": 2673}, "root_admission": {"path": "reviews/ACTUAL_SEAM625_ROOT_ADMISSION.json", "git_blob": "359cf425e7b10a95d6a9d937945cc745cef30dcf", "sha256": "875e31f7ae526ca0690ec0f4a930bab096581de636f3a4581b4ad270f9397f2a", "bytes": 11834}, "seam_root": {"path": "reviews/SEAM_NATIVE_ACCEPTANCE.json", "git_blob": "51b5d365994868954a793a735523843ecaac8870", "sha256": "609f2506eabcc88f30abf124d4cad35efd5fffbf329925067fd1fafab9f18fb6", "bytes": 11461}, "complete102_binding": {"path": "dependencies/CURRENT_REQUIRED102.json", "git_blob": "1df6003bc0b7cc5d906a249d85dadb9c62cec9d4", "sha256": "20d545f113807adcc43b806558cac04c15422c8bd0f42661ad78c09dc8becbf1", "bytes": 149389}, "parent624_authority": {"path": "dependencies/ORIGINAL_LEFT624_MODULES.json", "git_blob": "41f661881b9791e2e72a6c7957541d1d94966520", "sha256": "1fe73f71d12a83ec19532f6e30cf6080f4b253ce9b1cc12f2db93a245300b518", "bytes": 1818958}, "input_bindings": {"path": "component/CURRENT_INPUT_CONTRACT.json", "git_blob": "552c0f1f3f9a7914201c2259dd60cde08d9222b0", "sha256": "b032b227676311bc35163fd9e5f88d3c2a52f19bf2d4b7161181984333ec3a7d", "bytes": 7356}, "closed_source_descriptor": {"path": "specification/HEADS_TARGET_DESCRIPTOR.json", "git_blob": "eccadc00d3dda9f829d5182f84d4d05af97c9c84", "sha256": "d7bdd34177ef4898b5fa81830efc336bd2c8fa4f2e33163e65e282c0bc1eef7d", "bytes": 14951}, "source_root_adoption": {"path": "reviews/CURRENT_SOURCE_ROOT_ADOPTION.json", "git_blob": "e227b44b1dad7bc6b53a4292d673cc3741cbca92", "sha256": "9b6ed6c98b7c5a50421dcea090ec4cc8f1b9052fcbc1eabef387594958148730", "bytes": 2179}}
BUNDLE_BINDINGS = [{"path": "bundle/component/CURRENT_INPUT_CONTRACT.json", "sha256": "b032b227676311bc35163fd9e5f88d3c2a52f19bf2d4b7161181984333ec3a7d", "bytes": 7356}, {"path": "bundle/dependencies/CURRENT_REQUIRED102.json", "sha256": "20d545f113807adcc43b806558cac04c15422c8bd0f42661ad78c09dc8becbf1", "bytes": 149389}, {"path": "bundle/dependencies/ORIGINAL_LEFT624_MODULES.json", "sha256": "1fe73f71d12a83ec19532f6e30cf6080f4b253ce9b1cc12f2db93a245300b518", "bytes": 1818958}, {"path": "bundle/dependencies/SOURCE_DEPENDENCIES.json", "sha256": "4c49f37674cc575f6133710ab56ca3408d5a750cdcd501121a2b0087d029cd67", "bytes": 294900}, {"path": "bundle/history/CURRENT_SOURCE_PACKET.json", "sha256": "571fa2f696771151e60d9561cb6fd38d450754a870ad75566b8aefcbed0809b3", "bytes": 7218}, {"path": "bundle/history/EXACT_SOURCE_INVERSE.json", "sha256": "e740f5d0d48bbc974089caffbe805b8fe87b140f4610f795f3d31505522c5b72", "bytes": 2816}, {"path": "bundle/history/HISTORICAL_SOURCE_DESCRIPTOR.json", "sha256": "3fb7acc844bba74a6618f4084cddc15977dd73e853e398b47404deb43d112af4", "bytes": 2673}, {"path": "bundle/proof_plan.json", "sha256": "2ac2c7583a71679304d9207574d43593a81e92aa99f1d31d5ece5e4404feb892", "bytes": 296337}, {"path": "bundle/reviews/ACTUAL_SEAM625_ROOT_ADMISSION.json", "sha256": "875e31f7ae526ca0690ec0f4a930bab096581de636f3a4581b4ad270f9397f2a", "bytes": 11834}, {"path": "bundle/reviews/CURRENT_SOURCE_CHECKS.json", "sha256": "b86f1a6c41928e3ebd8a93bfdf3c1f7044495a4ef15888e8306de5ec6aeb579e", "bytes": 33231}, {"path": "bundle/reviews/CURRENT_SOURCE_GENUINE.json", "sha256": "bdce0c28c5f957da72cb55379b28cf68cf770d597d8c833747143459056ec74e", "bytes": 10198}, {"path": "bundle/reviews/CURRENT_SOURCE_ROOT_ADOPTION.json", "sha256": "9b6ed6c98b7c5a50421dcea090ec4cc8f1b9052fcbc1eabef387594958148730", "bytes": 2179}, {"path": "bundle/reviews/SEAM_NATIVE_ACCEPTANCE.json", "sha256": "609f2506eabcc88f30abf124d4cad35efd5fffbf329925067fd1fafab9f18fb6", "bytes": 11461}, {"path": "bundle/reviews/SOURCE_GENUINE_CUSTODY.json", "sha256": "adb954c74538e1bf632ba1dbe3e839338589c3a417fe86c232686de803905d76", "bytes": 1205}, {"path": "bundle/reviews/SOURCE_GENUINE_MANIFEST.json", "sha256": "9a206c7b305c1987f3e3c83cc4ffb10cd8954e57f69a2038838edde26dabefcf", "bytes": 9072}, {"path": "bundle/source/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean", "sha256": "f9ccf3d24694c80cffc1514d7fcd31867aba5de663aeb45323735e3c9fc96865", "bytes": 14005}, {"path": "bundle/specification/CURRENT_SOURCE_API.json", "sha256": "dece617321d97370abbf4bc54bca8d6548e22ecdc459714904194c587a3051f8", "bytes": 133520}, {"path": "bundle/specification/HEADS_TARGET_DESCRIPTOR.json", "sha256": "d7bdd34177ef4898b5fa81830efc336bd2c8fa4f2e33163e65e282c0bc1eef7d", "bytes": 14951}]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/heads_source03_seam62501_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/heads_source03_seam62501"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-heads-source03-seam625-01"
COHORT_ID = "heads-source03-seam62501"
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]
TARGET_BINDINGS = {"P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions": {"module": "P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions", "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPhaseSevenSeamHeadRestrictions.lean", "sha256": "f9ccf3d24694c80cffc1514d7fcd31867aba5de663aeb45323735e3c9fc96865", "bytes": 14005, "imports": ["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"], "endpoints": ["NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_six_second_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_lower_bound", "NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions.returning_phase_eight_first_cap_odd_of_nine_entry"], "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE", "definition_only": False, "options": ["set_option autoImplicit false", "set_option Elab.async false", "set_option maxHeartbeats 4000000", "set_option maxRecDepth 1000"], "new_mathematical_credit": True}}
EXPECTED_COUNTS = {"modules": 1, "restoration_modules": 0, "new_proof_modules": 1, "literal_data_modules": 0, "printed_endpoints": 3, "restored_endpoints": 0, "new_endpoints": 3}
EXPECTED_SCOPE = {"graph_query": False, "reused_pairs": 625, "accepted_sources_repeated": False, "accepted_sources_recompiled": False, "accepted_sources_replayed": False, "source_only": True, "new_sources_uncompiled": True, "mathematical_acceptance_claimed": False, "literal_modules": 0, "proof_modules": 1, "printed_endpoints": 3, "endpoint_counts": [3], "accepted_dependency_count": 102, "original_dependency_count": 100, "per_source_dependency_counts": {"P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions": 102}, "same_cohort_imports": [], "requires_LocalColumns": True, "pending_external_source_dependencies": [], "all_mathematical_premises_preserved": True, "original196_to_e8_bridge_proved": False, "P196_status": "UNDECIDED", "native_consumer_dispatch_source_closed": True, "accepted_Crop_dependency_count": 0, "requires_accepted_Crop": False, "preserved_Crop_context_only": True, "accepted_LEFT_dependency_count": 1, "requires_accepted_LEFT": True, "accepted_Seam_dependency_count": 1, "requires_accepted_Seam": True, "actual_seam625_bound": True}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "staging", "limits"}

INPUT_VALIDATOR_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_VALIDATOR_SHA = "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd"
INPUT_PROFILE = {
    "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
    "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
    "bytes": 44980
}
INPUT_PLAN_VALUE = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "status": "ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN", "transport_artifact": {"bytes": 26165913, "sha256": "561d1dc53ea344b2e7d7aca226fe236385af47aaf116cdafd773e3b426c1882e", "gate_prefix": "gate", "gate_manifest": "gate/artifact_files.json", "gate_manifest_sha256": "5452cf48c24987ed4d214d3146b5b5b997733058a81530c63e6201d6b89651f5", "gate_manifest_entries": 1787, "execution_sha256": "db117eff10326a4531ae0ec302f60275ab2532aaf3dd69a50b097a72f0b8aa3e", "source_plan_sha256": "41223209a9fe1993a06263f65413eb93b08b33c8e6b012354bf4ff0592603399", "master_status": "failed", "source_commit": "1e6e20ed104b27a5ab38200f06ca4b4589b4a1cb", "baseline_intake_prefix": None, "baseline_intake_receipt_sha256": "8330e33f6063b75725a5765a25bcd5b833586bd418b91e93240c4ebed14af8a8", "baseline_modules_sha256": "1fe73f71d12a83ec19532f6e30cf6080f4b253ce9b1cc12f2db93a245300b518", "baseline_pair_count": 624, "accepted_target_order": ["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"], "accepted_targets": {"P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam": {"source_sha256": "ee063ebc5b0a0c82d3d4ebfdc60ed29b8b2fd3248dfc17a43482f8d71c48a1c7", "object_sha256": "d99706e339ec850326f254898293c76a4521df20c23eb6c2332cbcd98bbd7672", "receipt_sha256": "b95dd98ac788eb0d2212d97ea0bc58504dd89f033233f69a6dc2a63709b6584b"}}, "accepted_pair_count": 625, "execution_mode": "native", "native_run_id": "e8-native-fixed-carry624-seam_heads-52231191277", "source_tree": "966b392b1dd92735f8afd145b89680b4096ea609", "native_context_sha256": "5e071419eabe54be37a2283318e1d2fcc7c0a33708e045592c751576c8aa6b64", "baseline_source_plan_sha256": "eefbf9202c514eba621591e5fd97ccfdbabea65e3f3de630e79f2bbca398bc20", "native_source_packet": {"prefix": "native_source", "manifest_sha256": "64e537202cc4ea20c216bb9f45acd496dfb38765e914369288dbe06eeb4f8905", "manifest_bytes": 532933, "bundle_sha256": "6c1f86ad9dbba2f4324cca2234821ba597ec976692d023b5282945ecbe2c5429", "bundle_bytes": 5544730, "delta_sha256": "c39f556e3bd82385200ab29eae77fc92b73ef2f3e4d7f9d9642f45ea0c9766dd", "delta_bytes": 13150194}}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
EXPECTED_BASE620 = {
    "pairs": 620,
    "source_plan_sha256": "1f8b84dfa06a34d6d7a5a9fd2dff1f6e5a61f45d08d6ac1f1f013fb139f663df",
    "intake_receipt_sha256": "f456983472da3510597ac974b84e3c96945a895963880739742a93d4cee33149",
    "modules_sha256": "49416e618d23c50b1f70684e09784704011c78d32714c6e6f255a2c3b15a9130"
}
EXPECTED_SCALAR618 = {
    "pairs": 618,
    "source_plan_sha256": "3155e0cc5bb771ba7f8ac24899caa2acb27b500ff93c069acb258f051ebf0cae",
    "intake_receipt_sha256": "e0102bcf5b23fa4c16c8f5cb7b12d5a0f30b43e2c6f6a4ec2f1f67aa0391220d",
    "modules_sha256": "f203ab8706a2a3225b5a6c31a239db36802bb6de5e519161201a87cb54d826f6"
}
ORIGINAL_RUNTIME = {
    "lean_release": "leanprover/lean4:v4.19.0",
    "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
    "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "checker_repository": "https://github.com/leanprover/lean4checker"
}
ORIGINAL_NATIVE_LIMITS = {
    "cpu_affinity_count": 1,
    "threads": 1,
    "address_space_bytes": 8589934592,
    "proof_action_cpu_seconds": 1200,
    "proof_action_wall_seconds": 1210,
    "native_attempt_is_fresh": True
}
NATIVE_RESULT_INTAKE = {"path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "bytes": 100759}
SOURCE_CONTROL_BINDINGS = [{"role": "nested_sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_even_local_siblings_v1.py", "sha256": "56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b", "bytes": 55308}, {"role": "nested_sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/even_local_sibling_profile_v1.json", "sha256": "23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f", "bytes": 25057}, {"role": "sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_physical_width_compatible620_v1.py", "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058", "bytes": 65482}, {"role": "sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/physical_width_compatible620_profile_v1.json", "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b", "bytes": 49578}, {"role": "compatible", "path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_scalar_moving_compatible622_v1.py", "sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "bytes": 65768}, {"role": "compatible_profile", "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/scalar_moving_compatible622_profile_v1.json", "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "bytes": 44980}, {"role": "current_seam625_input_and_future_result_intake", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "control_path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py", "sha256": "782c3f9d14f5e268dea7545cfb4caf7370e79fd90397372b510dbbe3577af8cd", "bytes": 100759}, {"role": "unchanged_historical_after622_c458", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py", "control_path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_c458_history.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}, {"role": "unchanged_prior_df79_provider", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_df79_history.py", "control_path": "research/ci/e8_heads_source03_seam625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_df79_history.py", "sha256": "e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55", "bytes": 89911}]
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


def resource_limits():
    global DEADLINE
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
    DEADLINE = time.monotonic() + LIMITS["wall_seconds"]
    def timeout(signum, frame):
        signal.setitimer(signal.ITIMER_REAL, 0)
        raise TimeoutError("Metadata phase wall limit")
    signal.signal(signal.SIGALRM, timeout)
    signal.signal(signal.SIGTERM, timeout)
    signal.signal(signal.SIGINT, timeout)
    signal.setitimer(signal.ITIMER_REAL, LIMITS["wall_seconds"])


def command(c, label, argv, cwd, timeout=180):
    need(re.fullmatch(r"[a-z][a-z0-9_-]{0,79}", label), "Invalid command label")
    prefix = c["evidence"] / (c["phase"] + "-" + label)
    started = time.monotonic()
    record = {"argv": [str(x) for x in argv], "cwd": str(cwd), "status": "STARTED"}
    write_json(prefix.with_suffix(".started.json"), record)
    child = None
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
                child.wait(timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait(timeout=5)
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
    changed = git_status(c, label + "-clean")
    if commit != SOURCE:
        need(changed == {}, "Source checkout is not clean")
        return
    allowed = {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS}
    need(changed == {} or changed == allowed, "Source differs outside the fixed new validator controls")
    if changed:
        for item in SOURCE_CONTROL_BINDINGS:
            pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})


def install_input_controls(c):
    check_source(c, "before-fixed622-controls")
    need(git_status(c, "fixed622-controls-fresh") == {}, "Preserve an existing source overlay")
    for item in SOURCE_CONTROL_BINDINGS:
        source = pinned(c["controls"], {"path": item["control_path"],
            "sha256": item["sha256"], "bytes": item["bytes"]})
        copy_file(source, c["source_repo"] / relative(item["path"]))
    check_source(c, "fixed622-controls-installed")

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
        need(repo == controls / "e8-heads-source03-seam625-checkout", "Unexpected nested source checkout")
    pp = Path(a.plan).absolute()
    need(pp.is_relative_to(controls), "Plan must be inside controls checkout")
    need(sha(regular(controls, pp.relative_to(controls).as_posix())) == digest(a.plan_sha256),
         "Wrapper plan mismatch")
    p = read_json(pp)
    need(set(p) == PLAN_KEYS and p["schema"] == SCHEMA and p["binding_status"] == "FROZEN_READY",
         "Unexpected plan schema or state")
    for key, value in (("repository", REPO), ("branch", BRANCH), ("workflow_path", WORKFLOW),
            ("helpers", HELPERS), ("artifacts", ARTIFACTS), ("source", SOURCE_BINDING),
            ("original_intake", ORIGINAL_INTAKE), ("accepted_input", ACCEPTED),
            ("staging", STAGING), ("limits", LIMITS)):
        need(p[key] == value, "Fixed binding mismatch: " + key)
    need(p["runner"]["path"] == C11 + "/hosted_primitive_two_prepare.py", "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    need(all(isinstance(ACCEPTED[key], str) and re.fullmatch(r"[0-9a-f]{64}", ACCEPTED[key])
             for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256")) and
         all(type(item["bytes"]) is int and item["bytes"] > 0 and
             isinstance(item["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
             for item in STAGING["actual_metadata"]), "Actual distinct Seam625 bindings remain unclosed")
    need(isinstance(NATIVE_RESULT_INTAKE, dict) and
         set(NATIVE_RESULT_INTAKE) == {"path", "sha256", "bytes"} and
         isinstance(NATIVE_RESULT_INTAKE["path"], str) and
         isinstance(NATIVE_RESULT_INTAKE["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", NATIVE_RESULT_INTAKE["sha256"]) and
         type(NATIVE_RESULT_INTAKE["bytes"]) is int and NATIVE_RESULT_INTAKE["bytes"] > 0,
         "Current distinct Seam625 native-result dispatch remains unbound")
    need(len(SOURCE_CONTROL_BINDINGS) == 9 and
         len({item["path"] for item in SOURCE_CONTROL_BINDINGS}) == 9 and
         all(isinstance(item["path"], str) and isinstance(item["sha256"], str) and
             re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) and
             type(item["bytes"]) is int and item["bytes"] > 0
             for item in SOURCE_CONTROL_BINDINGS), "Fixed control installation is unbound")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(controls, {"path": item["control_path"], "sha256": item["sha256"], "bytes": item["bytes"]})
    for binding in HELPERS.values():
        pinned(controls, binding)
    for item in ARTIFACTS.values():
        pinned(controls, item["parts_manifest"])
    pinned(controls, SOURCE_BINDING["bundle"])
    pinned(controls, ORIGINAL_INTAKE["plan"])
    static = validate_static(controls)
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF_NAME") == BRANCH,
         "Wrong workflow repository or branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only original attempt is permitted")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_JOB") == "two-primitive-source-prepare", "Wrong workflow event or job")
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
        for name in ("inputs", "accepted_seam625", "input_bundle", "freeze"):
            need(not os.path.lexists(root / name), "Preserve previous phase output")
        (root / "inputs").mkdir()
        write_json(evidence / "RUNNER_CONTEXT.json", identity)
    else:
        need(read_json(regular(root, "evidence/RUNNER_CONTEXT.json")) == identity,
             "Missing or different original runner context")
    return {"controls": controls, "source_repo": repo, "root": root, "static": static,
            "evidence": evidence, "context": identity, "plan": p, "phase": a.phase}

def first_attempt(c):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, request, fp, code, message, headers, newurl):
            return None
    token = os.environ.pop("GH_TOKEN", None)
    need(isinstance(token, str) and token, "Restore requires authorized read-only API token")
    opener = urllib.request.build_opener(NoRedirect())
    def api(label, suffix):
        request = urllib.request.Request("https://api.github.com/repos/" + REPO + suffix,
            headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                     "User-Agent": "e8-crop-mixed-end-lap-source-prepare01", "X-GitHub-Api-Version": "2022-11-28"})
        observation = {"api_path": "/repos/" + REPO + suffix, "http_status": None,
                       "status": "STARTED", "response_body": None}
        record_path = c["evidence"] / (label + ".metadata.json")
        write_json(record_path, observation)
        try:
            with opener.open(request, timeout=min(30, remaining())) as response:
                observation["http_status"] = response.status
                need(response.status == 200, "GitHub metadata response failed")
                raw = response.read(2 * MIB + 1)
            need(len(raw) <= 2 * MIB, "GitHub metadata size bound")
            body = c["evidence"] / (label + ".response.json")
            with body.open("xb") as stream:
                stream.write(raw)
                stream.flush(); os.fsync(stream.fileno())
            observation.update(status="RESPONSE_PRESERVED_BEFORE_GUARD",
                response_body={"path": body.name, "bytes": len(raw), "sha256": sha(body)})
            write_json(record_path, observation, replace=True)
            return json.loads(raw, object_pairs_hook=unique, parse_constant=reject_constant)
        except urllib.error.HTTPError as error:
            observation.update(status="HTTP_REQUEST_REJECTED", http_status=error.code,
                               error_type=type(error).__name__)
            write_json(record_path, observation, replace=True)
            raise RuntimeError("GitHub metadata request rejected: " + observation["api_path"] +
                               " HTTP " + str(error.code)) from None
        except urllib.error.URLError as error:
            observation.update(status="HTTP_TRANSPORT_FAILED", error_type=type(error).__name__)
            write_json(record_path, observation, replace=True)
            raise RuntimeError("GitHub metadata transport failed: " + observation["api_path"]) from None
        except BaseException as error:
            observation.update(status="METADATA_READ_FAILED", error_type=type(error).__name__)
            write_json(record_path, observation, replace=True)
            raise
    ctx = c["context"]["context"]
    current = api("first-attempt-current-run", "/actions/runs/" + ctx["run_id"])
    need(str(current["id"]) == ctx["run_id"] and current["head_sha"] == ctx["workflow_source_commit"],
         "Actual run identity differs")
    need(current["head_branch"] == BRANCH and current["run_attempt"] == 1 and current["path"] == WORKFLOW,
         "Actual workflow identity differs")
    runs = api("first-attempt-branch-runs", "/actions/workflows/" + str(current["workflow_id"]) +
               "/runs?branch=" + urllib.parse.quote(BRANCH, safe="") + "&per_page=100")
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
         "Original recovered API requires a nonshallow source object graph")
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
    need(old["runner_sha256"] == NEW_GATE and old["intake_sha256"] == B00 and
         old["utility_sha256"] == UTILITY and old["native_input"] == PARENT and
         old["target_order"] == [STAGING["accepted_parent_module"]] and
         old["target_counts"]["printed_endpoints"] == 2 and
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258},
         "Original LocalColumns control/input mismatch")


def intake_plan(c):
    path = pinned(c["controls"], ORIGINAL_INTAKE["plan"])
    plan = read_json(path)
    need(plan == INPUT_PLAN_VALUE and sha(path) == ACCEPTED["source_plan_sha256"],
         "Actual distinct Seam625 source plan differs from the admitted original")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    need(plan["schema"] == "e8-native-passed-prefix-intake-plan-v1" and
         plan["status"] == "ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN" and
         plan["intake_path"] == INPUT_VALIDATOR_PATH and
         plan["intake_sha256"] == INPUT_VALIDATOR_SHA and
         plan["utility_sha256"] == UTILITY and plan["legacy_intake_sha256"] == LEGACY,
         "Current Seam625 validator or original ancestor controls differ")
    need(plan["runtime"] == ORIGINAL_RUNTIME and plan["limits"] == ORIGINAL_NATIVE_LIMITS,
         "Original runtime or proof limits changed")
    return path, plan


def base_arguments(c):
    return ["--base-archive", str(c["root"] / "inputs/base243.zip"),
        "--base-archive-bytes", str(BASE_ZIP["bytes"]), "--base-archive-sha256", BASE_ZIP["sha256"],
        "--base-manifest-sha256", BASE_MANIFEST,
        "--base-helper", str(pinned(c["controls"], HELPERS["base_content"])),
        "--base-helper-sha256", BASE_HELPER]


def original_recovered(c, accepted):
    path, plan = intake_plan(c)
    actual = accepted_metadata(c)
    helper_path = regular(c["source_repo"], plan["intake_path"])
    spec = importlib.util.spec_from_file_location("current10d_seam625_original_contexts", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": INPUT_VALIDATOR_SHA, "input": str(accepted), "context": c["context"],
         "actual_input": actual, "original_intake_main_invocations": 0})
    try:
        os.chdir(c["source_repo"])
        with (c["evidence"] / "original-recovered.stdout.log").open("x") as out, \
             (c["evidence"] / "original-recovered.stderr.log").open("x") as err, \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            spec.loader.exec_module(helper)
            old_plan = helper.read_json(accepted / "source_pins.json")
            utility = helper.utility(c["source_repo"], old_plan)
            recovered = helper.recovered(accepted, old_plan, utility)
        need(len(recovered["modules"]) == 625 and
             sha(recovered["receipt_path"]) == ACCEPTED["intake_receipt_sha256"],
             "Original admitted Seam625 existing-input validation mismatch")
        need(accepted_metadata(c) == actual, "Original Seam625 metadata changed during validation")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": INPUT_VALIDATOR_SHA, "accepted_input": actual,
             "input": str(accepted), "context": c["context"], "proof_actions": 0,
             "original_intake_main_invocations": 0, "original_receipts_rewritten": False,
             "original624_and_accepted_Seam_contexts_preserved": True})
    finally:
        os.chdir(cwd)

def restore(c):
    first_attempt(c)
    base_item = ARTIFACTS["base"]
    command(c, "base-parts", [sys.executable, str(pinned(c["controls"], HELPERS["base_parts"])),
        "--manifest", str(pinned(c["controls"], base_item["parts_manifest"])),
        "--manifest-sha256", base_item["parts_manifest"]["sha256"],
        "--output", str(c["root"] / "inputs/base243.zip"),
        "--receipt", str(c["evidence"] / "base-parts.json")], c["controls"], 90)
    exact_archive(c["root"] / "inputs/base243.zip", BASE_ZIP)
    delta_item = ARTIFACTS["delta"]
    delta = c["controls"] / relative(delta_item["logical_archive_path"])
    need(delta == delta.resolve() and not os.path.lexists(delta), "Preserve previous reconstructed delta")
    delta.parent.mkdir(parents=True, exist_ok=True)
    need(delta.parent == delta.parent.resolve() and not delta.parent.is_symlink(), "Aliased delta parent")
    command(c, "delta-parts", [sys.executable, str(pinned(c["controls"], HELPERS["delta_parts"])),
        "--repository-root", str(c["controls"]),
        "--manifest", str(pinned(c["controls"], delta_item["parts_manifest"])),
        "--manifest-sha256", delta_item["parts_manifest"]["sha256"],
        "--output", str(delta), "--receipt", str(c["evidence"] / "delta-parts.json")], c["controls"], 90)
    exact_archive(delta, DELTA_ZIP)
    exact_native_bundle(c)
    install_input_controls(c)
    intake_plan(c)
    command(c, "restore_seam625", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "625",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted_seam625")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted_seam625/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == PARTITION_TRANSPORT,
         "Original exact Seam625 delta restore failed")
    original_recovered(c, c["root"] / "accepted_seam625/intake")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", dict(ACCEPTED))
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ADMITTED_Seam625_RESTORED", "accepted_input": ACCEPTED,
            "current10d_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# No result_archive, intake main, result packer or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-heads-source03-seam625-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 18 and
         manifest["bundle_files"] == BUNDLE_BINDINGS and len(manifest["maintenance_files"]) == 4,
         "Fixed source input scope differs")
    files = {}
    for rows, root, prefix in (
            (manifest["bundle_files"], controls / INPUT_CHECKPOINT, "bundle/"),
            (manifest["maintenance_files"], controls / C11, "static/maintenance/")):
        listed = set()
        for item in rows:
            need(item["path"].startswith(prefix) and item["path"] not in files,
                 "Duplicate or escaped static input")
            files[item["path"]] = pinned(root, item)
            listed.add(item["path"])
        observed = set()
        for path in (root / prefix).rglob("*"):
            need(not path.is_symlink() and path == path.resolve(), "Aliased static input")
            if path.is_file():
                observed.add(path.relative_to(root).as_posix())
            else:
                need(path.is_dir(), "Unsupported static path type")
        need(observed == listed, "Incomplete static input inventory")
    need(sum(item["bytes"] for item in manifest["bundle_files"]) == manifest["bundle_bytes"],
         "Closed input byte total differs")
    need(files["bundle/proof_plan.json"] == pinned(controls, STAGING["proof_plan"]),
         "Closed source-plan template differs")
    return files

def copy_file(source, destination):
    source, destination = Path(source), Path(destination)
    need(source == source.resolve() and stat.S_ISREG(source.lstat().st_mode), "Copy source must be regular")
    need(not os.path.lexists(destination) and destination == destination.resolve(), "Copy destination not fresh")
    before = {"sha256": sha(source), "bytes": source.stat().st_size}
    destination.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, destination.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing, MIB)
        outgoing.flush(); os.fsync(outgoing.fileno())
    need(source.stat().st_size == destination.stat().st_size == before["bytes"] and
         sha(source) == sha(destination) == before["sha256"], "Copy byte readback failed")
    return before


def inventory(root, max_files=4096, max_bytes=256 * MIB):
    need(root.is_dir() and root == root.resolve(), "Canonical inventory root required")
    rows, total = [], 0
    for path in sorted(root.rglob("*")):
        need(path == path.resolve() and not path.is_symlink(), "Inventory path alias")
        if path.is_dir():
            continue
        need(stat.S_ISREG(path.lstat().st_mode), "Unsupported inventory path type")
        name = relative(path.relative_to(root).as_posix()).as_posix()
        total += path.stat().st_size
        need(len(rows) < max_files and total <= max_bytes, "Owned source inventory bound exceeded")
        rows.append({"path": name, "sha256": sha(path), "bytes": path.stat().st_size})
    return rows


def accepted_metadata(c):
    root = c["root"] / "accepted_seam625/intake"
    keys = {"source_pins.json": "source_plan_sha256",
            "intake_receipt.json": "intake_receipt_sha256", "modules.json": "modules_sha256"}
    for item in STAGING["actual_metadata"]:
        need(item["filename"] in keys and item["sha256"] == ACCEPTED[keys[item["filename"]]],
             "Actual metadata descriptor differs")
        pinned(root, {"path": item["filename"], "sha256": item["sha256"], "bytes": item["bytes"]})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 625,
         "Original admitted Seam625 metadata differs")
    need(receipt["accepted_target_count"] == 1 and receipt["reused_existing_pair_count"] == 624 and
         receipt["parent_master_status"] == "failed" and
         receipt["parent_intake_receipt_sha256"] ==
         "8330e33f6063b75725a5765a25bcd5b833586bd418b91e93240c4ebed14af8a8" and
         receipt["all_original_bytes_unchanged"] is True and
         receipt["ancestor_extraction_required"] is False and
         receipt["unaccepted_objects_preserved_but_excluded"] == {},
         "The exact original624 plus accepted Seam-only ancestry differs")
    need(not any(key in receipt for key in ("master", "chain_length", "completed_targets", "workflow_run")),
         "Synthetic native master or rebased serial chain is forbidden")
    need(receipt["source_plan_sha256"] == ACCEPTED["source_plan_sha256"] and
         receipt["modules_sha256"] == ACCEPTED["modules_sha256"] and
         receipt["new_mathematical_results_in_this_intake"] == 0,
         "Original metadata receipt binding differs")
    need(all(receipt[key] == 0 for key in ("compilers_invoked", "checkers_invoked", "graph_queries_invoked")),
         "Unexpected original intake proof action")
    return dict(ACCEPTED)

def build_actual_specification(c):
    bundle = c["root"] / "input_bundle"
    need(not os.path.lexists(bundle), "Preserve previous exact source bundle")
    bundle.mkdir()
    for name, source in c["static"].items():
        if name.startswith("bundle/"):
            copy_file(source, bundle / relative(name[len("bundle/"):]))
    expected = [{**item, "path": item["path"][len("bundle/"):]} for item in BUNDLE_BINDINGS]
    need(sorted(inventory(bundle), key=lambda item: item["path"]) ==
         sorted(expected, key=lambda item: item["path"]), "Exact 18-input copy readback differs")
    plan = read_json(regular(bundle, "proof_plan.json"))
    need(sha(bundle / "proof_plan.json") == STAGING["proof_plan"]["sha256"] and
         (bundle / "proof_plan.json").stat().st_size == STAGING["proof_plan"]["bytes"],
         "Closed source-plan bytes differ")
    return bundle, plan

def scoped_endpoints(text, expected, literal=False):
    ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
    ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
    assert len(ns) == 1 and ends == ns
    active, resolved = None, []
    for line in text.splitlines():
        begin = re.fullmatch(r"\s*namespace\s+([A-Za-z0-9_.]+)\s*", line)
        end = re.fullmatch(r"\s*end\s+([A-Za-z0-9_.]+)\s*", line)
        printed = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*", line)
        if begin:
            assert active is None
            active = begin[1]
        elif end:
            assert active == end[1]
            active = None
        elif printed:
            assert active == ns[0]
            name = printed[1] if "." in printed[1] else active+"."+printed[1]
            assert name.startswith(active+".")
            assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",name[len(active)+1:])
            resolved.append(name)
        elif re.match(r"^\s*#print\b",line):
            raise ValueError("Unsupported endpoint print")
    assert active is None and resolved == expected
    assert len(set(resolved)) == len(resolved)
    assert (len(resolved) == 0) is literal
def validate_primitive_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual Seam625 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Crop_native_required_result_intake",
               "heads_source03_seam625_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed repaired Heads source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Seam625 validator differs")
    need(new["historical_Crop_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Crop native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 625, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Seam625 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["heads_source03_seam625_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SEAM625_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 102 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 100 and stage["accepted_crop_count"] == 0 and
         stage["accepted_LEFT_count"] == stage["accepted_Seam_count"] == 1 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] == [] and
         stage["endpoint_counts"] == [3] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all102_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_API"] == STAGING["source_api"] and
         stage["actual_input_admission"] == STAGING["root_admission"],
         "Exact accepted102 and single pending target binding differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, api, deps, history = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_api",
         "source_dependencies", "historical_source_descriptor"))
    need(specification["schema"] == "p196.e8.heads-source03-seam625-runtime-source-descriptor.v1" and
         specification["status"] == "EXACT_SOURCE_GENUINE_REUSED_ACTUAL_SEAM625_BOUND_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 1 and
         specification["scope"]["target_count"] == 1 and
         specification["scope"]["endpoint_count"] == 3 and
         specification["scope"]["endpoint_counts"] == [3] and
         specification["scope"]["union_dependency_count"] == 102 and
         specification["scope"]["original_dependency_count"] == 100 and
         specification["scope"]["accepted_Crop_required_count"] == 0 and
         specification["scope"]["preserved_Crop_count"] == 1 and
         specification["scope"]["accepted_LEFT_count"] == specification["scope"]["accepted_Seam_count"] == 1 and
         specification["scope"]["pending_external_source_dependencies"] ==
         specification["scope"]["same_cohort_imports"] == [] and
         all(specification["scope"][key] is False for key in
             ("LEFT_recompile", "LEFT_replay", "Seam_recompile", "Seam_replay")) and
         specification["historical_source_descriptor"] == text_pin("historical_source_descriptor") and
         specification["historical_pending_fields_preserved"] is True and
         specification["source_change_count"] == 2 and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed single-source descriptor or exact102 scope differs")
    need(peer["schema"] == "p196.e8.heads-source03-two-region-genuine-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         peer["current_complete_interface"] == specification["source_api"] == text_pin("source_api") and
         peer["historical_dependencies"] == specification["source_dependencies"] == text_pin("source_dependencies") and
         peer["exact_delta"] == specification["source_inverse"] == text_pin("source_inverse") and
         peer["source"] == text_pin("heads_source") and peer["passed"] == 391 and peer["failed"] == 0 and
         peer["blockers"] == peer["source_changes_requested"] == peer["interface_changes_requested"] == [] and
         peer["native_acceptance"] is None and
         peer["actual_source03_plan"] is peer["actual_source03_bundle"] is peer["actual_source03_object"] is None and
         peer["new_accepted_modules"] == peer["new_accepted_endpoints"] == 0 and
         all(peer["actions"][key] == 0 for key in ("compiler", "checker", "original", "ownlog",
                                                  "opaque_body", "LOCAL_source_GET", "ref")) and
         peer["checks"] == specification["current_source_checks"] == text_pin("source_review_checks") and
         specification["current_source_review"] == text_pin("source_review"),
         "Exact genuine SOURCE03 repair authority differs")
    peer_checks = bound("source_review_checks")
    need(peer_checks["schema"] == "p196.e8.heads-source03-independent-source-checks.v1" and
         peer_checks["status"] == "PASS_EXACT_SOURCE03_REPAIR_UNCOMPILED" and
         peer_checks["passed"] == len(peer_checks["checks"]) == 391 and peer_checks["failed"] == 0 and
         peer_checks["failures"] == [] and peer_checks["headers_unchanged"] == 7 and
         peer_checks["public_types_unchanged"] == 3 and peer_checks["whole_bodies_unchanged"] == 5 and
         peer_checks["supplier_bodies_reused"] == 48 and peer_checks["private_aliases_unchanged"] == 7 and
         peer_checks["accepted_required_records"] == 102 and
         all(len(item) == 2 and item[1] is True for item in peer_checks["checks"]),
         "Closed SOURCE03 complete source-interface checks differ")
    author_custody = bound("source_author_custody")
    need(author_custody["schema"] == "p196.e8.heads-source03-genuine-custody.v1" and
         author_custody["status"] == "CLOSED_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         author_custody["manifest"] == specification["source_manifest"] == text_pin("source_author_manifest") and
         author_custody["source"] == peer["source"] and
         author_custody["report"] == text_pin("source_review") and
         author_custody["checks"] == text_pin("source_review_checks") and
         author_custody["current_complete_interface"] == text_pin("source_api") and
         specification["source_custody"] == text_pin("source_author_custody") and
         author_custody["source_changes_requested"] == [] and author_custody["new_kernel_credit"] == 0,
         "Complete current genuine source custody differs")
    need(packet["schema"] == "p196.e8.heads-source03-genuine-complete-handoff.v1" and
         packet["status"] == "FULL_CLOSED_PASS_SOURCE03_UNCOMPILED" and
         packet["source"] == text_pin("heads_source") and
         packet["report"] == text_pin("source_review") and
         packet["checks"] == text_pin("source_review_checks") and
         packet["interface"] == text_pin("source_api") and
         packet["manifest"] == text_pin("source_author_manifest") and
         packet["custody"] == text_pin("source_author_custody") and
         specification["source_packet"] == text_pin("source_packet") and
         packet["passed"] == 391 and packet["unchanged_headers"] == 7 and
         packet["unchanged_public_types"] == 3 and packet["unchanged_complete_bodies"] == 5 and
         packet["changed_proof_bodies"] == 2 and packet["unchanged_private_aliases"] == 7 and
         packet["unchanged_complete_supplier_bodies"] == 48 and packet["accepted_required_records"] == 102 and
         packet["source_changes_requested"] == [] and
         packet["actual_source03_freeze"] is packet["native_acceptance"] is None,
         "Complete current source genuine handoff differs")
    adoption = bound("source_root_adoption")
    need(adoption["schema"] == "p196.e8.heads-source03-root-source-adoption.v1" and
         adoption["status"] == "SOURCE03_GENUINE_REVIEW_ADOPTED_UNCOMPILED" and
         adoption["source"] == text_pin("heads_source") and
         adoption["current_API"] == text_pin("source_api") and
         adoption["report"] == text_pin("source_review") and
         adoption["peer"] == text_pin("source_packet") and
         adoption["manifest"] == text_pin("source_author_manifest") and
         adoption["custody"] == text_pin("source_author_custody") and
         adoption["repair_contract"] == text_pin("source_inverse") and
         adoption["actual_failed_source"] == peer["historical_source02"] and
         adoption["actual_failed_strict_log"] == peer["actual_strict_log"] and
         adoption["independent_passed"] == 391 and adoption["accepted_required_records"] == 102 and
         adoption["unchanged_public_types"] == 3 and adoption["new_kernel_credit"] == 0 and
         adoption["source_changes_requested"] == [] and
         adoption["actual_source03_freeze"] is adoption["native_acceptance"] is None and
         specification["source_root_adoption"] == text_pin("source_root_adoption"),
         "Exact root adoption of current SOURCE03 differs")
    need(api["schema"] == "p196.e8.heads-source03-independent-complete-interface.v1" and
         api["status"] == "SOURCE03_REVIEW_INTERFACE_UNCOMPILED" and
         api["module"] == TARGET_ORDER[0] and api["source"] == text_pin("heads_source") and
         api["public_endpoint_count"] == 3 and api["declaration_count"] == 7 and
         api["historical_API"] == peer["historical_API"] and
         api["historical_dependency_document"] == text_pin("source_dependencies") and
         api["source_delta"] == text_pin("source_inverse") and api["unchanged_public_types"] is True and
         api["native_acceptance"] is api["source03_actual_freeze"] is None and
         api["current_input"]["actualSeam625"] == text_pin("root_admission") and
         api["current_input"]["required102"] == text_pin("complete102_binding") and
         api["current_input"]["logical_dependencies_unchanged"] is True and
         deps["schema"] == "p196.e8.seam-heads-source02.complete-dependencies.v1" and
         deps["target"]["source"] == peer["historical_source02"] and
         deps["accepted_record_count"] == len(deps["complete_accepted_records"]) == 101 and
         len(deps["original100_records"]) == 100 and deps["logical_count"] == 103 and
         deps["required_external_logical_count"] == 102 and
         deps["required_external_accepted_count"] == 101 and deps["required_external_pending_count"] == 1 and
         deps["accepted_object_union_created"] is False,
         "Complete current interface or preserved historical logical inventory differs")
    admission, seam_root, bindings, complete, parent624 = (bound(key) for key in
        ("root_admission", "seam_root", "input_bindings", "complete102_binding", "parent624_authority"))
    seam = STAGING["accepted_Seam_module"]
    need(admission["schema"] == "e8-seam-on-left-actual625-admission-v1" and
         admission["status"] == "ACCEPTED_ACTUAL625_EXACT_LEFT624_PLUS_PREVIOUSLY_ACCEPTED_SEAM" and
         admission["actual"]["pairs"] == 625 and admission["parent"]["pairs"] == 624 and
         admission["actual"]["complete_parent_records_unchanged"] == 624 and
         admission["actual"]["added_module"] == seam and
         admission["actual"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["actual"]["required102"] == text_pin("complete102_binding") and
         admission["actual"]["accepted_theorem_root"] == text_pin("seam_root") and
         admission["verification"]["semantic_failed"] == 0 and
         admission["verification"]["all_parent_records_exact"] is True and
         admission["verification"]["full_new_native_provenance_preserved"] is True and
         admission["verification"]["failed_siblings_excluded"] is True and
         admission["mathematical_credit"]["new_kernel_modules"] ==
         admission["mathematical_credit"]["new_endpoints"] == 0 and
         bindings["input"] == ACCEPTED and bindings["actual_admission"] ==
         specification["root_admission"] == text_pin("root_admission") and
         bindings["required102"] == specification["required102"] == text_pin("complete102_binding") and
         bindings["parent_map"] == admission["parent"]["map"] == text_pin("parent624_authority") and
         bindings["no_input_union"] is True and bindings["no_accepted_proof_repetition"] is True and
         bindings["target_order"] == TARGET_ORDER and bindings["endpoint_counts"] == [3] and
         bindings["required_accepted_count"] == 102 and bindings["current_required_Crop_count"] == 0 and
         bindings["current_required_LEFT_count"] == bindings["current_required_Seam_count"] == 1 and
         bindings["actual_new_source_freeze"] is None and
         specification["input_contract"] == text_pin("input_bindings"),
         "Exact actual Seam625 input admission differs")
    need(seam_root["schema"] == "p196.e8.seam-native01-root-semantic-acceptance.v1" and
         seam_root["status"] == "ACCEPTED_STRICT_SAME_OBJECT_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_SEAM_ONLY" and
         seam_root["module"] == seam and seam_root["accepted_module_count"] == 1 and
         seam_root["accepted_endpoint_count"] == len(seam_root["endpoints"]) == 3 and
         seam_root["source"] == deps["pending_Seam"]["source"] and
         seam_root["source"] == bindings["accepted_Seam_source"] and
         seam_root["object"] == bindings["accepted_Seam_object"] and
         specification["current_Seam_acceptance"] == bindings["accepted_Seam_native_root"] == text_pin("seam_root") and
         peer["accepted_input"]["root"] == text_pin("root_admission") and
         peer["accepted_input"]["required102"] == text_pin("complete102_binding") and
         peer["accepted_input"]["map"] == api["current_input"]["map"] == admission["actual"]["map"] and
         peer["accepted_input"]["pairs"] == 625 and peer["accepted_input"]["required_records"] == 102 and
         peer["accepted_input"]["all_record_equality"] is True and
         peer["accepted_input"]["no_provider_recompile"] is peer["accepted_input"]["no_provider_replay"] is True and
         seam not in TARGET_BINDINGS and STAGING["accepted_Seam_input_only"] is True,
         "Accepted Seam proof authority or historical input-only boundary differs")
    accepted_root = c["root"] / "accepted_seam625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and len(parent624) == 624 and
         set(accepted) - set(parent624) == {seam} and
         all(accepted.get(name) == record for name, record in parent624.items()) and
         not set(TARGET_ORDER) & set(accepted),
         "Original624 preservation, Seam sole addition or target exclusion differs")
    need(complete["schema"] == "e8-seam-on-left-current-required102-v1" and
         complete["record_count"] == len(complete["records"]) == 102 and
         complete["actual_map"] == admission["actual"]["map"] and
         complete["added_accepted_module"] == seam and complete["accepted_native_root"] == text_pin("seam_root") and
         complete["original_required101"] == deps["exact_required101_authority"] and
         complete["future_target_order"] == [] and complete["future_targets_compiled"] is False and
         complete["new_input_union_inferred"] is False and
         set(complete["records"]) == set(deps["complete_accepted_records"]) | {seam} and
         all(complete["records"][name] == record for name, record in deps["complete_accepted_records"].items()) and
         all(complete["records"][name] == record for name, record in deps["original100_records"].items()),
         "Complete102 records do not extend the exact original101")
    for name, record in complete["records"].items():
        need(accepted.get(name) == record, "Complete accepted record changed: " + name)
    record = accepted[seam]
    need(record == admission["actual"]["added_complete_record"] == bindings["accepted_Seam_complete_record"] and
         record["source_sha256"] == seam_root["source"]["sha256"] and
         record["object_sha256"] == seam_root["object"]["sha256"] and
         record["imports"] == deps["pending_Seam"]["imports"] and
         record["endpoints"] == deps["pending_Seam"]["endpoints"] ==
         [item["name"] for item in seam_root["endpoints"]],
         "Accepted Seam complete source/object/provenance identity differs")
    for kind in ("source", "object"):
        pinned(accepted_root / "payload",
            {"path": record[kind], "sha256": record[kind + "_sha256"], "bytes": seam_root[kind]["bytes"]})
    texts = {}
    for position, original in enumerate(specification["targets"]):
        name, target = TARGET_ORDER[position], TARGET_BINDINGS[TARGET_ORDER[position]]
        source_api = api
        source_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}
        old_target = history["targets"][position]
        need(original["module"] == source_api["module"] == deps["target"]["module"] == name and
             source_pin == source_api["source"] == peer["source"] == packet["source"] and
             deps["target"]["source"] == peer["historical_source02"] and
             all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             all(original[key] == old_target[key] for key in
                 ("module", "path", "imports", "endpoints", "options", "classification", "definition_only")) and
             {key: old_target[key] for key in ("git_blob", "sha256", "bytes")} == peer["historical_source02"] and
             original["actual_acceptance"] is False and target["new_mathematical_credit"] is True and
             source_api["imports"] == target["imports"] == deps["target"]["imports"] and
             original["pending_same_cohort"] == [] and
             history["target_count"] == 1 and history["endpoint_count"] == 3 and
             history["source_API"] == source_api["historical_API"] == peer["historical_API"] and
             history["dependencies"] == text_pin("source_dependencies") and
             history["accepted_prerequisite_record_count"] == 101 and
             history["pending_prerequisite_modules"] == [seam] and
             history["recompile_accepted_or_first_Seam_prefix"] is False and
             history["replay_accepted_or_first_Seam_prefix"] is False,
             "Fixed repaired-source descriptor or historical ancestor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        texts[name] = text
        need(all(ord(char) <= 65535 for char in text), "Unexpected UTF16 coordinate width")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need(len(source_api["declarations"]) == 7 and
             len(source_api["public_types"]) == 3 and
             [item["name"] for item in source_api["public_types"]] ==
             source_api["printed_endpoints"] == target["endpoints"] and
             [item["type"] for item in source_api["public_types"]] ==
             [item["source_header"] for item in original["intended_types"]] and
             [item["type_pin"] for item in source_api["public_types"]] ==
             [item["statement_pin"] for item in original["intended_types"]],
             "Exact declaration inventory or complete public statement differs")
        for item in source_api["declarations"]:
            need(0 <= item["start_utf16"] <= item["type_end_utf16"] <= item["end_utf16"] <= len(text) and
                 text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
                 item["definition"].startswith(item["header"]) and text.count(item["definition"]) == 1,
                 "Complete source declaration header/body differs")
        for item in source_api["public_types"]:
            need(text[item["start_utf16"]:item["type_end_utf16"]] == item["type"] and
                 item["type_end_utf16"] <= item["end_utf16"] <= len(text),
                 "Complete public type coordinates differ")
        suppliers = {}
        for item in source_api["supplier_source_files"]:
            source_pin = {key: item[key] for key in ("git_blob", "sha256", "bytes")}
            candidates = [module for module, row in accepted.items() if row["source_sha256"] == source_pin["sha256"]]
            need(len(candidates) == 1 and item["role"] not in suppliers, "Supplier source identity is not unique")
            module = candidates[0]
            row = accepted[module]
            source_path = pinned(accepted_root / "payload",
                {"path": row["source"], "sha256": row["source_sha256"], "bytes": source_pin["bytes"]})
            source_text = source_path.read_text(encoding="utf-8")
            suppliers[item["role"]] = (module, source_pin, source_text)
        need(len(suppliers) == 10 and len(source_api["complete_supplier_declarations"]) == 48,
             "Complete supplier inventory differs")
        for item in source_api["complete_supplier_declarations"]:
            module, source_pin, provider = suppliers[item["role"]]
            need(item["source"] == source_pin and provider.count(item["definition"]) == 1 and
                 item["definition"].startswith(item["header"]) and
                 0 <= item["start_utf16"] <= item["type_end_utf16"] <= item["end_utf16"] <= len(provider) and
                 provider[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 provider[item["start_utf16"]:item["type_end_utf16"]] == item["header"],
                 "Complete exact supplier declaration differs")
        need(len(source_api["private_aliases"]) == 7, "Private alias inventory differs")
        for item in source_api["private_aliases"]:
            candidates = [value for value in suppliers.values() if value[1] == item["source"]]
            need(len(candidates) == 1, "Private alias supplier source is not unique")
            module, source_pin, provider = candidates[0]
            owners = [row for row in source_api["complete_supplier_declarations"]
                      if row["source"] == source_pin and row["qualified_name"] == item["target"]]
            need(len(owners) == 1 and owners[0]["private"] is True and
                 owners[0]["header"] == item["supplier_header"] and
                 owners[0]["definition"] == item["supplier_definition"] and
                 owners[0]["header_pin"] == item["supplier_header_pin"] and
                 owners[0]["definition_pin"] == item["supplier_definition_pin"] and
                 text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text.count(item["definition"]) == 1 and item["source"] == source_pin and item["module"] == module and
                 re.search(r'macro "' + re.escape(item["token"]) + r'" : term =>\s+pure \(Lean.mkIdent \(Lean.mkPrivateNameCore\s+' +
                           re.escape(chr(96) + module) + r'\s+' + re.escape(chr(96) + item["target"]) + r'\)\)', item["definition"]),
                 "Exact bound private alias differs")
    seen, per_source = set(), {}
    positions = {name: index for index, name in enumerate(TARGET_ORDER)}
    observed_edges = []
    for name in TARGET_ORDER:
        local_seen, local_pending = set(), set()
        def local_visit(child):
            if child in TARGET_BINDINGS:
                need(positions[child] < positions[name], "Same-cohort imports require an earlier pending target")
                if child in local_pending:
                    return
                local_pending.add(child)
                for dependency in TARGET_BINDINGS[child]["imports"]:
                    need(dependency.startswith("P196."), "Unexpected standard same-cohort dependency")
                    local_visit(dependency)
                return
            need(child in accepted, "External dependency must be an original accepted project module")
            if child in local_seen:
                return
            local_seen.add(child)
            for dependency in accepted[child]["imports"]:
                if dependency.startswith("P196."):
                    local_visit(dependency)
        direct_internal = []
        for child in TARGET_BINDINGS[name]["imports"]:
            need(child.startswith("P196."), "No standard direct import is allowed")
            if child in TARGET_BINDINGS:
                direct_internal.append(child)
            local_visit(child)
        if direct_internal:
            observed_edges.append({"module": name, "imports": direct_internal})
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(local_pending == set(descriptor["pending_same_cohort"]) == set() and
             sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"] == 102,
             "Per-source exact accepted ancestor closure differs")
        seen.update(local_seen)
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] == [] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 102,
         "Exact accepted102 closure and no pending edge differ")
    need(STAGING["accepted_LEFT_module"] in seen and STAGING["accepted_Seam_module"] in seen and
         STAGING["context_only_Crop_module"] not in seen and
         STAGING["context_only_Crop_module"] in accepted,
         "Required102 must be original100 plus LEFT and Seam, with Crop preserved context-only")
    old_parent = old["modules"][STAGING["accepted_parent_module"]]
    need(old_parent["sha256"] == accepted[STAGING["accepted_parent_module"]]["source_sha256"] ==
         STAGING["accepted_parent_source_sha256"], "Accepted LocalColumns source differs")
    for item in list(old["modules"].values()) + old["evidence"] + old["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    for path, key in ((new["runner_path"], "runner_sha256"), (new["intake_path"], "intake_sha256"),
                      (new["utility_path"], "utility_sha256")):
        need(sha(regular(c["source_repo"], path)) == new[key], "Exact control bytes changed")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    pinned(c["source_repo"], NATIVE_RESULT_INTAKE)
    return {name: accepted[name] for name in sorted(seen)}

def prepare(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ADMITTED_Seam625_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual Seam625 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, plan = build_actual_specification(c)
    dependencies = validate_primitive_plan(c, bundle, plan)
    prepared = [(TARGET_BINDINGS[name]["path"],
                 regular(bundle, "source/" + name.replace(".", "/") + ".lean")) for name in TARGET_ORDER]
    prepared.append((NEW_PLAN, regular(bundle, "proof_plan.json")))
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted_seam625/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 21, "Exact fresh data-write scope differs")
    for path, _ in prepared:
        destination = c["source_repo"] / relative(path)
        need(not os.path.lexists(destination), "Preserve every existing source or evidence destination: " + path)
    object_root = c["root"] / "accepted_seam625/intake/payload"
    for name in TARGET_ORDER:
        object_path = object_root / relative("lib/" + name.replace(".", "/") + ".olean")
        need(not os.path.lexists(object_path), "New target object already exists in the accepted input: " + name)
    writes = []
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
        writes.append({key: item[key] for key in ("path", "sha256", "bytes")})
        writes[-1]["replaced_original_sha256"] = None
    for path, source in prepared:
        binding = copy_file(source, c["source_repo"] / relative(path))
        writes.append({"path": path, **binding, "replaced_original_sha256": None})
    need(len(writes) == len({item["path"] for item in writes}) == STAGING["fresh_write_count"] == 30,
         "Exact complete control/source write scope differs")
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-heads-source03-seam625-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 1, "selected_endpoint_count": 3,
        "accepted_dependency_count": len(dependencies),
        "accepted_dependency_bindings": dependencies, "all_accepted_source_files_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invoked": False, "checker_invoked": False,
        "intake_main_invoked": False, "predicate_evaluated": False, "catalog_invoked": False,
        "git_mutation": False, "source_commit_or_context_created": False,
        "new_acceptance_claimed": False})
    checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original Seam625 metadata changed while staging")
    return {"status": "HEADS_SOURCE03_SEAM625_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 1, "printed_endpoints": 3, "required_project_dependencies": 102,
        "acceptance_claimed": False}

def git_status(c, label):
    raw = git(c, label, ["status", "--porcelain=v1", "-z", "--untracked-files=all"])
    items = {}
    for text in raw.split("\0"):
        if not text:
            continue
        need(len(text) >= 4 and text[2] == " ", "Unsupported Git status record")
        code, name = text[:2], relative(text[3:]).as_posix()
        need(code in ("??", " M", "A ", "M ") and name not in items, "Unexpected Git change type")
        items[name] = code
    return items


def checked_staging(c, label, catalog_paths=()):
    record = read_json(regular(c["root"], "evidence/staging/STAGING_REVIEW.json"))
    need(record["schema"] == "e8-heads-source03-seam625-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed repaired Heads scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 3 and
         record["accepted_dependency_count"] == 102, "Source preservation or scope differs")
    for key in ("compiler_invoked", "checker_invoked", "intake_main_invoked", "predicate_evaluated",
                "catalog_invoked", "git_mutation", "source_commit_or_context_created", "new_acceptance_claimed"):
        need(record[key] is False, "Unexpected staging action: " + key)
    bundle = c["root"] / "input_bundle"
    expected = [{**item, "path": item["path"][len("bundle/"):]} for item in BUNDLE_BINDINGS]
    need(sorted(inventory(bundle), key=lambda item: item["path"]) ==
         sorted(expected, key=lambda item: item["path"]), "Exact source input bundle changed")
    need(record["source_input_plan_sha256"] == STAGING["proof_plan"]["sha256"] and
         set(record["source_plan_outputs"]) == {COHORT_ID}, "Unexpected source-plan output scope")
    output = record["source_plan_outputs"][COHORT_ID]
    path = pinned(c["source_repo"], output)
    need(output == {"path": NEW_PLAN, "sha256": STAGING["proof_plan"]["sha256"],
                    "bytes": STAGING["proof_plan"]["bytes"]}, "Closed source-plan bytes changed")
    plan = read_json(path)
    dependencies = validate_primitive_plan(c, bundle, plan)
    need(record["accepted_dependency_bindings"] == dependencies, "Required original pair metadata changed")
    expected_writes = [{key: item[key] for key in ("path", "sha256", "bytes")}
                       for item in SOURCE_CONTROL_BINDINGS]
    expected_writes += [{key: TARGET_BINDINGS[name][key] for key in ("path", "sha256", "bytes")}
                        for name in TARGET_ORDER]
    expected_writes.append({"path": NEW_PLAN, "sha256": output["sha256"], "bytes": output["bytes"]})
    expected_writes += [{"path": item["path"], "sha256": item["sha256"], "bytes": item["bytes"]}
                       for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    expected_writes = [{**item, "replaced_original_sha256": None} for item in expected_writes]
    need(record["writes"] == expected_writes, "Fresh source/evidence write ledger changed")
    writes = {}
    for item in record["writes"]:
        need(item["path"] not in writes and item["replaced_original_sha256"] is None,
             "Duplicate or preexisting-source replacement")
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
        need(item["path"].startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/")),
             "Source preparation wrote outside fixed scope")
        writes[item["path"]] = item
    need({name for name in writes if name.startswith(SOURCE_PREFIX + "/")} == {TARGET_BINDINGS[name]["path"] for name in TARGET_ORDER},
         "Unselected source was written")
    for item in plan["evidence"] + plan["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == SOURCE and
         git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == SOURCE_TREE,
         "Source checkout moved before authorized freeze")
    need(git(c, label + "-index", ["diff", "--cached", "--name-only", "-z"]) == "",
         "Unexpected staged changes before freeze")
    changes = git_status(c, label + "-status")
    need(set(writes).issubset(changes) and set(changes).issubset(set(writes) | set(catalog_paths)),
         "Unexpected or missing working-tree change")
    for name, code in changes.items():
        expected = " M" if name in catalog_paths else "??"
        need(code == expected, "Unexpected tracked change or index mutation: " + name)
    return record, plan

def catalog_outputs(c):
    source = regular(c["source_repo"], "tools/research_catalog.py")
    need(sha(source) == CATALOG_SHA and sha(regular(c["source_repo"], "tools/verify.py")) == VERIFY_SHA,
         "Original source-validation tools changed")
    tree = ast.parse(source.read_text(encoding="utf-8"))
    nodes = [node.value for node in tree.body if isinstance(node, ast.Assign) and
             any(isinstance(target, ast.Name) and target.id == "OUTPUTS" for target in node.targets)]
    need(len(nodes) == 1, "Original research_catalog.OUTPUTS is not unique")
    outputs = ast.literal_eval(nodes[0])
    need(isinstance(outputs, tuple) and len(outputs) == len(set(outputs)) == 12 and
         all(isinstance(name, str) and name.startswith("docs/") for name in outputs),
         "Unexpected original catalog output interface")
    for name in outputs:
        relative(name)
    return outputs


def limited_source_command(c, label, arguments, memory_bytes):
    need(memory_bytes in (512 * MIB, 2 * 1024**3), "Unexpected source-maintenance memory bound")
    # This fixed launcher changes only the child address-space limit. The driver
    # and original metadata tools retain their original 8 GiB hard limit.
    code = ("import os,resource,sys; "
            "resource.setrlimit(resource.RLIMIT_AS,(int(sys.argv[1]),)*2); "
            "os.environ['MALLOC_ARENA_MAX']='1'; "
            "os.execv(sys.executable,[sys.executable]+sys.argv[2:])")
    return command(c, label, [sys.executable, "-c", code, str(memory_bytes), *arguments],
                   c["source_repo"], LIMITS["wall_seconds"])


def reuse_maintenance_tests(c):
    need(git(c, "tools-tree", ["rev-parse", SOURCE + ":tools"]).strip() == TOOLS_TREE,
         "Original tools tree differs from historical104 tests")
    need(git(c, "tools-diff", ["diff", "--name-only", SOURCE, "--", "tools"]) == "",
         "Working tools differ from historical104 tests")
    prefix = "static/maintenance/"
    original = c["static"][prefix + "reused-original-maintenance-tests.receipt.json"]
    out = c["static"][prefix + "reused-original-maintenance-tests.stdout.log"]
    err = c["static"][prefix + "reused-original-maintenance-tests.stderr.log"]
    historical = c["static"][prefix + "maintenance-tests-reuse.receipt.json"]
    receipt, reused = read_json(original), read_json(historical)
    need(sha(original) == "7fc31b9784bbb064f17d706a910f673851f4f6c1d8b19d21c4c8dc72a91cea2b" and
         receipt["status"] == "PASSED" and receipt["exit_code"] == 0 and
         receipt["stdout_sha256"] == sha(out) and receipt["stderr_sha256"] == sha(err),
         "Historical maintenance PASS is not bound to its original logs")
    need(reused["original_receipt_sha256"] == sha(original) and
         reused["current_tools_tree"] == reused["original_tools_tree"] == TOOLS_TREE and
         reused["new_test_invocations"] == 0 and reused["proof_calls"] == 0 and
         "Ran 104 tests" in err.read_text() and err.read_text().rstrip().endswith("OK"),
         "Historical104 maintenance evidence differs")
    write_json(c["evidence"] / "MAINTENANCE_TESTS_REUSE.json", {
        "status": "REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS_NO_NEW_TEST_EXECUTION", "exit_code": 0,
        "original_receipt_sha256": sha(original), "historical_reuse_sha256": sha(historical),
        "tools_tree": TOOLS_TREE, "source_base": SOURCE, "new_test_invocations": 0,
        "proof_invocations": 0, "original_logs_preserved_in_static_inputs": True})


def source_maintenance(c, record, outputs):
    need(not set(record["writes"][i]["path"] for i in range(len(record["writes"]))).intersection(outputs),
         "Stager must not modify generated catalogs")
    for item in record["writes"]:
        name = item["path"]
        need(name.startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/")),
             "Changed-only verification would include an unsupported input")
    limited_source_command(c, "catalog-write", ["tools/research_catalog.py", "--write"], 512 * MIB)
    limited_source_command(c, "catalog-check", ["tools/research_catalog.py", "--check"], 512 * MIB)
    reuse_maintenance_tests(c)
    checked_staging(c, "after-catalog", outputs)
    stdout = limited_source_command(c, "canonical-changed", ["tools/verify.py", "--changed", SOURCE], 2 * 1024**3)
    need("0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in stdout and
         "[axioms] 0 endpoints checked" in stdout and "ALL CHECKS PASSED (changed files only" in stdout,
         "Canonical changed-only scope was not zero proof modules/endpoints")
    result = {"status": "SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE", "base": SOURCE,
        "catalog_outputs": list(outputs), "catalog_sha256": CATALOG_SHA, "verify_sha256": VERIFY_SHA,
        "catalog_address_space_bytes": 512 * MIB, "verify_address_space_bytes": 2 * 1024**3,
        "maintenance_tests": "REUSED_ORIGINAL104_PASS_UNCHANGED_TOOLS", "selected_proof_modules": 0,
        "printed_endpoints": 0, "builds": 0, "replays": 0, "axiom_audits": 0}
    write_json(c["evidence"] / "SOURCE_VALIDATION.json", result)
    return result


def freeze(c):
    prior = prior_phase(c, "prepare", "HEADS_SOURCE03_SEAM625_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original Seam625 changed before source freeze")
    record, plan = checked_staging(c, "pre-freeze")
    need(prior["source_plan"] == record["source_plan_outputs"][COHORT_ID] and
         prior["staging_review_sha256"] == sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
         "Actual staging outcome changed between phases")
    out = c["root"] / "freeze"
    need(not os.path.lexists(out), "Preserve previous freeze attempt")
    out.mkdir()
    write_json(out / "STARTED.json", {"status": "STARTED_SOURCE_MAINTENANCE_AND_LOCAL_FREEZE",
        "source_base": SOURCE, "source_base_tree": SOURCE_TREE, "bundle_base": BASE,
        "local_branch": LOCAL_BRANCH, "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "remote_ref_mutations": 0, "all_new_targets_uncompiled": True})
    outputs = catalog_outputs(c)
    validation = source_maintenance(c, record, outputs)
    record, plan = checked_staging(c, "validated", outputs)
    changed = git_status(c, "freeze-changes")
    need(len(changed) <= 4096 and NEW_PLAN in changed, "Unexpected source-freeze change count")
    changed_rows = []
    for name in sorted(changed):
        source = regular(c["source_repo"], name)
        binding = copy_file(source, out / "changed_files" / relative(name))
        changed_rows.append({"path": name, **binding, "status_before_stage": changed[name]})
    write_json(out / "CHANGED_FILES.json", {"status": "EXACT_SOURCE_DELTA_SAVED_BEFORE_GIT_MUTATION",
        "base_commit": SOURCE, "files": changed_rows, "all_preexisting_sources_preserved": True,
        "selected_new_source_modules": list(plan["target_order"])})
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "heads_source03_seam625_source_pins.json")
    need(git(c, "branch-absent", ["for-each-ref", "--format=%(refname)", "refs/heads/" + LOCAL_BRANCH]) == "",
         "Preserve existing local source branch")
    git(c, "branch-create", ["checkout", "-b", LOCAL_BRANCH])
    names = sorted(changed)
    for i in range(0, len(names), 64):
        git(c, "stage-" + str(i // 64), ["add", "--", *names[i:i + 64]])
    staged = git(c, "staged-names", ["diff", "--cached", "--name-only", "-z", SOURCE]).split("\0")
    need({name for name in staged if name} == set(names), "Staged paths differ from verified source delta")
    need(git(c, "unstaged-after-add", ["diff", "--name-only", "-z"]) == "", "Source changed while staging Git index")
    for item in changed_rows:
        pinned(c["source_repo"], {k: item[k] for k in ("path", "sha256", "bytes")})
    git(c, "staged-diff", ["diff", "--cached", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(out / "SOURCE_DELTA.patch"), SOURCE, "--"])
    candidate_tree = digest(git(c, "candidate-tree", ["write-tree"]).strip(), 40)
    write_json(out / "COMMIT_INTENT.json", {"status": "VALIDATED_SOURCE_COMMIT_INTENT",
        "parent": SOURCE, "tree": candidate_tree, "local_branch": LOCAL_BRANCH,
        "source_plan": record["source_plan_outputs"][COHORT_ID], "source_validation": validation,
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"), "new_acceptance_claimed": False})
    git(c, "commit", ["-c", "user.name=E8 source preparation", "-c", "user.email=e8-source@invalid.example",
        "-c", "commit.gpgsign=false", "commit", "--no-gpg-sign", "-m",
        "Freeze reviewed repaired Heads over admitted Seam625"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "heads_source03_seam625_source.bundle"
    need(not os.path.lexists(bundle), "Preserve previous source bundle")
    git(c, "bundle-create", ["bundle", "create", str(bundle), "refs/heads/" + LOCAL_BRANCH, "^" + BASE])
    with bundle.open("rb") as stream:
        need(stream.readline(128) == b"# v2 git bundle\n", "Expected original Git v2 bundle format")
        header = []
        for _ in range(128):
            line = stream.readline(65537)
            need(line and len(line) <= 65536 and line.endswith(b"\n"), "Bounded new source bundle header")
            if line == b"\n":
                break
            header.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded new source bundle header")
    need([line[1:].split(" ", 1)[0] for line in header if line.startswith("-")] == [BASE] and
         [line for line in header if not line.startswith("-")] == [commit + " refs/heads/" + LOCAL_BRANCH],
         "New bundle does not have one exact BASE prerequisite and actual source head")
    git(c, "new-bundle-verify", ["bundle", "verify", str(bundle)])
    need(git(c, "new-bundle-heads", ["bundle", "list-heads", str(bundle)]).strip() ==
         commit + " refs/heads/" + LOCAL_BRANCH, "New bundle head readback differs")
    check_source(c, "final-source", commit, tree)
    for item in changed_rows:
        pinned(c["source_repo"], {k: item[k] for k in ("path", "sha256", "bytes")})
    need(accepted_metadata(c) == ACCEPTED, "Original Seam625 metadata changed during local freeze")
    result = {"schema": "e8-heads-source03-seam625-source-freeze-receipt-v1",
        "status": "HEADS_SOURCE03_SEAM625_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "heads_source03_seam625_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 1, "printed_endpoints": 3, "literal_modules": 0, "proof_modules": 1,
        "required_project_dependencies": 102, "accepted_parent_module": STAGING["accepted_parent_module"],
        "all_preexisting_sources_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invocations": 0, "checker_invocations": 0,
        "predicate_or_graph_queries": 0, "original_intake_main_invocations": 0,
        "remote_ref_mutations": 0, "new_acceptance_claimed": False}
    write_json(out / "FREEZE_RECEIPT.json", result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("restore", "prepare", "freeze"))
    for name in ("controls", "plan", "plan-sha256", "root", "source-repo"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    resource_limits()
    c = common(args)
    receipt = c["evidence"] / (args.phase + ".json")
    need(not os.path.lexists(receipt), "Preserve previous phase result")
    rec = {"status": "STARTED", "phase": args.phase, "context": c["context"], "limits": LIMITS,
           "compiler_invocations": 0, "checker_invocations": 0, "query_invocations": 0,
           "original_intake_main_invocations": 0, "acceptance_claimed": False}
    write_json(receipt, rec)
    started = time.monotonic()
    try:
        rec.update({"restore": restore, "prepare": prepare, "freeze": freeze}[args.phase](c))
    except BaseException as error:
        rec.update(status="FAILED_CORE_CONSUMER_SOURCE_PREPARATION_PRESERVED", error_type=type(error).__name__,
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




