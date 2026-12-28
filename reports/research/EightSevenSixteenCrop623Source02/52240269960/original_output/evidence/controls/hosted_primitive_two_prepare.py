#!/usr/bin/env python3
"""Bound source-only preparation for reviewed standalone SevenSixteen over admitted Crop623.
Restores the exact original622 plus accepted Crop input without any proof replay.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-seven-sixteen-crop623-source-prepare02"
WORKFLOW = ".github/workflows/research-e8-seven-sixteen-crop623-source-prepare02.yml"
SCHEMA = "e8-seven-sixteen-crop623-source-prepare02-plan-v1"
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
PARTITION_TRANSPORT = "a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09"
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
DELTA_ZIP = {"bytes": 236498828, "sha256": "49cc6259d8474d5e6561d6e32c1e34a184763291f265bb971d7658f395344b3b"}
RESULT_ZIP = {"bytes": 24224966, "sha256": "1613989c9caefa507dc9ac1017403fdd35eec667785895af9c614bc029ad7844"}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "53bc0217f3261a6e3f38afc274397623d932ebf4a914f550a229a54d046ea24b"
MASTER = "4d4fbfad2a662d9901f776209b61f6d2bb9f66582333e5cee49691423ad5c7d9"
GATE_MANIFEST = "b5d20d68fe7514c1f10072fe1e8a07b8e79580735bc7eae4391571f2d82dd132"
NATIVE_CONTEXT = "1615f0e31ef44406d52a138b5dbd2e0e6ddb5cc105bf56cd71755282ce654730"
HELPERS = {"base_parts": {"path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py", "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218", "bytes": 3696}, "base_content": {"path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py", "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8", "bytes": 9720}, "delta_parts": {"path": "research/ci/e8_projected_core_consumer_crop623_v1/reassemble_crop623.py", "sha256": "e3211bfcfbc052789afb0ca07279d32311f0b025045c548a8924e8bfb17a15c6", "bytes": 6091}, "delta_content": {"path": "research/ci/e8_projected_core_consumer_crop623_v1/restore_crop623.py", "sha256": "a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390", "bytes": 15491}}
ARTIFACTS = {"base": {"archive": {"bytes": 50903004, "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"}, "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2", "parts_manifest": {"path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json", "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22", "bytes": 2393}}, "delta": {"archive": {"bytes": 236498828, "sha256": "49cc6259d8474d5e6561d6e32c1e34a184763291f265bb971d7658f395344b3b"}, "manifest_sha256": "53bc0217f3261a6e3f38afc274397623d932ebf4a914f550a229a54d046ea24b", "parts_manifest": {"path": "reports/research/EightCropClockAfter622Intake01/52045473043/original_member_parts/17950832600/packed/intake_delta_content.zip/PARTS.json", "sha256": "c48676cf4e4abf344ae3938a8b61dbf57298a815e537043627925f087899a954", "bytes": 25495}, "logical_archive_path": "reports/research/EightCropClockAfter622Intake01/52045473043/original_output/packed/intake_delta_content.zip"}}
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
ORIGINAL_INTAKE = {"plan": {"path": "research/checkpoints/e8-projected-core-consumer-crop623-fixed-profile01/references/CROP623_SOURCE_PINS.json", "sha256": "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09", "bytes": 3671}, "controller_sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"}
C11 = "research/ci/e8_seven_sixteen_crop623_source_prepare02_v1"
ACCEPTED = {"intake_receipt_sha256": "2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42", "modules_sha256": "958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c", "pairs": 623, "source_plan_sha256": "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09"}
STATIC_INPUTS = {"path": "research/ci/e8_seven_sixteen_crop623_source_prepare02_v1/STATIC_FILES.json", "sha256": "c9dc96b783d9481aab3fdb6a29b98bae51f93935e307514d4fa20e6ea3b7535f", "bytes": 5829}
INPUT_CHECKPOINT = "research/checkpoints/e8-seven-sixteen-crop623-source-prepare02"
STAGING = {"input_checkpoint_prefix": "research/checkpoints/e8-seven-sixteen-crop623-source-prepare02", "static_inputs": {"path": "research/ci/e8_seven_sixteen_crop623_source_prepare02_v1/STATIC_FILES.json", "sha256": "c9dc96b783d9481aab3fdb6a29b98bae51f93935e307514d4fa20e6ea3b7535f", "bytes": 5829}, "source_branch": "e8-native-source/e8-seven-sixteen-crop623-02", "source_plan_path": "research/ci/e8_prefix_certificate_recovery/seven_sixteen_crop62302_source_pins.json", "proof_plan": {"path": "research/checkpoints/e8-seven-sixteen-crop623-source-prepare02/bundle/proof_plan.json", "sha256": "7257b3762badc725821e4b536da01891e091657c5a980dc0d0a3f88fdb568191", "bytes": 296196}, "evidence_copies": [{"bundle_path": "history/RECOVERED01_SOURCE.lean", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__RECOVERED01_SOURCE.lean", "sha256": "451ab850a7b3e6addb50452c49733cff3a4079df73ec4d2553d32b509790c175", "bytes": 14924}, {"bundle_path": "history/SUPERSEDED3864_SOURCE.lean", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SUPERSEDED3864_SOURCE.lean", "sha256": "b1b98fff89233ddaf528b4c79a3f6f99ab906695a0521e64b5623422229a87d6", "bytes": 15034}, {"bundle_path": "history/SUPERSEDED_CF144_SOURCE.lean", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SUPERSEDED_CF144_SOURCE.lean", "sha256": "161958f88c49cfaee09b90c605773d4b88be531686d9dc692532500049f87931", "bytes": 16859}, {"bundle_path": "specification/SOURCE_PACKET.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/specification__SOURCE_PACKET.json", "sha256": "1cc598295dd65bb00dcc4cc6a17849ac4f1a455d9149bc4d20840dd746dbd3a8", "bytes": 9369}, {"bundle_path": "specification/SOURCE_API.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/specification__SOURCE_API.json", "sha256": "51050b78fbb0ef018139f2c4438fc61b3a61875a9301d7a950ed69a38aa12767", "bytes": 133787}, {"bundle_path": "dependencies/SOURCE_DEPENDENCIES.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/dependencies__SOURCE_DEPENDENCIES.json", "sha256": "06a49dc07a320d22beb6774dad8d7fd633ad84152a64f342ed73be9c00c5307d", "bytes": 152267}, {"bundle_path": "history/EXACT_SOURCE_INVERSE.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__EXACT_SOURCE_INVERSE.json", "sha256": "09e9f1101b25ad837aa0edd346dd8eb842b2ff68cb6d1d8fd9161cf40d8cbef4", "bytes": 3622}, {"bundle_path": "specification/MATHEMATICAL_DERIVATION.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/specification__MATHEMATICAL_DERIVATION.json", "sha256": "9b36da672dce8c570d6216a25e28ea8b9167b3fe723cc9e95772385776bed601", "bytes": 7448}, {"bundle_path": "history/SOURCE_AUTHOR_MANIFEST.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SOURCE_AUTHOR_MANIFEST.json", "sha256": "4efdb7d7d7c536eb6ed49f1d544dd3a4da8d8427324eb7034bf0785449497027", "bytes": 29957}, {"bundle_path": "history/SOURCE_AUTHOR_CUSTODY.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SOURCE_AUTHOR_CUSTODY.json", "sha256": "90cc657869633153f73bd13240097e2b3ef818a0019faf0ae12b5c3e248eea96", "bytes": 3045}, {"bundle_path": "reviews/CURRENT_SOURCE_PEER.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/reviews__CURRENT_SOURCE_PEER.json", "sha256": "600e6ce468e56b8ce633deb7009c353cc9762e128247b3470701b942efbe9629", "bytes": 15180}, {"bundle_path": "reviews/CURRENT_SOURCE_CHECKS.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/reviews__CURRENT_SOURCE_CHECKS.json", "sha256": "66348962311fa9d8c3ed03eba18de580d132fb36bb7bc75dbcd92aec7425c7c6", "bytes": 158612}, {"bundle_path": "reviews/CURRENT_SOURCE_MANIFEST.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/reviews__CURRENT_SOURCE_MANIFEST.json", "sha256": "6b67a6fbff8c461324442b5ae938acbd7707952304a1462d3d45f3d6dff79aeb", "bytes": 20870}, {"bundle_path": "reviews/CURRENT_SOURCE_CUSTODY.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/reviews__CURRENT_SOURCE_CUSTODY.json", "sha256": "ceeff8570bc795a982b63dcb7dbda2a1f69998f3d41b7179f1873cb06edac807", "bytes": 1805}, {"bundle_path": "reviews/CROP623_ROOT_ADMISSION.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/reviews__CROP623_ROOT_ADMISSION.json", "sha256": "84d2bf9a9149c3433c0b68ca3eccedd06c65b2dcf5a2a8901f84a37bb0a405c2", "bytes": 96706}, {"bundle_path": "reviews/CROP_ROOT_PROOF_ACCEPTANCE.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/reviews__CROP_ROOT_PROOF_ACCEPTANCE.json", "sha256": "cea4d11a4be2c6ecf4554c535ff67fba9193a6b9801ba5241da8620a200638e4", "bytes": 9214}, {"bundle_path": "dependencies/ORIGINAL622_MODULES.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/dependencies__ORIGINAL622_MODULES.json", "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "bytes": 1811540}, {"bundle_path": "history/intake_after_scalar_moving622_ebb307.py", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__intake_after_scalar_moving622_ebb307.py", "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2", "bytes": 73969}, {"bundle_path": "dependencies/COMPLETE_ACCEPTED101.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/dependencies__COMPLETE_ACCEPTED101.json", "sha256": "1221052a9c25f4981f013b96cff50a8d2611cd8ff5a2ed5035b24b419ca7afda", "bytes": 141683}, {"bundle_path": "component/CURRENT_INPUT_CONTRACT.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/component__CURRENT_INPUT_CONTRACT.json", "sha256": "1f4d472a34de5defc483420386d39b6b9faf00b56aa9a290cdebe71768084c28", "bytes": 2017}, {"bundle_path": "specification/SEVEN_SIXTEEN_TARGET_DESCRIPTOR.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/specification__SEVEN_SIXTEEN_TARGET_DESCRIPTOR.json", "sha256": "b4001e2fab4a8475d2472fab5e6ce8782dcf59eb07612bbfd69e877486353916", "bytes": 14178}, {"bundle_path": "history/SOURCE01_NATIVE_SOURCE.lean", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SOURCE01_NATIVE_SOURCE.lean", "sha256": "ae1e884ccccf4c7ffd11f741337ba4bd4a223bc5d3df0fc5ac32110712628a2a", "bytes": 16878}, {"bundle_path": "history/SOURCE01_PACKET.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SOURCE01_PACKET.json", "sha256": "286591d30e35793a03d2fae4ece9662ea4ef9104bbbe00e02425fd06bbc23153", "bytes": 21432}, {"bundle_path": "history/SOURCE01_STRICT_FAILURE.log", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/history__SOURCE01_STRICT_FAILURE.log", "sha256": "dc24cd7d0e5b8f670928c2e76f7f2a7b867e12c03a968ee01822cec920668ad0", "bytes": 6142}], "actual_metadata": [{"filename": "source_pins.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/actual_input__source_pins.json", "sha256": "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09", "bytes": 3671}, {"filename": "intake_receipt.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/actual_input__intake_receipt.json", "sha256": "2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42", "bytes": 588971}, {"filename": "modules.json", "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302/actual_input__modules.json", "sha256": "958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c", "bytes": 1815228}], "required_project_dependency_count": 101, "required_project_dependency_names": ["P196.Agent2SaturatedProfile.ExteriorCharge", "P196.Drafts.Agent120NeutralBandCalibration.A120Base", "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate", "P196.Drafts.Agent120NeutralBandCalibration.A120Template", "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge", "P196.LatticeBand.Band", "P196.LatticeBand.Cert", "P196.LatticeBand.Digits", "P196.LatticeBand.Pairs", "P196.LatticeBand.Step", "P196.MovingWall.Cert", "P196.MovingWall.NineWireCore", "P196.MovingWall.Norm", "P196.MovingWall.Step", "P196.N152CarrySeparation.AlternateEntry", "P196.N152CarrySeparation.CarrySeparation", "P196.N152CarrySeparation.NeutralEvenBarrier", "P196.N152CarrySeparation.NeutralRunInverse", "P196.N152CarrySeparation.PhaseSevenCutJoin", "P196.N152CarrySeparation.PhaseSevenRenewalHead", "P196.N152CarrySeparation.PhaseSevenTwelve", "P196.N152CarrySeparation.RenewalPrefixBarrier", "P196.N152CarrySeparation.RepairedEntry", "P196.N152CarrySeparation.RepairedUniform", "P196.N152CarrySeparation.SevenFrameConstruct", "P196.N152CarrySeparation.SevenFrameEntry", "P196.N152CarrySeparation.SevenFrameLiteralBridge", "P196.N152CarrySeparation.TerminalPrefixConstruct", "P196.N152CarrySeparation.TerminalPrefixProduct", "P196.N152CarrySeparation.TraceExit", "P196.N152CarrySeparation.TwoColumnJoin", "P196.N152CarrySeparation.WidthEighteenRepair", "P196.N152CycleLift.Assembly", "P196.N152CycleLift.Lift", "P196.N152CycleLift.Target", "P196.N228CycleLift.Assembly", "P196.N228CycleLift.ClosedAssembly", "P196.N228CycleLift.PhaseReduction", "P196.N228CycleLift.Target", "P196.N76AssemblyMod11.Core", "P196.N76AssemblyMod11.Data", "P196.N76CycleLift.Acceptance", "P196.N76CycleLift.Assembly", "P196.N76CycleLift.BorderBlock00", "P196.N76CycleLift.BorderBlock01", "P196.N76CycleLift.BorderBlock02", "P196.N76CycleLift.BorderBlock03", "P196.N76CycleLift.BorderBlock04", "P196.N76CycleLift.BorderBlock05", "P196.N76CycleLift.BorderBlock06", "P196.N76CycleLift.BorderBlock07", "P196.N76CycleLift.BorderBlock08", "P196.N76CycleLift.BorderBlock09", "P196.N76CycleLift.BorderBlock10", "P196.N76CycleLift.BorderBlock11", "P196.N76CycleLift.BorderBlock12", "P196.N76CycleLift.BorderBlock13", "P196.N76CycleLift.BorderBlock14", "P196.N76CycleLift.BorderBlock15", "P196.N76CycleLift.BorderBlock16", "P196.N76CycleLift.BorderBlock17", "P196.N76CycleLift.BorderBlock18", "P196.N76CycleLift.BorderChecks", "P196.N76CycleLift.BorderData", "P196.N76CycleLift.BorderFacts", "P196.N76CycleLift.Junction", "P196.N76CycleLift.Lift", "P196.N76CycleLift.Normalization", "P196.N76CycleLift.PhaseFacts", "P196.N76CycleLift.VariableAcceptance", "P196.N76CycleLift.VariableLift", "P196.N76CycleLift.VariableWindow", "P196.N76CycleLift.Window", "P196.N76DeterministicSuccessor.WidthControl", "P196.N76LiteralBridge.Adapter", "P196.N76LiteralBridge.PeriodicAdapter", "P196.N76WidthFourExclusion.WidthFourFrames", "P196.NeutralNineCap.EightBulkCutPeriod", "P196.NeutralNineCap.EightBulkCuts", "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock", "P196.NeutralNineCap.EightBulkLocalColumns", "P196.NeutralNineCap.EightBulkMass", "P196.NeutralNineCap.EightBulkPeriod", "P196.NeutralNineCap.EightBulkPrefixLift", "P196.NeutralNineCap.EightBulkPrefixReturn", "P196.NeutralNineCap.EightBulkRotation", "P196.NeutralNineCap.EightBulkTwoColumnGraph", "P196.NeutralNineCap.EightBulkWidth", "P196.NeutralNineCap.FrontierZeroCycle", "P196.P8UniversalPump.Data", "P196.PaperMod11.Words", "P196.PeriodicCapGluing.Core", "P196.RootedAllPhaseMod11.Core", "P196.UniformCapAccounting.Charge", "P196.UniformCapGluing.Collar", "P196.UniformCapGluing.Core", "P196.UniformCapGluing.First228", "P196.UniformCapGluing.Right114", "P196.UniformCapGluing.SixChecker", "P196.V3JunctionClosure.Phases", "P196.V3JunctionClosure.Step"], "accepted_parent_module": "P196.NeutralNineCap.EightBulkLocalColumns", "accepted_parent_source_sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96", "target_count": 1, "printed_endpoints": 2, "original_bundle_members": 26, "fresh_write_count": 36, "original_intake_main_invocations": 0, "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618", "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE", "source_modules": ["P196.NeutralNineCap.EightBulkSevenSixteenSecondCover"], "target_order": ["P196.NeutralNineCap.EightBulkSevenSixteenSecondCover"], "endpoint_counts": [2], "same_cohort_imports": [], "same_batch_predecessors_require_successful_strict_gates": True, "closed_source_descriptor": {"path": "specification/SEVEN_SIXTEEN_TARGET_DESCRIPTOR.json", "git_blob": "a57c8e675ed4d17f6442c8928d06643d91415e8b", "sha256": "b4001e2fab4a8475d2472fab5e6ce8782dcf59eb07612bbfd69e877486353916", "bytes": 14178}, "per_source_project_dependency_counts": {"P196.NeutralNineCap.EightBulkSevenSixteenSecondCover": 101}, "source_control_bindings": [{"role": "nested_sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_even_local_siblings_v1.py", "sha256": "56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b", "bytes": 55308}, {"role": "nested_sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/even_local_sibling_profile_v1.json", "sha256": "23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f", "bytes": 25057}, {"role": "sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_physical_width_compatible620_v1.py", "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058", "bytes": 65482}, {"role": "sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/physical_width_compatible620_profile_v1.json", "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b", "bytes": 49578}, {"role": "compatible", "path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_scalar_moving_compatible622_v1.py", "sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "bytes": 65768}, {"role": "compatible_profile", "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/scalar_moving_compatible622_profile_v1.json", "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "bytes": 44980}, {"role": "current_crop623_input_and_future_result_intake", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898, "control_path": "research/ci/e8_projected_core_consumer_crop623_v1/fixed_input/intake_after_scalar_moving622_v1.py"}], "native_result_intake": {"path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}, "source_review": {"path": "reviews/CURRENT_SOURCE_PEER.json", "git_blob": "81e968a7bc2a6bd04b32f964c822c86e7d46e00c", "sha256": "600e6ce468e56b8ce633deb7009c353cc9762e128247b3470701b942efbe9629", "bytes": 15180}, "source_checks": {"path": "reviews/CURRENT_SOURCE_CHECKS.json", "git_blob": "f9c8fbc62314336cfb0d030bdb4649f6651f8f09", "sha256": "66348962311fa9d8c3ed03eba18de580d132fb36bb7bc75dbcd92aec7425c7c6", "bytes": 158612}, "source_api": {"path": "specification/SOURCE_API.json", "git_blob": "d1023402146525a2cdad7defab1f965782ebae62", "sha256": "51050b78fbb0ef018139f2c4438fc61b3a61875a9301d7a950ed69a38aa12767", "bytes": 133787}, "source_packet": {"path": "specification/SOURCE_PACKET.json", "git_blob": "3deced6ff38e562659fdfd1e456cc98bad133460", "sha256": "1cc598295dd65bb00dcc4cc6a17849ac4f1a455d9149bc4d20840dd746dbd3a8", "bytes": 9369}, "source_inverse": {"path": "history/EXACT_SOURCE_INVERSE.json", "git_blob": "b9018b2f287254e66c1c4d849c8950c15315e3e5", "sha256": "09e9f1101b25ad837aa0edd346dd8eb842b2ff68cb6d1d8fd9161cf40d8cbef4", "bytes": 3622}, "root_admission": {"path": "reviews/CROP623_ROOT_ADMISSION.json", "git_blob": "ce91205476bab107551fc57f711d0e2ce9f44193", "sha256": "84d2bf9a9149c3433c0b68ca3eccedd06c65b2dcf5a2a8901f84a37bb0a405c2", "bytes": 96706}, "input_bindings": {"path": "component/CURRENT_INPUT_CONTRACT.json", "git_blob": "63b6b62e85d3d8b30718cb8f086f4d45c0511d59", "sha256": "1f4d472a34de5defc483420386d39b6b9faf00b56aa9a290cdebe71768084c28", "bytes": 2017}, "source_dependencies": {"path": "dependencies/SOURCE_DEPENDENCIES.json", "git_blob": "7e7e5ef073508eda347c7404012831bfefe365cb", "sha256": "06a49dc07a320d22beb6774dad8d7fd633ad84152a64f342ed73be9c00c5307d", "bytes": 152267}, "historical_source": {"path": "history/RECOVERED01_SOURCE.lean", "git_blob": "ed300521d1229d2854370786363e0c7999eeeb64", "sha256": "451ab850a7b3e6addb50452c49733cff3a4079df73ec4d2553d32b509790c175", "bytes": 14924}, "source_custody": {"path": "reviews/CURRENT_SOURCE_CUSTODY.json", "git_blob": "fde203d6ca137a94fe656c10bf84be813f104808", "sha256": "ceeff8570bc795a982b63dcb7dbda2a1f69998f3d41b7179f1873cb06edac807", "bytes": 1805}, "source_manifest": {"path": "reviews/CURRENT_SOURCE_MANIFEST.json", "git_blob": "9f13e34a27245d51a2cecc2c127f2b7b3060fcd2", "sha256": "6b67a6fbff8c461324442b5ae938acbd7707952304a1462d3d45f3d6dff79aeb", "bytes": 20870}, "Crop_root_proof": {"path": "reviews/CROP_ROOT_PROOF_ACCEPTANCE.json", "git_blob": "16f47dbcc4847dbb3fcf0672d50f70e388cd6084", "sha256": "cea4d11a4be2c6ecf4554c535ff67fba9193a6b9801ba5241da8620a200638e4", "bytes": 9214}, "original622_authority": {"path": "dependencies/ORIGINAL622_MODULES.json", "git_blob": "15acb7d1388025ec7c8ab92f17d066e2d38bf37c", "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "bytes": 1811540}, "complete101_binding": {"path": "dependencies/COMPLETE_ACCEPTED101.json", "git_blob": "72aa01aac46aac63f674bfc79d3c4a4e47b2d286", "sha256": "1221052a9c25f4981f013b96cff50a8d2611cd8ff5a2ed5035b24b419ca7afda", "bytes": 141683}, "historical_Crop_native_result_intake": {"path": "history/intake_after_scalar_moving622_ebb307.py", "git_blob": "ea5b53ba4df14b96149687affd4cd36ce0b9162e", "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2", "bytes": 73969}, "fresh_data_write_count": 29, "superseded3864": {"path": "history/SUPERSEDED3864_SOURCE.lean", "git_blob": "3864addb8c2c14f87423936bd2cae997b200d5aa", "sha256": "b1b98fff89233ddaf528b4c79a3f6f99ab906695a0521e64b5623422229a87d6", "bytes": 15034}, "superseded_cf144": {"path": "history/SUPERSEDED_CF144_SOURCE.lean", "git_blob": "cf144014fa0e07c528f2e64b77c05a9bb821736a", "sha256": "161958f88c49cfaee09b90c605773d4b88be531686d9dc692532500049f87931", "bytes": 16859}, "mathematical_derivation": {"path": "specification/MATHEMATICAL_DERIVATION.json", "git_blob": "86704ce1455cfd7fa4bb3239d606d76b4809c0f8", "sha256": "9b36da672dce8c570d6216a25e28ea8b9167b3fe723cc9e95772385776bed601", "bytes": 7448}, "source_author_manifest": {"path": "history/SOURCE_AUTHOR_MANIFEST.json", "git_blob": "51e5ac095de65ea04aa3b622eb2d648280359670", "sha256": "4efdb7d7d7c536eb6ed49f1d544dd3a4da8d8427324eb7034bf0785449497027", "bytes": 29957}, "source_author_custody": {"path": "history/SOURCE_AUTHOR_CUSTODY.json", "git_blob": "65cf7fed7b5f900b65e2e93f0b60056bb9f39c9f", "sha256": "90cc657869633153f73bd13240097e2b3ef818a0019faf0ae12b5c3e248eea96", "bytes": 3045}, "source01_source": {"path": "history/SOURCE01_NATIVE_SOURCE.lean", "git_blob": "76b791928420da65d0c71833a24d3f37854634e5", "sha256": "ae1e884ccccf4c7ffd11f741337ba4bd4a223bc5d3df0fc5ac32110712628a2a", "bytes": 16878}, "source01_packet": {"path": "history/SOURCE01_PACKET.json", "git_blob": "6c3956a32c351b93407145b4e27fc3faf9eb14ed", "sha256": "286591d30e35793a03d2fae4ece9662ea4ef9104bbbe00e02425fd06bbc23153", "bytes": 21432}, "source01_strict_log": {"path": "history/SOURCE01_STRICT_FAILURE.log", "git_blob": "b5561d18b6b4fb03c261ab71d1afbc9d2fa20b2a", "sha256": "dc24cd7d0e5b8f670928c2e76f7f2a7b867e12c03a968ee01822cec920668ad0", "bytes": 6142}}
BUNDLE_BINDINGS = [{"path": "bundle/source/P196/NeutralNineCap/EightBulkSevenSixteenSecondCover.lean", "sha256": "d42d93a0e0c6d7a79a9f7d9c56db62e390292e09aa4483c78888eeaef386b1f4", "bytes": 16552}, {"path": "bundle/history/RECOVERED01_SOURCE.lean", "sha256": "451ab850a7b3e6addb50452c49733cff3a4079df73ec4d2553d32b509790c175", "bytes": 14924}, {"path": "bundle/history/SUPERSEDED3864_SOURCE.lean", "sha256": "b1b98fff89233ddaf528b4c79a3f6f99ab906695a0521e64b5623422229a87d6", "bytes": 15034}, {"path": "bundle/history/SUPERSEDED_CF144_SOURCE.lean", "sha256": "161958f88c49cfaee09b90c605773d4b88be531686d9dc692532500049f87931", "bytes": 16859}, {"path": "bundle/specification/SOURCE_PACKET.json", "sha256": "1cc598295dd65bb00dcc4cc6a17849ac4f1a455d9149bc4d20840dd746dbd3a8", "bytes": 9369}, {"path": "bundle/specification/SOURCE_API.json", "sha256": "51050b78fbb0ef018139f2c4438fc61b3a61875a9301d7a950ed69a38aa12767", "bytes": 133787}, {"path": "bundle/dependencies/SOURCE_DEPENDENCIES.json", "sha256": "06a49dc07a320d22beb6774dad8d7fd633ad84152a64f342ed73be9c00c5307d", "bytes": 152267}, {"path": "bundle/history/EXACT_SOURCE_INVERSE.json", "sha256": "09e9f1101b25ad837aa0edd346dd8eb842b2ff68cb6d1d8fd9161cf40d8cbef4", "bytes": 3622}, {"path": "bundle/specification/MATHEMATICAL_DERIVATION.json", "sha256": "9b36da672dce8c570d6216a25e28ea8b9167b3fe723cc9e95772385776bed601", "bytes": 7448}, {"path": "bundle/history/SOURCE_AUTHOR_MANIFEST.json", "sha256": "4efdb7d7d7c536eb6ed49f1d544dd3a4da8d8427324eb7034bf0785449497027", "bytes": 29957}, {"path": "bundle/history/SOURCE_AUTHOR_CUSTODY.json", "sha256": "90cc657869633153f73bd13240097e2b3ef818a0019faf0ae12b5c3e248eea96", "bytes": 3045}, {"path": "bundle/reviews/CURRENT_SOURCE_PEER.json", "sha256": "600e6ce468e56b8ce633deb7009c353cc9762e128247b3470701b942efbe9629", "bytes": 15180}, {"path": "bundle/reviews/CURRENT_SOURCE_CHECKS.json", "sha256": "66348962311fa9d8c3ed03eba18de580d132fb36bb7bc75dbcd92aec7425c7c6", "bytes": 158612}, {"path": "bundle/reviews/CURRENT_SOURCE_MANIFEST.json", "sha256": "6b67a6fbff8c461324442b5ae938acbd7707952304a1462d3d45f3d6dff79aeb", "bytes": 20870}, {"path": "bundle/reviews/CURRENT_SOURCE_CUSTODY.json", "sha256": "ceeff8570bc795a982b63dcb7dbda2a1f69998f3d41b7179f1873cb06edac807", "bytes": 1805}, {"path": "bundle/reviews/CROP623_ROOT_ADMISSION.json", "sha256": "84d2bf9a9149c3433c0b68ca3eccedd06c65b2dcf5a2a8901f84a37bb0a405c2", "bytes": 96706}, {"path": "bundle/reviews/CROP_ROOT_PROOF_ACCEPTANCE.json", "sha256": "cea4d11a4be2c6ecf4554c535ff67fba9193a6b9801ba5241da8620a200638e4", "bytes": 9214}, {"path": "bundle/dependencies/ORIGINAL622_MODULES.json", "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "bytes": 1811540}, {"path": "bundle/history/intake_after_scalar_moving622_ebb307.py", "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2", "bytes": 73969}, {"path": "bundle/dependencies/COMPLETE_ACCEPTED101.json", "sha256": "1221052a9c25f4981f013b96cff50a8d2611cd8ff5a2ed5035b24b419ca7afda", "bytes": 141683}, {"path": "bundle/component/CURRENT_INPUT_CONTRACT.json", "sha256": "1f4d472a34de5defc483420386d39b6b9faf00b56aa9a290cdebe71768084c28", "bytes": 2017}, {"path": "bundle/specification/SEVEN_SIXTEEN_TARGET_DESCRIPTOR.json", "sha256": "b4001e2fab4a8475d2472fab5e6ce8782dcf59eb07612bbfd69e877486353916", "bytes": 14178}, {"path": "bundle/proof_plan.json", "sha256": "7257b3762badc725821e4b536da01891e091657c5a980dc0d0a3f88fdb568191", "bytes": 296196}, {"path": "bundle/history/SOURCE01_NATIVE_SOURCE.lean", "sha256": "ae1e884ccccf4c7ffd11f741337ba4bd4a223bc5d3df0fc5ac32110712628a2a", "bytes": 16878}, {"path": "bundle/history/SOURCE01_PACKET.json", "sha256": "286591d30e35793a03d2fae4ece9662ea4ef9104bbbe00e02425fd06bbc23153", "bytes": 21432}, {"path": "bundle/history/SOURCE01_STRICT_FAILURE.log", "sha256": "dc24cd7d0e5b8f670928c2e76f7f2a7b867e12c03a968ee01822cec920668ad0", "bytes": 6142}]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/seven_sixteen_crop62302_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_sixteen_crop62302"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-seven-sixteen-crop623-02"
COHORT_ID = "seven-sixteen-crop62302"
TARGET_ORDER = ["P196.NeutralNineCap.EightBulkSevenSixteenSecondCover"]
TARGET_BINDINGS = {"P196.NeutralNineCap.EightBulkSevenSixteenSecondCover": {"module": "P196.NeutralNineCap.EightBulkSevenSixteenSecondCover", "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkSevenSixteenSecondCover.lean", "sha256": "d42d93a0e0c6d7a79a9f7d9c56db62e390292e09aa4483c78888eeaef386b1f4", "bytes": 16552, "imports": ["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"], "endpoints": ["NeutralNineCap.EightBulkSevenSixteenSecondCover.returning_phase_eight_seven_sixteen_second_profile", "NeutralNineCap.EightBulkSevenSixteenSecondCover.returning_phase_eight_seven_sixteen_second_cover"], "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE", "definition_only": False, "options": ["set_option autoImplicit false", "set_option Elab.async false", "set_option maxHeartbeats 4000000", "set_option maxRecDepth 1000"], "new_mathematical_credit": True}}
EXPECTED_COUNTS = {"modules": 1, "restoration_modules": 0, "new_proof_modules": 1, "literal_data_modules": 0, "printed_endpoints": 2, "restored_endpoints": 0, "new_endpoints": 2}
EXPECTED_SCOPE = {"graph_query": False, "reused_pairs": 623, "accepted_sources_repeated": False, "accepted_sources_recompiled": False, "accepted_sources_replayed": False, "source_only": True, "new_sources_uncompiled": True, "mathematical_acceptance_claimed": False, "literal_modules": 0, "proof_modules": 1, "printed_endpoints": 2, "endpoint_counts": [2], "accepted_dependency_count": 101, "original_dependency_count": 100, "per_source_dependency_counts": {"P196.NeutralNineCap.EightBulkSevenSixteenSecondCover": 101}, "same_cohort_imports": [], "requires_LocalColumns": True, "pending_external_source_dependencies": [], "all_mathematical_premises_preserved": True, "original196_to_e8_bridge_proved": False, "P196_status": "UNDECIDED", "native_consumer_dispatch_source_closed": True, "accepted_Crop_dependency_count": 1, "requires_accepted_Crop": True, "actual_crop623_bound": True}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "staging", "limits"}

INPUT_VALIDATOR_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_VALIDATOR_SHA = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
INPUT_PROFILE = {
    "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
    "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
    "bytes": 44980
}
INPUT_PLAN_VALUE = {"schema": "e8-native-passed-prefix-intake-plan-v1", "execution_mode": "native_metadata_intake", "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "intake_sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py", "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95", "utility_path": "research/ci/d13_spatial4_periodfree/gate.py", "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9", "runtime": {"lean_release": "leanprover/lean4:v4.19.0", "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023", "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9", "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f", "checker_repository": "https://github.com/leanprover/lean4checker"}, "limits": {"cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8589934592, "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210, "native_attempt_is_fresh": True}, "status": "ORIGINAL_CROPCLOCK_ACTUAL_NATIVE_RESULT_INPUT_PLAN", "transport_artifact": {"bytes": 25833463, "sha256": "6edb088e0056ca32c257eadb519a49c7350575c688b3617bfb59c451b822af68", "gate_prefix": "gate", "gate_manifest": "gate/artifact_files.json", "gate_manifest_sha256": "7b74253c6ecd61603934115d0aac1e8bee9445ab5cdb29dbecee132f8bc288ef", "gate_manifest_entries": 1798, "execution_sha256": "4faa026d36ef41988b5928992e5dd590a0ca54c28abe2c2d8a6e76e90f394e5a", "source_plan_sha256": "990beea0dfb18d1b8eb8ccf40190704c3ac07968e111bb78649956a937dfe4f5", "master_status": "passed", "source_commit": "68899da4f782815151d8e4cd8d5b27df6b05e280", "baseline_intake_prefix": None, "baseline_intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3", "baseline_modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0", "baseline_pair_count": 622, "accepted_target_order": ["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"], "accepted_targets": {"P196.NeutralNineCap.EightBulkLeftBoundaryCropClock": {"source_sha256": "87a4c4c05308714556e36cc5e130917d9fd97dcdb84f8d5ee81ff13a7297b803", "object_sha256": "9a9f0b18b90345a543d8330fe6efd057a161dedcfc48fae1cb76068e5e8e07f4", "receipt_sha256": "a1e3239c42b3bc72ba2dcb4aa593a8bc5d597a5a2fdc2058562f109ee4c994ef"}}, "accepted_pair_count": 623, "execution_mode": "native", "native_run_id": "e8-native-scalar-moving622-cropclockrepair02-52039029530", "source_tree": "5cf4d8eb9effdb32de645c9c70421ee578771a5f", "native_context_sha256": "6f911694ebfd0092ab4047c3989a85c18637ab7f9acd951bc7a2cf2962cb3d4a", "baseline_source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5", "native_source_packet": {"prefix": "native_source", "manifest_sha256": "a47677ace5b483276a49faed86b850b2cb3db8a3bf13baf7c74227cb3b2c433f", "manifest_bytes": 547543, "bundle_sha256": "e88d5e79a8de91b1ea44b034445cf2b0006a664bb58a9befcb55d7bc71e23481", "bundle_bytes": 5299288, "delta_sha256": "8a1ebf8d94515b6c8c60c3d1e44bfab7f651a7d219481a12f199afdae43f7567", "delta_bytes": 12903196}}, "storage": {"mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY", "maximum_copy_bytes": 25598848712, "minimum_free_after_bytes": 268435456}}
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
NATIVE_RESULT_INTAKE = {"path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898}
SOURCE_CONTROL_BINDINGS = [{"role": "nested_sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_even_local_siblings_v1.py", "sha256": "56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b", "bytes": 55308}, {"role": "nested_sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/even_local_sibling_profile_v1.json", "sha256": "23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f", "bytes": 25057}, {"role": "sibling", "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_physical_width_compatible620_v1.py", "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058", "bytes": 65482}, {"role": "sibling_profile", "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/physical_width_compatible620_profile_v1.json", "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b", "bytes": 49578}, {"role": "compatible", "path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_scalar_moving_compatible622_v1.py", "sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231", "bytes": 65768}, {"role": "compatible_profile", "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json", "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/scalar_moving_compatible622_profile_v1.json", "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb", "bytes": 44980}, {"role": "current_crop623_input_and_future_result_intake", "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26", "bytes": 78898, "control_path": "research/ci/e8_projected_core_consumer_crop623_v1/fixed_input/intake_after_scalar_moving622_v1.py"}]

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
        need(repo == controls / "e8-seven-sixteen-crop623-checkout", "Unexpected nested source checkout")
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
             for item in STAGING["actual_metadata"]), "Actual distinct Crop623 bindings remain unclosed")
    need(isinstance(NATIVE_RESULT_INTAKE, dict) and
         set(NATIVE_RESULT_INTAKE) == {"path", "sha256", "bytes"} and
         isinstance(NATIVE_RESULT_INTAKE["path"], str) and
         isinstance(NATIVE_RESULT_INTAKE["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", NATIVE_RESULT_INTAKE["sha256"]) and
         type(NATIVE_RESULT_INTAKE["bytes"]) is int and NATIVE_RESULT_INTAKE["bytes"] > 0,
         "Current distinct Crop623 native-result dispatch remains unbound")
    need(len(SOURCE_CONTROL_BINDINGS) == 7 and
         len({item["path"] for item in SOURCE_CONTROL_BINDINGS}) == 7 and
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
        for name in ("inputs", "accepted_crop623", "input_bundle", "freeze"):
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
         "Actual distinct Crop623 source plan differs from the admitted original")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    need(plan["schema"] == "e8-native-passed-prefix-intake-plan-v1" and
         plan["status"] == "ORIGINAL_CROPCLOCK_ACTUAL_NATIVE_RESULT_INPUT_PLAN" and
         plan["intake_path"] == INPUT_VALIDATOR_PATH and
         plan["intake_sha256"] == INPUT_VALIDATOR_SHA and
         plan["utility_sha256"] == UTILITY and plan["legacy_intake_sha256"] == LEGACY,
         "Current Crop623 validator or original ancestor controls differ")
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
    spec = importlib.util.spec_from_file_location("unchanged_c458_crop623_original_contexts", helper_path)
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
        need(len(recovered["modules"]) == 623 and
             sha(recovered["receipt_path"]) == ACCEPTED["intake_receipt_sha256"],
             "Original admitted Crop623 existing-input validation mismatch")
        need(accepted_metadata(c) == actual, "Original Crop623 metadata changed during validation")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": INPUT_VALIDATOR_SHA, "accepted_input": actual,
             "input": str(accepted), "context": c["context"], "proof_actions": 0,
             "original_intake_main_invocations": 0, "original_receipts_rewritten": False,
             "original622_and_accepted_Crop_contexts_preserved": True})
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
    command(c, "restore_crop623", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "623",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted_crop623")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted_crop623/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == PARTITION_TRANSPORT,
         "Original exact Crop623 delta restore failed")
    original_recovered(c, c["root"] / "accepted_crop623/intake")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", dict(ACCEPTED))
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ADMITTED_CROP623_RESTORED", "accepted_input": ACCEPTED,
            "unchanged_c458_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# No result_archive, intake main, result packer or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-seven-sixteen-crop623-source02-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 26 and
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
    root = c["root"] / "accepted_crop623/intake"
    keys = {"source_pins.json": "source_plan_sha256",
            "intake_receipt.json": "intake_receipt_sha256", "modules.json": "modules_sha256"}
    for item in STAGING["actual_metadata"]:
        need(item["filename"] in keys and item["sha256"] == ACCEPTED[keys[item["filename"]]],
             "Actual metadata descriptor differs")
        pinned(root, {"path": item["filename"], "sha256": item["sha256"], "bytes": item["bytes"]})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 623,
         "Original admitted Crop623 metadata differs")
    need(receipt["accepted_target_count"] == 1 and receipt["reused_existing_pair_count"] == 622 and
         receipt["parent_master_status"] == "passed" and
         receipt["parent_intake_receipt_sha256"] ==
         "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3" and
         receipt["all_original_bytes_unchanged"] is True and
         receipt["ancestor_extraction_required"] is False and
         receipt["unaccepted_objects_preserved_but_excluded"] == {},
         "The exact original622 plus accepted Crop-only ancestry differs")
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
         sorted(expected, key=lambda item: item["path"]), "Exact 26-input copy readback differs")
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
    need(accepted_metadata(c) == ACCEPTED, "Actual Crop623 metadata changed")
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
               "seven_sixteen_crop623_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed standalone SevenSixteen source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Crop623 validator differs")
    need(new["historical_Crop_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Crop native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 623, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Crop623 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["seven_sixteen_crop623_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_CROP623_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 101 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 100 and
         stage["accepted_crop_count"] == 1 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] == [] and
         stage["endpoint_counts"] == [2] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all101_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True,
         "Exact accepted101 and sole SevenSixteen binding differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, inverse = bound("source_api"), bound("source_inverse")
    source_dependencies = bound("source_dependencies")
    source_pin = {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")}
    need(specification["schema"] == "e8-seven-sixteen-crop623-source02-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 1 and
         specification["scope"] == {
            "target_count": 1, "endpoint_count": 2, "endpoint_counts": [2], "same_cohort_imports": [],
            "union_dependency_count": 101, "original_dependency_count": 100, "accepted_crop_count": 1,
            "pending_external_source_dependencies": [], "all_original_hypotheses_preserved": True,
            "accepted_crop_is_not_target": True} and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed standalone SevenSixteen descriptor differs")
    need(peer["schema"] == "p196.e8-leading716-source02-genuine-review.v1" and
         peer["status"] == "PASS_SOURCE_REPAIR_UNCOMPILED" and
         peer["current_source"] == source_pin and
         peer["historical_source"] == text_pin("source01_source") and
         peer["author_exact_repair"] == specification["source_inverse"] == text_pin("source_inverse") and
         peer["current_source_api"] == specification["source_api"] == text_pin("source_api") and
         peer["complete_dependencies"] == specification["source_dependencies"] == text_pin("source_dependencies") and
         peer["public_types"] == source_api["public_types"] and
         peer["checks"] == specification["current_source_checks"] == text_pin("source_checks") and
         peer["complete_saved_strict_log"] == text_pin("source01_strict_log") and
         peer["source02_native_acceptance"] is None and peer["new_accepted_theorems"] == 0 and
         peer["new_runtime_input_maps"] == 0 and peer["p196_status"] == "UNDECIDED" and
         peer["requested_source_corrections"] == [] and
         all(type(value) is int and value == 0 for value in peer["actions"].values()) and
         peer["findings_count"] == len(peer["findings"]) == 19 and
         all(item["status"] == "PASS" for item in peer["findings"]) and
         peer["independent_pass_count"] == 1397 and peer["independent_fail_count"] == 0 and
         peer["source_preservation"] == {
            "exact_forward_inverse": True, "exact_reverse_inverse": True, "regions": 4,
            "changed_private_proof_bodies": 3, "unchanged_full_declarations": 18,
            "unchanged_actual_headers": 21, "unchanged_complete_public_declarations": 2,
            "private_aliases": 8, "complete_supplier_bodies": 11,
            "complete_supplier_spans": 48, "accepted_records": 101, "pending_imported_providers": 0},
         "Genuine source02 repair review or exact source scope differs")
    need(checks["schema"] == "p196.e8-leading716-source02-genuine-checks.v1" and
         checks["status"] == "PASS_SOURCE_REPAIR_UNCOMPILED" and
         checks["pass_count"] == len(checks["checks"]) == peer["independent_pass_count"] == 1397 and
         checks["fail_count"] == 0 and all(item["pass"] is True for item in checks["checks"]) and
         specification["current_source_review"] == text_pin("source_review") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete current source02 checks differ")
    custody, manifest = bound("source_custody"), bound("source_manifest")
    need(custody["schema"] == "p196.e8-leading716-source02-genuine-custody.v1" and
         custody["status"] == "FULL_SOURCE_REVIEW_PASS_UNCOMPILED" and
         custody["current_source"] == source_pin and
         {key: custody["peer_review"][key] for key in ("git_blob", "sha256", "bytes")} ==
         specification["current_source_review"] == text_pin("source_review") and
         {key: custody["full_inventory"][key] for key in ("git_blob", "sha256", "bytes")} ==
         specification["current_source_manifest"] == text_pin("source_manifest") and
         specification["current_source_custody"] == text_pin("source_custody") and
         custody["source_interface_checks"] == 1397 and custody["canonical_checks"] == 459 and
         custody["full_payload_identity_checks"] == 96 and custody["findings"] == 19 and
         custody["remaining_source_corrections"] == [] and
         custody["source02_emitted_freeze"] is None and custody["source02_native_acceptance"] is None and
         custody["originals"] == "NO_ACQUISITIONS" and custody["opaque_bodies"] == "NOT_READ" and
         custody["local_source_commits"] == "NOT_REQUESTED" and custody["refs"] == "NOT_WRITTEN" and
         custody["runtime"] == "NOT_STARTED" and
         manifest["schema"] == "p196.e8-leading716-source02-genuine-full-inventory.v1" and
         manifest["status"] == "FULL_ORDINARY_GIT_BODY_CUSTODY_CLOSED" and
         custody["peer_core_commit"] == manifest["peer_core_commit"] and
         custody["peer_core_tree"] == manifest["peer_core_tree"] and
         custody["sole_parent"] == manifest["fixed_parent"] and
         custody["payload_count"] == manifest["payload_count"] == len(manifest["payloads"]) == 32 and
         custody["payload_bytes"] == manifest["payload_bytes"] == 3826713 and
         manifest["pass_count"] == len(manifest["full_identity_checks"]) == 96 and
         manifest["fail_count"] == 0 and all(item["pass"] is True for item in manifest["full_identity_checks"]) and
         manifest["source_status"] == "UNCOMPILED" and
         sum(row["pin"] == text_pin("source_review") for row in manifest["payloads"]) == 1 and
         sum(row["pin"] == text_pin("source_checks") for row in manifest["payloads"]) == 1,
         "Current source02 genuine custody differs")
    need(packet["schema"] == "p196.e8-leading716-source02-preparation-source-adapter.v1" and
         packet["status"] == "EXACT_REPAIRED_SOURCE_AND_GENUINE_BOUND_UNCOMPILED" and
         packet["target"]["module"] == TARGET_ORDER[0] and packet["target"]["source"] == source_pin and
         packet["target"]["public_types"] == source_api["public_types"] and
         packet["target"]["direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         packet["target"]["public_endpoint_count"] == 2 and packet["target"]["declaration_count"] == 21 and
         packet["source_api"] == text_pin("source_api") and packet["dependencies"] == text_pin("source_dependencies") and
         packet["source_inverse"] == specification["source_inverse"] == text_pin("source_inverse") and
         packet["current_review"] == text_pin("source_review") and packet["current_checks"] == text_pin("source_checks") and
         packet["current_manifest"] == text_pin("source_manifest") and packet["current_custody"] == text_pin("source_custody") and
         packet["complete_saved_strict_log"] == text_pin("source01_strict_log") and
         packet["exact_derivation"] == {
            "regions": 4, "changed_private_proofs": 3, "unchanged_actual_headers": 21,
            "unchanged_complete_public_declarations": 2, "complete_forward_inverse": True,
            "complete_reverse_inverse": True, "no_source_changes_by_preparer": True} and
         packet["mathematical_derivation"] == specification["mathematical_derivation"] ==
         text_pin("mathematical_derivation") and
         packet["accepted_prerequisites"]["count"] == 101 and
         packet["accepted_prerequisites"]["original_count"] == 100 and
         packet["accepted_prerequisites"]["accepted_crop_count"] == 1 and
         packet["accepted_prerequisites"]["pending_count"] == 0 and
         packet["accepted_prerequisites"]["required_records"] == text_pin("complete101_binding") and
         packet["accepted_prerequisites"]["existing_crop623_admission"] == text_pin("root_admission") and
         all(value is None for value in packet["source_freeze_actuals"].values()) and
         packet["native_result"] is None and packet["compiled"] is False and packet["accepted"] is False and
         packet["original196_entry"] is False and
         all(type(value) is int and value == 0 for value in packet["actions"].values()),
         "Exact current source02 adapter differs")
    previous = bound("source01_packet")
    need(specification["source_packet"] == text_pin("source_packet") and
         packet["history"]["source01_packet"] == text_pin("source01_packet") and
         packet["history"]["source01_source"] == text_pin("source01_source") and
         previous["target"]["source"] == text_pin("source01_source") and
         previous["source_api"] == packet["history"]["source01_api"] and
         previous["dependencies"] == packet["history"]["source01_dependencies"] and
         packet["history"]["source01_genuine"] == peer["prior_source_genuine"] and
         packet["history"]["source_author_manifest"] == specification["source_author_manifest"] ==
         text_pin("source_author_manifest") and
         packet["history"]["source_author_custody"] == specification["source_author_custody"] ==
         text_pin("source_author_custody") and
         packet["history"]["historical_source"] == specification["historical_source"] == text_pin("historical_source") and
         packet["history"]["superseded_sources"] == specification["superseded_sources"] ==
         [text_pin("superseded3864"), text_pin("superseded_cf144")],
         "Historical source01 authority differs")
    need(source_api["schema"] == "p196.e8-leading716-source02-genuine-complete-api.v1" and
         source_api["status"] == "SOURCE_REPAIR_PASS_UNCOMPILED" and source_api["source"] == source_pin and
         source_api["historical_source"] == text_pin("source01_source") and
         source_api["module"] == TARGET_ORDER[0] and
         source_api["source_imports"] == ["import " + name for name in TARGET_BINDINGS[TARGET_ORDER[0]]["imports"]] and
         source_api["own_declaration_count"] == len(source_api["declarations"]) == 21 and
         source_api["public_endpoint_count"] == len(source_api["public_types"]) == 2 and
         source_api["accepted_prerequisite_count"] == 101 and source_api["pending_provider_count"] == 0 and
         source_api["proof_status"] == "UNCOMPILED_NO_NATIVE_ACCEPTANCE" and
         source_api["options"] == packet["proof_options"] == TARGET_BINDINGS[TARGET_ORDER[0]]["options"] and
         source_api["historical_API_header_qualifications"] == peer["historical_API_qualifications"],
         "Exact standalone source02 API differs")
    need(inverse["schema"] == "E8_LEADING716_SOURCE02_EXACT_COMPILER_REPAIR_V1" and
         inverse["status"] == "SOURCE_ONLY_UNCOMPILED" and len(inverse["edits"]) == 4 and
         inverse["source_before"] == text_pin("source01_source") and inverse["source_after"] == source_pin and
         inverse["complete_strict_compiler_log"] == text_pin("source01_strict_log") and
         inverse["proof_admission"] is False and
         inverse["checks"]["unique_forward_edits"] is True and inverse["checks"]["exact_inverse"] is True and
         inverse["checks"]["complete_public_declarations_identical"] is True and
         inverse["checks"]["imports_and_options_identical"] is True and
         inverse["checks"]["no_new_imports"] is True and inverse["checks"]["no_new_axioms"] is True and
         inverse["checks"]["existing_required_input_unchanged"] is True,
         "Exact source02 compiler-repair inverse differs")
    historical_text = pinned(bundle, {key: STAGING["source01_source"][key]
                                     for key in ("path", "sha256", "bytes")}).read_text(encoding="utf-8")
    current_text = regular(bundle, "source/" + TARGET_ORDER[0].replace(".", "/") + ".lean").read_text(encoding="utf-8")
    need(all(ord(char) <= 65535 for char in historical_text + current_text), "Unexpected UTF16 coordinate width")
    forward, reverse = historical_text, current_text
    for item in inverse["edits"]:
        need(forward.count(item["old"]) == 1, "Source forward region is not unique")
        forward = forward.replace(item["old"], item["replacement"], 1)
    for item in reversed(inverse["edits"]):
        need(reverse.count(item["replacement"]) == 1, "Source reverse region is not unique")
        reverse = reverse.replace(item["replacement"], item["old"], 1)
    need(forward == current_text and reverse == historical_text, "Complete source proof-only inverse differs")
    for item in source_api["declarations"]:
        need(current_text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
             current_text[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
             hashlib.sha256(item["header"].encode("utf-8")).hexdigest() == item["header_pin"]["sha256"] and
             len(item["header"].encode("utf-8")) == item["header_pin"]["bytes"] and
             hashlib.sha256(item["definition"].encode("utf-8")).hexdigest() == item["definition_pin"]["sha256"] and
             len(item["definition"].encode("utf-8")) == item["definition_pin"]["bytes"],
             "Complete own declaration, header or source offset differs")
    for item in source_api["public_types"]:
        matches = [row for row in source_api["declarations"] if row["name"] == item["name"]]
        need(len(matches) == 1 and matches[0]["header"] == item["header"] and
             matches[0]["header_pin"] == item["header_pin"] and
             matches[0]["definition_pin"] == item["definition_pin"] and
             historical_text.count(matches[0]["definition"]) == 1 and
             hashlib.sha256(item["header"].encode("utf-8")).hexdigest() == item["header_pin"]["sha256"] and
             len(item["header"].encode("utf-8")) == item["header_pin"]["bytes"],
             "Public declaration changed across the proof-only source inverse")
    admission, crop_proof, bindings = (bound(key) for key in
        ("root_admission", "Crop_root_proof", "input_bindings"))
    crop_module = "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"
    need(admission["schema"] == "e8-distinct-crop623-original-metadata-root-admission-v1" and
         admission["status"] == "ADMITTED_EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP_ONLY" and
         admission["actual_tuple"] == ACCEPTED and admission["pairs"] == 623 and
         admission["reused_original_pairs"] == 622 and admission["added_targets"] == 1 and
         admission["module"] == crop_module and admission["all622_complete_records_identical"] is True and
         admission["no_union_with_other623_maps"] is True and
         admission["no_accepted_proof_recompilation_or_replay"] is True and
         bindings["input"] == ACCEPTED and bindings["no_input_union"] is True and
         bindings["accepted_crop_module"] == crop_module and
         bindings["root_admission"] == specification["root_admission"] == text_pin("root_admission"),
         "Exact Crop623 admission differs")
    need(crop_proof["schema"] == "e8-cropclock-repair02-root-proof-acceptance-v1" and
         crop_proof["status"] == "LEAN_VERIFIED_FIVE_CONDITIONAL_CROP_CLOCK_ENDPOINTS" and
         admission["proof_acceptance"] == bindings["crop_proof"] == text_pin("Crop_root_proof") and
         len(crop_proof["statements"]) == 5 and
         crop_proof["accepted_dependencies_recompiled"] is False and
         crop_proof["accepted_dependencies_replayed"] is False and crop_module not in TARGET_BINDINGS,
         "Accepted Crop proof authority differs")
    for name, original in zip(TARGET_ORDER, specification["targets"]):
        target = TARGET_BINDINGS[name]
        need(all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             original["actual_acceptance"] is False and target["new_mathematical_credit"] is True,
             "Fixed mathematical source descriptor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             [item["header"] for item in source_api["public_types"]] ==
             [item["source_header"] for item in original["intended_types"]] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]) and
             all(text.count(item["header"]) == 1 for item in source_api["declarations"]),
             "Complete source declarations or public statement differ")
    accepted_root = c["root"] / "accepted_crop623/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 623 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete, original622 = bound("complete101_binding"), bound("original622_authority")
    need(complete["schema"] == "e8-seven-sixteen-actual-crop623-complete101-v1" and
         complete["count"] == len(complete["records"]) == 101 and
         complete["original_record_count"] == 100 and complete["accepted_crop_count"] == 1 and
         complete["canonical_map_created"] is False and complete["input"] == ACCEPTED and
         complete["all_original622_records_exact"] is True and
         complete["source_dependencies"] == packet["history"]["source01_dependencies"] and
         complete["target_order"] == TARGET_ORDER and complete["pending_external_source_dependencies"] == [],
         "Exact accepted record scope differs")
    need(len(original622) == 622 and set(accepted) - set(original622) == {crop_module} and
         all(accepted.get(name) == record for name, record in original622.items()),
         "Full original622 record preservation differs")
    need(source_dependencies["accepted_dependency_count"] == 101 and
         source_dependencies["pending_provider_count"] == 0 and
         source_dependencies["schema"] == "p196.e8-leading716-source02-genuine-complete101.v1" and
         source_dependencies["status"] == "EXACT_ADMITTED_CROP623_RECORDS_SOURCE_ONLY" and
         source_dependencies["target"] == TARGET_ORDER[0] and source_dependencies["target_source"] == source_pin and
         source_dependencies["direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_dependencies["original100_count"] == 100 and source_dependencies["accepted_crop_count"] == 1 and
         source_dependencies["accepted_object_union_created"] is False and
         source_dependencies["historical_source_dependency_descriptor"] == packet["history"]["source01_dependencies"] and
         source_dependencies["required_records_authority"] == text_pin("complete101_binding") and
         len(source_dependencies["records"]) == 101 and complete["records"] == source_dependencies["records"] and
         source_dependencies["source02_emitted_commit"] is None and source_dependencies["source02_emitted_tree"] is None and
         source_dependencies["source02_emitted_plan"] is None and source_dependencies["source02_emitted_bundle"] is None and
         source_dependencies["source02_native_acceptance"] is None,
         "Exact historical standalone dependency records differ")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    record = accepted[crop_module]
    need(record == admission["new_record"] and
         record["source_sha256"] == crop_proof["source"]["sha256"] and
         record["object_sha256"] == crop_proof["object"]["sha256"],
         "Accepted Crop source/object identity differs")
    for kind in ("source", "object"):
        pinned(accepted_root / "payload",
            {"path": record[kind], "sha256": record[kind + "_sha256"], "bytes": crop_proof[kind]["bytes"]})
    supplier_texts = {}
    need(len(source_api["supplier_sources"]) == 11 and
         source_api["consumed_supplier_span_count"] == len(source_api["consumed_supplier_spans"]) == 48,
         "Complete accepted supplier scope differs")
    for item in source_api["supplier_sources"]:
        need(item["accepted"] is True and item["module"] not in supplier_texts,
             "Accepted API source inventory differs")
        record = accepted[item["module"]]
        need(record["source_sha256"] == item["source"]["sha256"], "Accepted API source differs")
        path = pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": item["source"]["bytes"]})
        supplier_texts[item["module"]] = path.read_text(encoding="utf-8")
    for item in source_api["consumed_supplier_spans"]:
        body = supplier_texts[item["module"]]
        need(all(ord(char) <= 65535 for char in body) and
             body[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
             body[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
             body.count(item["definition"]) == 1 and
             hashlib.sha256(item["definition"].encode("utf-8")).hexdigest() == item["definition_pin"]["sha256"] and
             len(item["definition"].encode("utf-8")) == item["definition_pin"]["bytes"] and
             hashlib.sha256(item["header"].encode("utf-8")).hexdigest() == item["header_pin"]["sha256"],
             "Complete accepted supplier declaration differs")
    need(len(source_api["exact_private_aliases"]) == 8 and
         len(source_api["inherited_private_aliases"]) == 1,
         "Exact private alias inventory differs")
    for item in source_api["exact_private_aliases"]:
        matches = [row for row in source_api["consumed_supplier_spans"]
                   if row["module"] == item["module"] and row["name"] == item["declaration"].split(".")[-1]]
        need(len(matches) == 1 and matches[0]["private"] is True and
             current_text.count(item["macro_text"]) == 1 and
             ("`" + item["module"]) in item["macro_text"] and
             ("`" + item["declaration"]) in item["macro_text"] and
             hashlib.sha256(item["macro_text"].encode("utf-8")).hexdigest() == item["macro_pin"]["sha256"],
             "Own accepted private alias differs")
    for item in source_api["inherited_private_aliases"]:
        owners = [row for row in source_api["supplier_sources"] if row["source"] == item["definition_source"]]
        matches = [row for row in source_api["consumed_supplier_spans"]
                   if row["module"] == item["module"] and row["name"] == item["declaration"].split(".")[-1]]
        need(len(owners) == len(matches) == 1 and matches[0]["private"] is True,
             "Inherited private alias supplier differs")
        aliases = [row for row in source_api["consumed_supplier_spans"]
                   if row["module"] == owners[0]["module"] and row["name"] == item["alias"]]
        need(len(aliases) == 1 and
             ("`" + item["module"]) in aliases[0]["definition"] and
             ("`" + item["declaration"]) in aliases[0]["definition"],
             "Inherited accepted private alias differs")
    need(all(supplier_texts[crop_module].count(item["statement"]) == 1 for item in crop_proof["statements"]),
         "Accepted Crop public statements differ")
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual Crop623")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    per_source = {}
    positions = {name: index for index, name in enumerate(TARGET_ORDER)}
    observed_edges = []
    for name in TARGET_ORDER:
        local_seen = set()
        local_pending = set()
        def local_visit(child):
            if child in TARGET_BINDINGS:
                need(positions[child] < positions[name],
                     "Same-cohort imports require an earlier pending target")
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
        for child in local_seen:
            visit(child)
        need(local_pending == set(TARGET_ORDER[:positions[name]]) == set(),
             "SevenSixteen has no pending same-cohort supplier")
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source project dependency closure differs")
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] == [] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 101,
         "Exact accepted101 union and zero pending edges differ")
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
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ADMITTED_CROP623_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual Crop623 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, plan = build_actual_specification(c)
    dependencies = validate_primitive_plan(c, bundle, plan)
    prepared = [(TARGET_BINDINGS[name]["path"],
                 regular(bundle, "source/" + name.replace(".", "/") + ".lean")) for name in TARGET_ORDER]
    prepared.append((NEW_PLAN, regular(bundle, "proof_plan.json")))
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted_crop623/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 29, "Exact fresh data-write scope differs")
    for path, _ in prepared:
        destination = c["source_repo"] / relative(path)
        need(not os.path.lexists(destination), "Preserve every existing source or evidence destination: " + path)
    object_root = c["root"] / "accepted_crop623/intake/payload"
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
    need(len(writes) == len({item["path"] for item in writes}) == STAGING["fresh_write_count"] == 36,
         "Exact complete control/source write scope differs")
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-seven-sixteen-crop623-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 1, "selected_endpoint_count": 2,
        "accepted_dependency_count": len(dependencies),
        "accepted_dependency_bindings": dependencies, "all_accepted_source_files_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invoked": False, "checker_invoked": False,
        "intake_main_invoked": False, "predicate_evaluated": False, "catalog_invoked": False,
        "git_mutation": False, "source_commit_or_context_created": False,
        "new_acceptance_claimed": False})
    checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original Crop623 metadata changed while staging")
    return {"status": "SEVEN_SIXTEEN_CROP623_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 1, "printed_endpoints": 2, "required_project_dependencies": 101,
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
    need(record["schema"] == "e8-seven-sixteen-crop623-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed standalone SevenSixteen scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 2 and
         record["accepted_dependency_count"] == 101, "Source preservation or scope differs")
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
    prior = prior_phase(c, "prepare", "SEVEN_SIXTEEN_CROP623_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original Crop623 changed before source freeze")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "seven_sixteen_crop623_source_pins.json")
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
        "Freeze reviewed reviewed SevenSixteen over admitted Crop623"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "seven_sixteen_crop623_source.bundle"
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
    need(accepted_metadata(c) == ACCEPTED, "Original Crop623 metadata changed during local freeze")
    result = {"schema": "e8-seven-sixteen-crop623-source-freeze-receipt-v1",
        "status": "SEVEN_SIXTEEN_CROP623_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "seven_sixteen_crop623_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 1, "printed_endpoints": 2, "literal_modules": 0, "proof_modules": 1,
        "required_project_dependencies": 101, "accepted_parent_module": STAGING["accepted_parent_module"],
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




