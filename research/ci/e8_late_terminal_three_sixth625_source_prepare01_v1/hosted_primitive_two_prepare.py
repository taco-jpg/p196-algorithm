#!/usr/bin/env python3
"""Bound source-only preparation for LateTerminalBoundary, DoubleNineLateObstruction and the C12 EighthRefinement over admitted Sixth-on-Carry625.
Restores the exact accepted original622 plus Tail, Carry and Sixth input without proof replay.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-late-terminal-three-sixth625-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-late-terminal-three-sixth625-source-prepare01.yml"
SCHEMA = "e8-late-terminal-three-sixth625-source-prepare-plan-v1"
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
PARTITION_TRANSPORT = "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc"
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
DELTA_ZIP = {
    "bytes": 321264118,
    "sha256": "f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"
}
RESULT_ZIP = {
    "bytes": 26122360,
    "sha256": "a6bc0b7c1f9e94d0dd7f8f5875bd2999ecdd23acfbfcb7231ec96a9e9a4f0a5c"
}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955"
MASTER = "3312390679c7d84028bc54a977aa47cf465ee7f890d3ad7c57d52182fd7db0eb"
GATE_MANIFEST = "ab3f92c1b18707c6b24fbbddf26f5f67aae9f8c1013bc2a1771a0ea0de03284d"
NATIVE_CONTEXT = "cf4301955e3edea81444e531a54b793d56bbfa19bc3f29d1f0de438a667caf4e"
HELPERS = {
    "base_parts": {
        "path": "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py",
        "sha256": "c8b2331194550028fe042aa974f96f8a85f942d1526bacd0eb488fd678682218",
        "bytes": 3696
    },
    "base_content": {
        "path": "research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py",
        "sha256": "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8",
        "bytes": 9720
    },
    "delta_parts": {
        "path": "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1/reassemble_sixth_carry625.py",
        "sha256": "547b25338f99d1ce8a2cea871bb29f5b4302f5e968e671ef8dd05f41a9b40a5d",
        "bytes": 6094
    },
    "delta_content": {
        "path": "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1/intake_delta_content_transport_after622_v1.py",
        "sha256": "4dd778f369da4ca5c49975297f6c6430e3e0df6695bdb94ef7f5c187bd00f0d3",
        "bytes": 15491
    }
}
ARTIFACTS = {
    "base": {
        "archive": {
            "bytes": 50903004,
            "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"
        },
        "manifest_sha256": "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2",
        "parts_manifest": {
            "path": "research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json",
            "sha256": "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22",
            "bytes": 2393
        }
    },
    "delta": {
        "archive": {
            "bytes": 321264118,
            "sha256": "f3833564f20da250981d7ee72fa8eb2c1c734a1f6f8e1b2967e29e4ac031c2f0"
        },
        "manifest_sha256": "943850c3becc87562f022b3635ee88023031cad93f9abfc3fefa3ba2c3784955",
        "parts_manifest": {
            "path": "reports/research/EightSixthAfterCarry624Intake02/52231329807/original_member_parts/18025342376/packed/intake_delta_content.zip/PARTS.json",
            "sha256": "bf5dbb651927574437b00253804a4ffdc9c347a963736f164adfd9b86574ae97",
            "bytes": 32955
        },
        "logical_archive_path": "reports/research/EightSixthAfterCarry624Intake02/52231329807/original_output/packed/intake_delta_content.zip"
    }
}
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
ORIGINAL_INTAKE = {
    "plan": {
        "path": "reports/research/EightSixthAfterCarry624Intake02/52231329807/original_output/prefix_intake/source_pins.json",
        "sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc",
        "bytes": 3656
    },
    "controller_sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
}
C11 = "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1"
ACCEPTED = {
    "pairs": 625,
    "source_plan_sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc",
    "intake_receipt_sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff",
    "modules_sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1/STATIC_FILES.json",
    "sha256": "225e12bac9aae64821943380dd6a9d414640fb64778f77758c99e755fb47ce1a",
    "bytes": 5559
}
INPUT_CHECKPOINT = "research/checkpoints/e8-late-terminal-three-sixth625-source-prepare01"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-late-terminal-three-sixth625-source-prepare01",
    "static_inputs": {
        "path": "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1/STATIC_FILES.json",
        "sha256": "225e12bac9aae64821943380dd6a9d414640fb64778f77758c99e755fb47ce1a",
        "bytes": 5559
    },
    "source_branch": "e8-native-source/e8-late-terminal-three-sixth625-01",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/late_terminal_three_sixth62501_source_pins.json",
    "proof_plan": {
        "path": "research/checkpoints/e8-late-terminal-three-sixth625-source-prepare01/bundle/proof_plan.json",
        "sha256": "6559d684cdaae484664749550d4fd837d39cc01af08bd1f2c509dc0a8d7412ba",
        "bytes": 301198
    },
    "evidence_copies": [
        {
            "bundle_path": "history/COHORT_SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/history__COHORT_SOURCE_PACKET.json",
            "sha256": "ed91d609cfb3f4866e508542b7e804db6e3c631969868ca6ec0b7dd4c5551869",
            "bytes": 19743
        },
        {
            "bundle_path": "history/COHORT_SOURCE_API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/history__COHORT_SOURCE_API.json",
            "sha256": "8d2c61c3d57e89fe07c94ec49ee82f9a84d4b407b9191c9a5bbcb63820a715dd",
            "bytes": 296194
        },
        {
            "bundle_path": "history/COHORT_SOURCE_DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/history__COHORT_SOURCE_DEPENDENCIES.json",
            "sha256": "67bb166e959b2ada528adaf716daafeb98d9d3a82617f3e6e955506faf1812dd",
            "bytes": 168283
        },
        {
            "bundle_path": "reviews/BOUNDARY_DOUBLE_NINE_AUTHOR.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__BOUNDARY_DOUBLE_NINE_AUTHOR.json",
            "sha256": "7a0f4aa6ddd53809e6323d7da73ae5d38a19de3069a6bf8842ff1749bc156d38",
            "bytes": 10284
        },
        {
            "bundle_path": "reviews/BOUNDARY_DOUBLE_NINE_CHECKS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__BOUNDARY_DOUBLE_NINE_CHECKS.json",
            "sha256": "4ad8d144a7b57a0ae391dff6d51d9a38ae0efff87d303dd7e8c3564b4f18873a",
            "bytes": 108097
        },
        {
            "bundle_path": "reviews/BOUNDARY_DOUBLE_NINE_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__BOUNDARY_DOUBLE_NINE_CUSTODY.json",
            "sha256": "f754b4e1491836aafae8ba098e1b64895096519014d6319db493f20f6d764098",
            "bytes": 1396
        },
        {
            "bundle_path": "reviews/C12_SOURCE_REVIEW.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__C12_SOURCE_REVIEW.json",
            "sha256": "a5cdcddf1a6727ace38ba7d63d4e524e4eb59cb65c49fcba572299126b40eb15",
            "bytes": 5979
        },
        {
            "bundle_path": "reviews/C12_SOURCE_CHECKS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__C12_SOURCE_CHECKS.json",
            "sha256": "16b0c57561b568b17591071354b9c015b2a813af4ed9f1ace39d04447abb1b58",
            "bytes": 71998
        },
        {
            "bundle_path": "reviews/C12_SOURCE_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__C12_SOURCE_CUSTODY.json",
            "sha256": "de8ae87309c0eac7eb42744ab7a8b4d1d0d1bae90afa78f2aaddc3d70c56a52f",
            "bytes": 1512
        },
        {
            "bundle_path": "reviews/C12_INTERFACE_INVERSE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__C12_INTERFACE_INVERSE.json",
            "sha256": "78f62c4571904e7e25a5fd003b11ffa3ab70d00743b6d4cc77e0d061f2515804",
            "bytes": 41427
        },
        {
            "bundle_path": "reviews/COHORT_ROOT_SOURCE_ADOPTION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__COHORT_ROOT_SOURCE_ADOPTION.json",
            "sha256": "79349ba93d603b12ee9c31e9fe1bb15044e4921399c80424abaa6d8daf6e9daa",
            "bytes": 19951
        },
        {
            "bundle_path": "reviews/SIXTH_CARRY625_ROOT_ADMISSION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__SIXTH_CARRY625_ROOT_ADMISSION.json",
            "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06",
            "bytes": 11741
        },
        {
            "bundle_path": "reviews/CARRY624_ROOT_ADMISSION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__CARRY624_ROOT_ADMISSION.json",
            "sha256": "153df61a92e988e3dc03964106688d5a1d4dfb5e45c7c8d49d5f286286931916",
            "bytes": 9575
        },
        {
            "bundle_path": "reviews/SIXTH_ROOT_PROOF_ACCEPTANCE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__SIXTH_ROOT_PROOF_ACCEPTANCE.json",
            "sha256": "114d83241b477cde9ae8e76b8843d5f0ec34e57de05c64f4e1ce10d0fe190214",
            "bytes": 8942
        },
        {
            "bundle_path": "reviews/CARRY_ROOT_PROOF_ACCEPTANCE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__CARRY_ROOT_PROOF_ACCEPTANCE.json",
            "sha256": "acceeea0b4bf414c529a6b84f758fa3ac36f83c80ccd98a92e887e76e3060f1c",
            "bytes": 22419
        },
        {
            "bundle_path": "reviews/TAIL_ROOT_PROOF_ACCEPTANCE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/reviews__TAIL_ROOT_PROOF_ACCEPTANCE.json",
            "sha256": "6c58965f02faa334638faff131244c1e4276d607e1b46d67f2e7433933a68f3b",
            "bytes": 9683
        },
        {
            "bundle_path": "dependencies/COMPLETE_ACCEPTED104.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/dependencies__COMPLETE_ACCEPTED104.json",
            "sha256": "7e83e0909175f47dc69c5dfef2c2061233e55f8d65430ac6951c0d206d030925",
            "bytes": 157563
        },
        {
            "bundle_path": "dependencies/HISTORICAL_ACCEPTED105.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/dependencies__HISTORICAL_ACCEPTED105.json",
            "sha256": "9b0ce0446fc779cd182e57803767724c1d6ad1b48f9f41f63b6628a82f89059a",
            "bytes": 160955
        },
        {
            "bundle_path": "component/CURRENT_INPUT_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/component__CURRENT_INPUT_BINDINGS.json",
            "sha256": "c8d612fb233bc16f2abc3ad828d0ede01dc6dc55ec26ef917dec94d6f84a54cc",
            "bytes": 12603
        },
        {
            "bundle_path": "specification/COHORT_TARGET_DESCRIPTOR.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/specification__COHORT_TARGET_DESCRIPTOR.json",
            "sha256": "1c047d8e1692234082601189dc23680d6d9691e41ecf0c20881463814b3c22fe",
            "bytes": 40356
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/actual_input__source_pins.json",
            "sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc",
            "bytes": 3656
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/actual_input__intake_receipt.json",
            "sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff",
            "bytes": 574120
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501/actual_input__modules.json",
            "sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f",
            "bytes": 1822019
        }
    ],
    "required_project_dependency_count": 104,
    "required_project_dependency_names": [
        "P196.Agent2SaturatedProfile.ExteriorCharge",
        "P196.Drafts.Agent120NeutralBandCalibration.A120Base",
        "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
        "P196.Drafts.Agent120NeutralBandCalibration.A120Template",
        "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
        "P196.LatticeBand.Band",
        "P196.LatticeBand.Cert",
        "P196.LatticeBand.Digits",
        "P196.LatticeBand.Pairs",
        "P196.LatticeBand.Step",
        "P196.MovingWall.Cert",
        "P196.MovingWall.NineWireCore",
        "P196.MovingWall.Norm",
        "P196.MovingWall.Step",
        "P196.N152CarrySeparation.AlternateEntry",
        "P196.N152CarrySeparation.CarrySeparation",
        "P196.N152CarrySeparation.NeutralEvenBarrier",
        "P196.N152CarrySeparation.NeutralRunInverse",
        "P196.N152CarrySeparation.PhaseSevenCutJoin",
        "P196.N152CarrySeparation.PhaseSevenRenewalHead",
        "P196.N152CarrySeparation.PhaseSevenTwelve",
        "P196.N152CarrySeparation.RenewalPrefixBarrier",
        "P196.N152CarrySeparation.RepairedEntry",
        "P196.N152CarrySeparation.RepairedUniform",
        "P196.N152CarrySeparation.SevenFrameConstruct",
        "P196.N152CarrySeparation.SevenFrameEntry",
        "P196.N152CarrySeparation.SevenFrameLiteralBridge",
        "P196.N152CarrySeparation.TerminalPrefixConstruct",
        "P196.N152CarrySeparation.TerminalPrefixProduct",
        "P196.N152CarrySeparation.TraceExit",
        "P196.N152CarrySeparation.TwoColumnJoin",
        "P196.N152CarrySeparation.WidthEighteenRepair",
        "P196.N152CycleLift.Assembly",
        "P196.N152CycleLift.Lift",
        "P196.N152CycleLift.Target",
        "P196.N228CycleLift.Assembly",
        "P196.N228CycleLift.ClosedAssembly",
        "P196.N228CycleLift.PhaseReduction",
        "P196.N228CycleLift.Target",
        "P196.N76AssemblyMod11.Core",
        "P196.N76AssemblyMod11.Data",
        "P196.N76CycleLift.Acceptance",
        "P196.N76CycleLift.Assembly",
        "P196.N76CycleLift.BorderBlock00",
        "P196.N76CycleLift.BorderBlock01",
        "P196.N76CycleLift.BorderBlock02",
        "P196.N76CycleLift.BorderBlock03",
        "P196.N76CycleLift.BorderBlock04",
        "P196.N76CycleLift.BorderBlock05",
        "P196.N76CycleLift.BorderBlock06",
        "P196.N76CycleLift.BorderBlock07",
        "P196.N76CycleLift.BorderBlock08",
        "P196.N76CycleLift.BorderBlock09",
        "P196.N76CycleLift.BorderBlock10",
        "P196.N76CycleLift.BorderBlock11",
        "P196.N76CycleLift.BorderBlock12",
        "P196.N76CycleLift.BorderBlock13",
        "P196.N76CycleLift.BorderBlock14",
        "P196.N76CycleLift.BorderBlock15",
        "P196.N76CycleLift.BorderBlock16",
        "P196.N76CycleLift.BorderBlock17",
        "P196.N76CycleLift.BorderBlock18",
        "P196.N76CycleLift.BorderChecks",
        "P196.N76CycleLift.BorderData",
        "P196.N76CycleLift.BorderFacts",
        "P196.N76CycleLift.Junction",
        "P196.N76CycleLift.Lift",
        "P196.N76CycleLift.Normalization",
        "P196.N76CycleLift.PhaseFacts",
        "P196.N76CycleLift.VariableAcceptance",
        "P196.N76CycleLift.VariableLift",
        "P196.N76CycleLift.VariableWindow",
        "P196.N76CycleLift.Window",
        "P196.N76DeterministicSuccessor.WidthControl",
        "P196.N76LiteralBridge.Adapter",
        "P196.N76LiteralBridge.PeriodicAdapter",
        "P196.N76WidthFourExclusion.WidthFourFrames",
        "P196.NeutralNineCap.EightBulkCutPeriod",
        "P196.NeutralNineCap.EightBulkCuts",
        "P196.NeutralNineCap.EightBulkEvenTerminalBoundary",
        "P196.NeutralNineCap.EightBulkLocalColumns",
        "P196.NeutralNineCap.EightBulkMass",
        "P196.NeutralNineCap.EightBulkPeriod",
        "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction",
        "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",
        "P196.NeutralNineCap.EightBulkPrefixLift",
        "P196.NeutralNineCap.EightBulkPrefixReturn",
        "P196.NeutralNineCap.EightBulkRotation",
        "P196.NeutralNineCap.EightBulkTwoColumnGraph",
        "P196.NeutralNineCap.EightBulkWidth",
        "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction",
        "P196.NeutralNineCap.FrontierZeroCycle",
        "P196.P8UniversalPump.Data",
        "P196.PaperMod11.Words",
        "P196.PeriodicCapGluing.Core",
        "P196.RootedAllPhaseMod11.Core",
        "P196.UniformCapAccounting.Charge",
        "P196.UniformCapGluing.Collar",
        "P196.UniformCapGluing.Core",
        "P196.UniformCapGluing.First228",
        "P196.UniformCapGluing.Right114",
        "P196.UniformCapGluing.SixChecker",
        "P196.V3JunctionClosure.Phases",
        "P196.V3JunctionClosure.Step"
    ],
    "accepted_parent_module": "P196.NeutralNineCap.EightBulkLocalColumns",
    "accepted_parent_source_sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
    "target_count": 3,
    "printed_endpoints": 13,
    "original_bundle_members": 24,
    "fresh_write_count": 36,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_modules": [
        "P196.NeutralNineCap.EightBulkLateTerminalBoundary",
        "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
        "P196.NeutralNineCap.EightBulkEighteenEighthRefinement"
    ],
    "target_order": [
        "P196.NeutralNineCap.EightBulkLateTerminalBoundary",
        "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
        "P196.NeutralNineCap.EightBulkEighteenEighthRefinement"
    ],
    "endpoint_counts": [
        10,
        2,
        1
    ],
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
            "imports": [
                "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkEighteenEighthRefinement",
            "imports": [
                "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
            ]
        }
    ],
    "same_batch_predecessors_require_successful_strict_gates": True,
    "closed_source_descriptor": {
        "path": "specification/COHORT_TARGET_DESCRIPTOR.json",
        "git_blob": "430e1380c648ea21f0e7ac6e01678d64944dcadc",
        "sha256": "1c047d8e1692234082601189dc23680d6d9691e41ecf0c20881463814b3c22fe",
        "bytes": 40356
    },
    "per_source_project_dependency_counts": {
        "P196.NeutralNineCap.EightBulkLateTerminalBoundary": 104,
        "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction": 104,
        "P196.NeutralNineCap.EightBulkEighteenEighthRefinement": 104
    },
    "source_control_bindings": [
        {
            "role": "nested_sibling",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py",
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_even_local_siblings_v1.py",
            "sha256": "56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b",
            "bytes": 55308
        },
        {
            "role": "nested_sibling_profile",
            "path": "research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json",
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/even_local_sibling_profile_v1.json",
            "sha256": "23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f",
            "bytes": 25057
        },
        {
            "role": "sibling",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py",
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_physical_width_compatible620_v1.py",
            "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058",
            "bytes": 65482
        },
        {
            "role": "sibling_profile",
            "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json",
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/physical_width_compatible620_profile_v1.json",
            "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b",
            "bytes": 49578
        },
        {
            "role": "compatible",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py",
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_scalar_moving_compatible622_v1.py",
            "sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231",
            "bytes": 65768
        },
        {
            "role": "compatible_profile",
            "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/scalar_moving_compatible622_profile_v1.json",
            "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
            "bytes": 44980
        },
        {
            "role": "current_sixth_carry625_input_and_future_result_intake",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
            "control_path": "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py",
            "sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
            "bytes": 95776
        },
        {
            "role": "mandatory_historical_after622",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py",
            "control_path": "research/ci/e8_sixth03_carry624_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_c458_history.py",
            "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
            "bytes": 78898
        },
        {
            "role": "mandatory_prior_c6b_parent_context",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c6b42d5_history.py",
            "control_path": "research/ci/e8_sixth03_carry624_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py",
            "sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",
            "bytes": 90387
        }
    ],
    "native_result_intake": {
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
        "sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
        "bytes": 95776
    },
    "source_review": {
        "path": "reviews/C12_SOURCE_REVIEW.json",
        "git_blob": "ae2b15cf8241af4db99109dffe798a7656c6ba26",
        "sha256": "a5cdcddf1a6727ace38ba7d63d4e524e4eb59cb65c49fcba572299126b40eb15",
        "bytes": 5979
    },
    "source_checks": {
        "path": "reviews/C12_SOURCE_CHECKS.json",
        "git_blob": "34c03217a3ea1edec306a09219b6b4e09793e3e7",
        "sha256": "16b0c57561b568b17591071354b9c015b2a813af4ed9f1ace39d04447abb1b58",
        "bytes": 71998
    },
    "source_api": {
        "path": "history/COHORT_SOURCE_API.json",
        "git_blob": "e1609c9edeb3aab5ae6d817f71202eb9ce2b03b6",
        "sha256": "8d2c61c3d57e89fe07c94ec49ee82f9a84d4b407b9191c9a5bbcb63820a715dd",
        "bytes": 296194
    },
    "source_packet": {
        "path": "history/COHORT_SOURCE_PACKET.json",
        "git_blob": "270e94a7f5a015e680c09387063e06f7e10f27b4",
        "sha256": "ed91d609cfb3f4866e508542b7e804db6e3c631969868ca6ec0b7dd4c5551869",
        "bytes": 19743
    },
    "root_admission": {
        "path": "reviews/SIXTH_CARRY625_ROOT_ADMISSION.json",
        "git_blob": "4c4f7cf43b6241a160b932460bf96300f943fcd4",
        "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06",
        "bytes": 11741
    },
    "Carry_root_proof": {
        "path": "reviews/CARRY_ROOT_PROOF_ACCEPTANCE.json",
        "git_blob": "1f670c19a03c9af737ad58d59bbd1514dac1de37",
        "sha256": "acceeea0b4bf414c529a6b84f758fa3ac36f83c80ccd98a92e887e76e3060f1c",
        "bytes": 22419
    },
    "Tail_root_proof": {
        "path": "reviews/TAIL_ROOT_PROOF_ACCEPTANCE.json",
        "git_blob": "dbe012a8138711ec8d0785adc362b4970ea16ea7",
        "sha256": "6c58965f02faa334638faff131244c1e4276d607e1b46d67f2e7433933a68f3b",
        "bytes": 9683
    },
    "input_bindings": {
        "path": "component/CURRENT_INPUT_BINDINGS.json",
        "git_blob": "0437b2f0dcce30a03652b65572b72b40d7442879",
        "sha256": "c8d612fb233bc16f2abc3ad828d0ede01dc6dc55ec26ef917dec94d6f84a54cc",
        "bytes": 12603
    },
    "source_dependencies": {
        "path": "history/COHORT_SOURCE_DEPENDENCIES.json",
        "git_blob": "d9cbdaa21c00463ba1726f74506e5b72beca0e80",
        "sha256": "67bb166e959b2ada528adaf716daafeb98d9d3a82617f3e6e955506faf1812dd",
        "bytes": 168283
    },
    "source_review_custody": {
        "path": "reviews/C12_SOURCE_CUSTODY.json",
        "git_blob": "bcb0715c7d28e379d857ba9ea44a261c7034ff1c",
        "sha256": "de8ae87309c0eac7eb42744ab7a8b4d1d0d1bae90afa78f2aaddc3d70c56a52f",
        "bytes": 1512
    },
    "parent_admission": {
        "path": "reviews/CARRY624_ROOT_ADMISSION.json",
        "git_blob": "08ce7ac639858d510691723c25cc0278d5014a82",
        "sha256": "153df61a92e988e3dc03964106688d5a1d4dfb5e45c7c8d49d5f286286931916",
        "bytes": 9575
    },
    "complete105_binding": {
        "path": "dependencies/HISTORICAL_ACCEPTED105.json",
        "git_blob": "e83a6ba311e657c931d2c2505651bec0b5b99144",
        "sha256": "9b0ce0446fc779cd182e57803767724c1d6ad1b48f9f41f63b6628a82f89059a",
        "bytes": 160955
    },
    "Sixth_root_proof": {
        "path": "reviews/SIXTH_ROOT_PROOF_ACCEPTANCE.json",
        "git_blob": "5f57f758b7028f99024129692010fd78ea577659",
        "sha256": "114d83241b477cde9ae8e76b8843d5f0ec34e57de05c64f4e1ce10d0fe190214",
        "bytes": 8942
    },
    "source_root_adoption": {
        "path": "reviews/COHORT_ROOT_SOURCE_ADOPTION.json",
        "git_blob": "549e62b558e12cce0218a00f46ba607c66f190a1",
        "sha256": "79349ba93d603b12ee9c31e9fe1bb15044e4921399c80424abaa6d8daf6e9daa",
        "bytes": 19951
    },
    "source_scope": {
        "target_count": 3,
        "endpoint_count": 13,
        "endpoint_counts": [
            10,
            2,
            1
        ],
        "same_cohort_imports": [
            {
                "module": "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
                "imports": [
                    "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkEighteenEighthRefinement",
                "imports": [
                    "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
                ]
            }
        ],
        "union_dependency_count": 104,
        "original_dependency_count": 102,
        "accepted_tail_count": 1,
        "accepted_carry_count": 1,
        "accepted_sixth_logical_count": 0,
        "actual_input_pairs": 625,
        "pending_external_source_dependencies": [],
        "all_original_hypotheses_preserved": True,
        "accepted_tail_is_not_target": True,
        "accepted_carry_is_not_target": True,
        "accepted_sixth_is_not_target": True,
        "Q13_Q18_imported": False
    },
    "source_root_adoption_snapshot": {
        "schema": "p196.root.late-terminal-three-source.source-adoption.v1",
        "status": "ROOT_SOURCE_REVIEW_ACCEPTED_FOR_HOSTED_PREPARATION_ONLY_UNCOMPILED",
        "root_checkpoint": {
            "commit": "4ff6021ec98c59a0db15620f02784de97136b50d",
            "tree": "8dfb721c6f5a5ce779ce0cf6c71e868109aba7de"
        },
        "packet": {
            "git_blob_sha": "270e94a7f5a015e680c09387063e06f7e10f27b4",
            "bytes": 19743,
            "sha256": "ed91d609cfb3f4866e508542b7e804db6e3c631969868ca6ec0b7dd4c5551869"
        },
        "API": {
            "git_blob_sha": "e1609c9edeb3aab5ae6d817f71202eb9ce2b03b6",
            "bytes": 296194,
            "sha256": "8d2c61c3d57e89fe07c94ec49ee82f9a84d4b407b9191c9a5bbcb63820a715dd"
        },
        "dependencies": {
            "git_blob_sha": "d9cbdaa21c00463ba1726f74506e5b72beca0e80",
            "bytes": 168283,
            "sha256": "67bb166e959b2ada528adaf716daafeb98d9d3a82617f3e6e955506faf1812dd"
        },
        "source_order": [
            "P196.NeutralNineCap.EightBulkLateTerminalBoundary",
            "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
            "P196.NeutralNineCap.EightBulkEighteenEighthRefinement"
        ],
        "sources": [
            {
                "module": "P196.NeutralNineCap.EightBulkLateTerminalBoundary",
                "source": {
                    "git_blob": "6f3ecbb56df976c2a454ca0f31a43c717955791f",
                    "sha256": "e83dcc9869cdcbb757652f48f34e55a390596f4c53db2c347d9ed11ef7ca43df",
                    "bytes": 26470
                },
                "imports": [
                    "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
                ],
                "options": [
                    "set_option autoImplicit false",
                    "set_option Elab.async false",
                    "set_option maxHeartbeats 4000000",
                    "set_option maxRecDepth 1000"
                ],
                "endpoints": [
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.late_eight_ten_impossible",
                        "full_header": "theorem late_eight_ten_impossible\n    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)\n    (start : 8≤A 21 5 ∧ A 21 5≤10) : False",
                        "header_pin": {
                            "git_blob": "d755d7e1e74ca7a21234d572b01d467f8e3bc1b0",
                            "sha256": "add147711ab1465f4134f6b36c096cd52102daf5648d736e7019a0f03d3b5bdd",
                            "bytes": 139
                        },
                        "body_pin": {
                            "git_blob": "2cb2e5d44a85dac29d5652442c26fc5b58373d28",
                            "sha256": "e4094d8348463d9181e46ff5172565e329c1c5dc36b9e459b10549c6a0c8ab39",
                            "bytes": 1199
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.tail_terminal_classification",
                        "full_header": "theorem tail_terminal_classification\n    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H) :\n    (A 21 5=0 ∧ L 21 5=1 ∧ A 22 5=1 ∧ A 23 5=2 ∧ L 23 5=0 ∧ A 24 5=4) ∨\n    (A 21 5=2 ∧ L 21 5=1 ∧ A 22 5=5 ∧ A 23 5=6 ∧ L 23 5=1 ∧ A 24 5=13) ∨\n    (A 21 5=5 ∧ L 21 5=0 ∧ A 22 5=10 ∧ A 23 5=2 ∧ L 23 5=0 ∧ A 24 5=4) ∨\n    (A 21 5=7 ∧ L 21 5=0 ∧ A 22 5=14 ∧ A 23 5=6 ∧ L 23 5=1 ∧ A 24 5=13)",
                        "header_pin": {
                            "git_blob": "41aeb30f2b12175c9177371dbd66aa5c51d3f41b",
                            "sha256": "21ae99e0e02f87018d14e1971bb56a986d51ca1b9459c96ae296d6b2a5f57618",
                            "bytes": 431
                        },
                        "body_pin": {
                            "git_blob": "7d67a02c49f509c4f5687b10241b60ea21d9bb51",
                            "sha256": "6ca6c05ef559a74c0fc1fe4c0ef8ca303014583ab7af32aa3e03fa4469f2df8e",
                            "bytes": 1246
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.tail_last_five_penult_le_eight",
                        "full_header": "theorem tail_last_five_penult_le_eight\n    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)\n    (last : A 21 5=5) : A 21 4≤8",
                        "header_pin": {
                            "git_blob": "c5fb3a2a68c76387812d80bda608595fd2a5c405",
                            "sha256": "1c8eefffd1e86940f80b0c0d24b3911bdeaf0774ffe446d72f5fcf61843bb5d9",
                            "bytes": 130
                        },
                        "body_pin": {
                            "git_blob": "652421d61ab8eea1ea2534eb2e037d4b67aebf3f",
                            "sha256": "4bcbfe86982e3894a34026bee55dfe43a483141252aad4e0d064a4e83c8c94aa",
                            "bytes": 1640
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.tail_last_seven_penult_le_nine",
                        "full_header": "theorem tail_last_seven_penult_le_nine\n    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)\n    (last : A 21 5=7) : A 21 4≤9",
                        "header_pin": {
                            "git_blob": "000c2850b13a4d03b6f639eaf5fa1ae6ec3d4397",
                            "sha256": "a04af8beaeeb87ec7d490d531becb2cf67007972e06802579c0bc9e324eb95e8",
                            "bytes": 130
                        },
                        "body_pin": {
                            "git_blob": "f4b35bbd39802e988ddbc35d132693d643dbc606",
                            "sha256": "7d0ec52b3ecc7046c8c65dde7223580267bf3b59dc881eb141e413118360e3a5",
                            "bytes": 275
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.actual_tail_trace",
                        "full_header": "theorem actual_tail_trace\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length) :\n    TailTrace (tailCell k R) (tailLow k R) (tailHigh k R)",
                        "header_pin": {
                            "git_blob": "3d3a8c09b641d651c8f1b94d3b01aa737df6c36f",
                            "sha256": "db99d348786db60f63fd074332129c303b786453f8aee4ad6201944ad22cf8db",
                            "bytes": 214
                        },
                        "body_pin": {
                            "git_blob": "4d5f682f63b98e50b9d44c4bffc7d96d52c4a2e9",
                            "sha256": "94b7aeb8f9d22da27187742b6fd0233ba4d9555a606065172d529eb7f109a87f",
                            "bytes": 10971
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.actual_tail_cap",
                        "full_header": "theorem actual_tail_cap\n    (k : Nat) (R : Nat → List Nat) (hw : 6≤(R 0).length)\n    (u i : Nat) (hi : i≤5) :\n    tailCell k R u i=capCell k R u (6-i)",
                        "header_pin": {
                            "git_blob": "0486958b53c0245a2d31ef18028dc5fe52d4b4a8",
                            "sha256": "8c668d5a8f859f8b87b86ec24b89a69a896c92bca9273bb24c5952deb6c56508",
                            "bytes": 156
                        },
                        "body_pin": {
                            "git_blob": "f07b7d4831b1f87c41ea7a35a7fee79aaf1d5bc6",
                            "sha256": "ffe748716d3711dc654f475d6ac71117cff8c292b4f140b1096c88c11ae47d5d",
                            "bytes": 657
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_terminal_classification",
                        "full_header": "theorem returning_phase_twenty_one_terminal_classification\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length) :\n    (capCell k R 21 1=0 ∧\n      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=1 ∧\n      capCell k R 22 1=1 ∧ capCell k R 23 1=2 ∧\n      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=0 ∧\n      capCell k R 24 1=4) ∨\n    (capCell k R 21 1=2 ∧\n      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=1 ∧\n      capCell k R 22 1=5 ∧ capCell k R 23 1=6 ∧\n      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=1 ∧\n      capCell k R 24 1=13) ∨\n    (capCell k R 21 1=5 ∧\n      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=0 ∧\n      capCell k R 22 1=10 ∧ capCell k R 23 1=2 ∧\n      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=0 ∧\n      capCell k R 24 1=4) ∨\n    (capCell k R 21 1=7 ∧\n      lowAt (fullRow k R 21) (rightFrameAt 21).lowIn (2+(R 0).length+5)=0 ∧\n      capCell k R 22 1=14 ∧ capCell k R 23 1=6 ∧\n      lowAt (fullRow k R 23) (rightFrameAt 23).lowIn (2+(R 0).length+5)=1 ∧\n      capCell k R 24 1=13)",
                        "header_pin": {
                            "git_blob": "0562b5667bf524814ab17439a24d8571a11e5314",
                            "sha256": "b30f5baad38e3b315d26b2b17f0d1910be1c43e99ba717f1a4b14a6968caff1d",
                            "bytes": 1253
                        },
                        "body_pin": {
                            "git_blob": "ca24b2705a7af378953ea21d29d5f970b327cbfe",
                            "sha256": "48fe15b9d956e987b044de4153c090bf42b3810c090affa00048bd21a89e93c9",
                            "bytes": 1610
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_last_eight_to_ten_impossible",
                        "full_header": "theorem returning_phase_twenty_one_last_eight_to_ten_impossible\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (h8 : 8≤capCell k R 21 1)\n    (h10 : capCell k R 21 1≤10) : False",
                        "header_pin": {
                            "git_blob": "da337d137b85f9868ed28880cfa2d1cd06253c7e",
                            "sha256": "37075b840c2c1d05f318ce568e22b23202943163b673e7e17638bbdb5a67573f",
                            "bytes": 266
                        },
                        "body_pin": {
                            "git_blob": "b3e68a7e83bb523a1be5d75812e2882082cf29d9",
                            "sha256": "06a8cc9c4113aa21c3754233e17c9a0f6ee1fb9252711617a914ea94900d431a",
                            "bytes": 543
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_last_five_penult_le_eight",
                        "full_header": "theorem returning_phase_twenty_one_last_five_penult_le_eight\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length) (last : capCell k R 21 1=5) :\n    capCell k R 21 2≤8",
                        "header_pin": {
                            "git_blob": "1bb11da4bb53e82e583d33ec075536e1761b2add",
                            "sha256": "c37f61a5c94267ddb35004bd1f6845eae94db7b230248e50222c0553bd069ebf",
                            "bytes": 244
                        },
                        "body_pin": {
                            "git_blob": "2cb4a3742215e94978c5d60720ff3e72273f8175",
                            "sha256": "b612fd235de53f060467674a28774c6531aa14ea00239f06b358b6743dd6ef9d",
                            "bytes": 561
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_last_seven_penult_le_nine",
                        "full_header": "theorem returning_phase_twenty_one_last_seven_penult_le_nine\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length) (last : capCell k R 21 1=7) :\n    capCell k R 21 2≤9",
                        "header_pin": {
                            "git_blob": "ab3096af587f1474848e17a84d8cc7695e3dceaa",
                            "sha256": "e52cda54349baf90cd298cf42555d4f77cead1deb5bd20e86cf656a686bbabae",
                            "bytes": 244
                        },
                        "body_pin": {
                            "git_blob": "788b76d1c559992bff0bfe1479cace5d65161018",
                            "sha256": "cba92013b6b8ced81951db0683a888c8d089356907620ec05829437f0ba11d16",
                            "bytes": 561
                        }
                    }
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
                "source": {
                    "git_blob": "deb787d18c7f6309a4761dcc88b3504a26eb3c3d",
                    "sha256": "e53e83756a892667a762efa373509191ddb842ef4d1fe27a48f982ad02cea13c",
                    "bytes": 24512
                },
                "imports": [
                    "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
                ],
                "options": [
                    "set_option autoImplicit false",
                    "set_option Elab.async false",
                    "set_option maxHeartbeats 4000000",
                    "set_option maxRecDepth 1000"
                ],
                "endpoints": [
                    {
                        "name": "NeutralNineCap.EightBulkDoubleNineLateObstruction.phase_thirteen_nine_to_twenty_one_range",
                        "full_header": "theorem phase_thirteen_nine_to_twenty_one_range\n    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)\n    (start : A 13 1=9 ∧ A 13 2=3 ∧ A 13 3=7 ∧ A 13 4=7 ∧ A 13 5=5) :\n    8≤A 21 5 ∧ A 21 5≤10",
                        "header_pin": {
                            "git_blob": "8b5a534be50a085fd4729b0d3931f81c67b9aeb6",
                            "sha256": "c5fb2e51bd14f3396aa67fbac8d906afdb3074188f2c09af40a7fa60be973aeb",
                            "bytes": 212
                        },
                        "body_pin": {
                            "git_blob": "a786509d28a7e829bacc8afe53446b1c028ae68b",
                            "sha256": "7a3b3e7ab3e1ae1e8661da12e78455301955945149e8f98a32b8cb51d6f466e6",
                            "bytes": 592
                        }
                    },
                    {
                        "name": "NeutralNineCap.EightBulkDoubleNineLateObstruction.returning_phase_eleven_double_nine_impossible",
                        "full_header": "theorem returning_phase_eleven_double_nine_impossible\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (hw : 6≤(R 0).length)\n    (ha : capCell k R 11 6=9) (hb : capCell k R 11 5=9)\n    (hc : capCell k R 11 4=6) (hd : capCell k R 11 3=6)\n    (he : capCell k R 11 2=2) (hf : capCell k R 11 1=5)\n    (hl11 : lowAt (fullRow k R 11) (rightFrameAt 11).lowIn\n      (2+(R 0).length)=1)\n    (hl12 : lowAt (fullRow k R 12) (rightFrameAt 12).lowIn\n      (2+(R 0).length)=0) : False",
                        "header_pin": {
                            "git_blob": "8d2601ff70495fdaf62eccc02e8e646ce06b68c7",
                            "sha256": "48b5fb948a52d6796e172c4ee0711d1592dff4f2821633b683bc4cd692783dd1",
                            "bytes": 528
                        },
                        "body_pin": {
                            "git_blob": "d109ef8699077039cb18312892af7011379c40c1",
                            "sha256": "df1eec55f51e13d03e1babf4f3190a7be7397f20ed4a32c28414ca5d1b7b3401",
                            "bytes": 1275
                        }
                    }
                ]
            },
            {
                "module": "P196.NeutralNineCap.EightBulkEighteenEighthRefinement",
                "source": {
                    "git_blob": "2b134b3e005da059f8dacaed1acaf51464039db6",
                    "sha256": "70748a77fbe591dfbbe82aae577e86d9300d28a970f31eff5c9c36946d293500",
                    "bytes": 12680
                },
                "imports": [
                    "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
                ],
                "options": [],
                "endpoints": [
                    {
                        "name": "NeutralNineCap.EightBulkEighteenEighthRefinement.returning_phase_thirteen_twelve_corner_impossible",
                        "full_header": "theorem returning_phase_thirteen_twelve_corner_impossible\n    (k : Nat) (R : Nat → List Nat) (hk : 0 < k)\n    (h : EightBulkMass.ReturningRightCaps (304 * k) R)\n    (hw : 6 ≤ (R 0).length)\n    (h6lo : 5 ≤ capCell k R 13 6) (h6hi : capCell k R 13 6 ≤ 7)\n    (h5 : capCell k R 13 5 = 15) (h4 : capCell k R 13 4 = 3)\n    (h3 : capCell k R 13 3 = 7) (h2 : capCell k R 13 2 = 7)\n    (h1 : capCell k R 13 1 = 5) :\n    False",
                        "header_pin": {
                            "git_blob": "70375e6316db4d129ac7f8977f71ef158452b4b3",
                            "sha256": "3238ac666a60c06874baa9647436886eca236b573475d4da82fb5e654ba6fdb5",
                            "bytes": 425
                        },
                        "body_pin": {
                            "git_blob": "0ff3ade3d80f8a765db2bf22a6890b2231fa8c14",
                            "sha256": "c1097c8bcfdcfe3a8318bb74f89dc8d3e9b6c8340e95575e4bbd24b1891c11b0",
                            "bytes": 1453
                        }
                    }
                ]
            }
        ],
        "accepted_runtime_input": {
            "root_admission": {
                "git_blob": "4c4f7cf43b6241a160b932460bf96300f943fcd4",
                "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06",
                "bytes": 11741
            },
            "map": {
                "git_blob": "a8697c361f4b7792863a24e82b6d6c379ebcf333",
                "sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f",
                "bytes": 1822019
            },
            "pair_count": 625,
            "selected_historical_required105": {
                "git_blob": "e83a6ba311e657c931d2c2505651bec0b5b99144",
                "sha256": "9b0ce0446fc779cd182e57803767724c1d6ad1b48f9f41f63b6628a82f89059a",
                "bytes": 160955
            },
            "required105_order": "TRUE_DFS",
            "all_original_105_records_unchanged": True
        },
        "required105_exact_comparison": {
            "required": {
                "git_blob_sha": "3480618633aecdf8acd388a2ab836d9f62beb720",
                "bytes": 160605,
                "sha256": "2e4ee8f2ea0e95d398a9b34676d1b964e5b1de4a91723c52d4d5369f5991c353"
            },
            "root_actual_source_admission": {
                "git_blob_sha": "cff2c81eeccdec7c297c9e1e6b38a9b735a1fcfd",
                "bytes": 6891,
                "sha256": "a91c35628fb4837255a9cd9885cb7304a23a16b5e6171937eab7dd4440864c40"
            },
            "accepted_cohort_subset": 104,
            "full_record_comparison": "104/104 exact, including provenance and import order",
            "record_changes": 0,
            "accepted_source_rebuilds": 0
        },
        "root_review": {
            "verifier": {
                "git_blob_sha": "b25cf22de3487737d2191498824d14232d440a87",
                "bytes": 6735,
                "sha256": "4e2ff3192f73c11c18d3d7b173523f82aff066612eff4b4bee8cc6769e14069b"
            },
            "input_manifest": {
                "git_blob_sha": "1c918c2898569fe15bc7ee4894f88d6b3dec3147",
                "bytes": 8209,
                "sha256": "f3e26fff48f5a1aa38f910882629252ed336b07213ea95f283c9c093ae760147"
            },
            "checks": {
                "git_blob_sha": "926708aece5fd43f6f6b4929fbf056b1f8ea40c9",
                "bytes": 137352,
                "sha256": "307bb4865b0fc4b3a39082a651ce8b83c7c5074c570d7fde06ec7d9d3554d4fb"
            },
            "status": "SOURCE_REVIEW_PASS_UNCOMPILED",
            "check_count": 1080,
            "provider_whole_bodies": 14,
            "complete_declarations": 59,
            "endpoints": 13,
            "macro_targets": 19,
            "direct_supplier_regions": 27
        },
        "source_findings": [
            {
                "subject": "Boundary",
                "statement": "Every positive 304*k ReturningRightCaps witness with width at least six supplies one TailTrace on the same periodic rows. Both cropping phases 15 and 22, terminal pads, phase21/23 exits, and the phase24 terminal equation are supplied from the actual existing accepted edge equations.",
                "status": "SOURCE_REVIEW_ONLY"
            },
            {
                "subject": "Terminal classification",
                "statement": "The phase21 last coefficient/carry and phase22/23/24 terminal values satisfy one of (0,1,1,2,0,4), (2,1,5,6,1,13), (5,0,10,2,0,4), (7,0,14,6,1,13). Last5 additionally forces phase21 penultimate <=8; last7 forces <=9.",
                "status": "SOURCE_REVIEW_ONLY"
            },
            {
                "subject": "DoubleNine",
                "statement": "Phase11 last6 [9,9,6,6,2,5] with actual sixth-column low11=1 and low12=0 is impossible. The conditional low premises are explicit; no Q13 or Q18 proof is assumed.",
                "status": "SOURCE_REVIEW_ONLY"
            },
            {
                "subject": "C12",
                "statement": "Phase13 last6 [X,15,3,7,7,5], 5<=X<=7, forces phase21 last6 and contradicts the terminal classification, on the same positive304*k actual witness.",
                "status": "SOURCE_REVIEW_ONLY"
            },
            {
                "subject": "C12 interface edits",
                "statement": "Exactly the audit line was inserted and a redundant direct Omega import removed. All eight mathematical declarations and all proof bodies remain byte-for-byte unchanged.",
                "status": "EXACT_SOURCE_TRANSFORMATION_VERIFIED"
            }
        ],
        "independent_C12_reviews": {
            "first": {
                "git_blob": "90bbb3661aecbc29b97dfbf40e75cbfc1363ddc9",
                "sha256": "0553a84fa09e1262891d29e43d478450cc9125cd153f17c5bbe4f7f399b79689",
                "bytes": 3216
            },
            "first_checks": 378,
            "second": {
                "git_blob": "f5934de20fb80fab6ac4dace4b61b1cdadcc9ea1",
                "bytes": 4485,
                "sha256": "c2afadcb5389526753a3d23e0119059010cadc30a63ec0a865e993c7e383272f"
            },
            "second_checks": 298
        },
        "reviewer_repairs": [
            "Normalized inherited macro entries: local entry stores its region under region, inherited entries directly store the complete region fields.",
            "Compared the serialized output of the sorted-object canonicalizer; no source, API, dependency, or production control changed."
        ],
        "actual_source_freeze": None,
        "actual_native_candidate": None,
        "actual_runtime_map": None,
        "actual_olean": None,
        "proof_credit": 0,
        "next_gate": "Concrete source preparation candidate must retain all existing source validation and frozen625 restore guards; actual source freeze must be collected before native activation; strict compile, same-object official kernel replay, and imported axiom audit remain required.",
        "p196": "UNDECIDED",
        "original196_entry": "OPEN",
        "unrestrictedFirst228": "OPEN"
    },
    "base_source_author": {
        "path": "reviews/BOUNDARY_DOUBLE_NINE_AUTHOR.json",
        "git_blob": "c541bc8f84d2a601d882745488b77d499978a43f",
        "sha256": "7a0f4aa6ddd53809e6323d7da73ae5d38a19de3069a6bf8842ff1749bc156d38",
        "bytes": 10284
    },
    "base_source_checks": {
        "path": "reviews/BOUNDARY_DOUBLE_NINE_CHECKS.json",
        "git_blob": "4dec733f60222b182e5df70a6ebafd5cfc9f20b4",
        "sha256": "4ad8d144a7b57a0ae391dff6d51d9a38ae0efff87d303dd7e8c3564b4f18873a",
        "bytes": 108097
    },
    "base_source_custody": {
        "path": "reviews/BOUNDARY_DOUBLE_NINE_CUSTODY.json",
        "git_blob": "ef0668ab30e7ea049bbc7b472c7b40360ef536bd",
        "sha256": "f754b4e1491836aafae8ba098e1b64895096519014d6319db493f20f6d764098",
        "bytes": 1396
    },
    "source_interface_inverse": {
        "path": "reviews/C12_INTERFACE_INVERSE.json",
        "git_blob": "619b76302f4cf4fa49a863a09025ee8bc894dd42",
        "sha256": "78f62c4571904e7e25a5fd003b11ffa3ab70d00743b6d4cc77e0d061f2515804",
        "bytes": 41427
    },
    "complete104_binding": {
        "path": "dependencies/COMPLETE_ACCEPTED104.json",
        "git_blob": "4f3f53849aaf6f6ae14730e5f9616be1c41f87b8",
        "sha256": "7e83e0909175f47dc69c5dfef2c2061233e55f8d65430ac6951c0d206d030925",
        "bytes": 157563
    }
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkLateTerminalBoundary.lean",
        "sha256": "e83dcc9869cdcbb757652f48f34e55a390596f4c53db2c347d9ed11ef7ca43df",
        "bytes": 26470
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkDoubleNineLateObstruction.lean",
        "sha256": "e53e83756a892667a762efa373509191ddb842ef4d1fe27a48f982ad02cea13c",
        "bytes": 24512
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkEighteenEighthRefinement.lean",
        "sha256": "70748a77fbe591dfbbe82aae577e86d9300d28a970f31eff5c9c36946d293500",
        "bytes": 12680
    },
    {
        "path": "bundle/history/COHORT_SOURCE_PACKET.json",
        "sha256": "ed91d609cfb3f4866e508542b7e804db6e3c631969868ca6ec0b7dd4c5551869",
        "bytes": 19743
    },
    {
        "path": "bundle/history/COHORT_SOURCE_API.json",
        "sha256": "8d2c61c3d57e89fe07c94ec49ee82f9a84d4b407b9191c9a5bbcb63820a715dd",
        "bytes": 296194
    },
    {
        "path": "bundle/history/COHORT_SOURCE_DEPENDENCIES.json",
        "sha256": "67bb166e959b2ada528adaf716daafeb98d9d3a82617f3e6e955506faf1812dd",
        "bytes": 168283
    },
    {
        "path": "bundle/reviews/BOUNDARY_DOUBLE_NINE_AUTHOR.json",
        "sha256": "7a0f4aa6ddd53809e6323d7da73ae5d38a19de3069a6bf8842ff1749bc156d38",
        "bytes": 10284
    },
    {
        "path": "bundle/reviews/BOUNDARY_DOUBLE_NINE_CHECKS.json",
        "sha256": "4ad8d144a7b57a0ae391dff6d51d9a38ae0efff87d303dd7e8c3564b4f18873a",
        "bytes": 108097
    },
    {
        "path": "bundle/reviews/BOUNDARY_DOUBLE_NINE_CUSTODY.json",
        "sha256": "f754b4e1491836aafae8ba098e1b64895096519014d6319db493f20f6d764098",
        "bytes": 1396
    },
    {
        "path": "bundle/reviews/C12_SOURCE_REVIEW.json",
        "sha256": "a5cdcddf1a6727ace38ba7d63d4e524e4eb59cb65c49fcba572299126b40eb15",
        "bytes": 5979
    },
    {
        "path": "bundle/reviews/C12_SOURCE_CHECKS.json",
        "sha256": "16b0c57561b568b17591071354b9c015b2a813af4ed9f1ace39d04447abb1b58",
        "bytes": 71998
    },
    {
        "path": "bundle/reviews/C12_SOURCE_CUSTODY.json",
        "sha256": "de8ae87309c0eac7eb42744ab7a8b4d1d0d1bae90afa78f2aaddc3d70c56a52f",
        "bytes": 1512
    },
    {
        "path": "bundle/reviews/C12_INTERFACE_INVERSE.json",
        "sha256": "78f62c4571904e7e25a5fd003b11ffa3ab70d00743b6d4cc77e0d061f2515804",
        "bytes": 41427
    },
    {
        "path": "bundle/reviews/COHORT_ROOT_SOURCE_ADOPTION.json",
        "sha256": "79349ba93d603b12ee9c31e9fe1bb15044e4921399c80424abaa6d8daf6e9daa",
        "bytes": 19951
    },
    {
        "path": "bundle/reviews/SIXTH_CARRY625_ROOT_ADMISSION.json",
        "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06",
        "bytes": 11741
    },
    {
        "path": "bundle/reviews/CARRY624_ROOT_ADMISSION.json",
        "sha256": "153df61a92e988e3dc03964106688d5a1d4dfb5e45c7c8d49d5f286286931916",
        "bytes": 9575
    },
    {
        "path": "bundle/reviews/SIXTH_ROOT_PROOF_ACCEPTANCE.json",
        "sha256": "114d83241b477cde9ae8e76b8843d5f0ec34e57de05c64f4e1ce10d0fe190214",
        "bytes": 8942
    },
    {
        "path": "bundle/reviews/CARRY_ROOT_PROOF_ACCEPTANCE.json",
        "sha256": "acceeea0b4bf414c529a6b84f758fa3ac36f83c80ccd98a92e887e76e3060f1c",
        "bytes": 22419
    },
    {
        "path": "bundle/reviews/TAIL_ROOT_PROOF_ACCEPTANCE.json",
        "sha256": "6c58965f02faa334638faff131244c1e4276d607e1b46d67f2e7433933a68f3b",
        "bytes": 9683
    },
    {
        "path": "bundle/dependencies/COMPLETE_ACCEPTED104.json",
        "sha256": "7e83e0909175f47dc69c5dfef2c2061233e55f8d65430ac6951c0d206d030925",
        "bytes": 157563
    },
    {
        "path": "bundle/dependencies/HISTORICAL_ACCEPTED105.json",
        "sha256": "9b0ce0446fc779cd182e57803767724c1d6ad1b48f9f41f63b6628a82f89059a",
        "bytes": 160955
    },
    {
        "path": "bundle/component/CURRENT_INPUT_BINDINGS.json",
        "sha256": "c8d612fb233bc16f2abc3ad828d0ede01dc6dc55ec26ef917dec94d6f84a54cc",
        "bytes": 12603
    },
    {
        "path": "bundle/specification/COHORT_TARGET_DESCRIPTOR.json",
        "sha256": "1c047d8e1692234082601189dc23680d6d9691e41ecf0c20881463814b3c22fe",
        "bytes": 40356
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "6559d684cdaae484664749550d4fd837d39cc01af08bd1f2c509dc0a8d7412ba",
        "bytes": 301198
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/late_terminal_three_sixth62501_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-late-terminal-three-source01/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/late_terminal_three_sixth62501"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-late-terminal-three-sixth625-01"
COHORT_ID = "late_terminal_three_sixth62501"
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkLateTerminalBoundary",
    "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
    "P196.NeutralNineCap.EightBulkEighteenEighthRefinement"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.EightBulkLateTerminalBoundary": {
        "module": "P196.NeutralNineCap.EightBulkLateTerminalBoundary",
        "path": "research/checkpoints/e8-late-terminal-three-source01/sources/P196/NeutralNineCap/EightBulkLateTerminalBoundary.lean",
        "sha256": "e83dcc9869cdcbb757652f48f34e55a390596f4c53db2c347d9ed11ef7ca43df",
        "bytes": 26470,
        "imports": [
            "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkLateTerminalBoundary.late_eight_ten_impossible",
            "NeutralNineCap.EightBulkLateTerminalBoundary.tail_terminal_classification",
            "NeutralNineCap.EightBulkLateTerminalBoundary.tail_last_five_penult_le_eight",
            "NeutralNineCap.EightBulkLateTerminalBoundary.tail_last_seven_penult_le_nine",
            "NeutralNineCap.EightBulkLateTerminalBoundary.actual_tail_trace",
            "NeutralNineCap.EightBulkLateTerminalBoundary.actual_tail_cap",
            "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_terminal_classification",
            "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_last_eight_to_ten_impossible",
            "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_last_five_penult_le_eight",
            "NeutralNineCap.EightBulkLateTerminalBoundary.returning_phase_twenty_one_last_seven_penult_le_nine"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 4000000",
            "set_option maxRecDepth 1000"
        ],
        "new_mathematical_credit": True
    },
    "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction": {
        "module": "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
        "path": "research/checkpoints/e8-late-terminal-three-source01/sources/P196/NeutralNineCap/EightBulkDoubleNineLateObstruction.lean",
        "sha256": "e53e83756a892667a762efa373509191ddb842ef4d1fe27a48f982ad02cea13c",
        "bytes": 24512,
        "imports": [
            "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkDoubleNineLateObstruction.phase_thirteen_nine_to_twenty_one_range",
            "NeutralNineCap.EightBulkDoubleNineLateObstruction.returning_phase_eleven_double_nine_impossible"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 4000000",
            "set_option maxRecDepth 1000"
        ],
        "new_mathematical_credit": True
    },
    "P196.NeutralNineCap.EightBulkEighteenEighthRefinement": {
        "module": "P196.NeutralNineCap.EightBulkEighteenEighthRefinement",
        "path": "research/checkpoints/e8-late-terminal-three-source01/sources/P196/NeutralNineCap/EightBulkEighteenEighthRefinement.lean",
        "sha256": "70748a77fbe591dfbbe82aae577e86d9300d28a970f31eff5c9c36946d293500",
        "bytes": 12680,
        "imports": [
            "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkEighteenEighthRefinement.returning_phase_thirteen_twelve_corner_impossible"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "options": [],
        "new_mathematical_credit": True
    }
}
EXPECTED_COUNTS = {
    "modules": 3,
    "restoration_modules": 0,
    "new_proof_modules": 3,
    "literal_data_modules": 0,
    "printed_endpoints": 13,
    "restored_endpoints": 0,
    "new_endpoints": 13
}
EXPECTED_SCOPE = {
    "graph_query": False,
    "reused_pairs": 625,
    "accepted_sources_repeated": False,
    "accepted_sources_recompiled": False,
    "accepted_sources_replayed": False,
    "source_only": True,
    "new_sources_uncompiled": True,
    "mathematical_acceptance_claimed": False,
    "literal_modules": 0,
    "proof_modules": 3,
    "printed_endpoints": 13,
    "endpoint_counts": [
        10,
        2,
        1
    ],
    "accepted_dependency_count": 104,
    "original_dependency_count": 102,
    "accepted_Tail_dependency_count": 1,
    "per_source_dependency_counts": {
        "P196.NeutralNineCap.EightBulkLateTerminalBoundary": 104,
        "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction": 104,
        "P196.NeutralNineCap.EightBulkEighteenEighthRefinement": 104
    },
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkDoubleNineLateObstruction",
            "imports": [
                "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkEighteenEighthRefinement",
            "imports": [
                "P196.NeutralNineCap.EightBulkLateTerminalBoundary"
            ]
        }
    ],
    "requires_LocalColumns": True,
    "requires_accepted_Tail": True,
    "pending_external_source_dependencies": [],
    "all_mathematical_premises_preserved": True,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED",
    "native_consumer_dispatch_source_closed": True,
    "accepted_Carry_dependency_count": 1,
    "requires_accepted_Carry": True,
    "accepted_Sixth_dependency_count": 0,
    "requires_accepted_Sixth": False,
    "actual_sixth_carry625_bound": True,
    "Sixth_is_actual_input_context": True,
    "no_Q13_Q18_dependency": True
}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "staging", "limits"}

INPUT_VALIDATOR_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_VALIDATOR_SHA = "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
INPUT_PROFILE = {
    "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
    "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
    "bytes": 44980
}
INPUT_PLAN_VALUE = {
    "schema": "e8-native-passed-prefix-intake-plan-v1",
    "execution_mode": "native_metadata_intake",
    "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
    "intake_sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
    "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py",
    "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95",
    "utility_path": "research/ci/d13_spatial4_periodfree/gate.py",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "runtime": {
        "lean_release": "leanprover/lean4:v4.19.0",
        "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
        "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
        "checker_repository": "https://github.com/leanprover/lean4checker"
    },
    "limits": {
        "cpu_affinity_count": 1,
        "threads": 1,
        "address_space_bytes": 8589934592,
        "proof_action_cpu_seconds": 1200,
        "proof_action_wall_seconds": 1210,
        "native_attempt_is_fresh": True
    },
    "status": "ORIGINAL_SIXTH03_PASSED_NATIVE_BATCH_INPUT_PLAN",
    "transport_artifact": {
        "bytes": 26122360,
        "sha256": "a6bc0b7c1f9e94d0dd7f8f5875bd2999ecdd23acfbfcb7231ec96a9e9a4f0a5c",
        "gate_prefix": "gate",
        "gate_manifest": "gate/artifact_files.json",
        "gate_manifest_sha256": "ab3f92c1b18707c6b24fbbddf26f5f67aae9f8c1013bc2a1771a0ea0de03284d",
        "gate_manifest_entries": 1784,
        "execution_sha256": "3312390679c7d84028bc54a977aa47cf465ee7f890d3ad7c57d52182fd7db0eb",
        "source_plan_sha256": "14b5a76eefe038c2faa572275a4b494c209aa169fcba775b1605fd5561401898",
        "master_status": "passed",
        "source_commit": "15599bf7ef01901a0b54eb4494cc5fc1515c47e0",
        "baseline_intake_prefix": None,
        "baseline_intake_receipt_sha256": "d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348",
        "baseline_modules_sha256": "798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713",
        "baseline_pair_count": 624,
        "accepted_target_order": [
            "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
        ],
        "accepted_targets": {
            "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile": {
                "source_sha256": "e90862d7795f5cf055155233f7952622e26b9c8e8d279ba3c2590c63d0ad32db",
                "object_sha256": "e7783e2a68e904ae854f4bf1c7c238502b08e65cf45651d818ff971378d57939",
                "receipt_sha256": "123990a7ef0741583513d31f4b36fb8910a2df2bbc866ed675801236a85f9e9d"
            }
        },
        "accepted_pair_count": 625,
        "execution_mode": "native",
        "native_run_id": "e8-native-fixed-carry624-sixth03-52173257909",
        "source_tree": "817aedaeb44bd719a3ce7f87b409f3868b0d8718",
        "native_context_sha256": "cf4301955e3edea81444e531a54b793d56bbfa19bc3f29d1f0de438a667caf4e",
        "baseline_source_plan_sha256": "17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff",
        "native_source_packet": {
            "prefix": "native_source",
            "manifest_sha256": "e744139cccd1356ee4a1199073cae06dcd65183c62b5af1ec72f83aaebe8fbd1",
            "manifest_bytes": 533413,
            "bundle_sha256": "731f470d17dde1c67b9e5313672a40d5fc345328238d101d89012084862addf3",
            "bundle_bytes": 5332798,
            "delta_sha256": "7e796f9cc7d9b721a40b881369b2937242785a7fea6072b23384869fac4d4775",
            "delta_bytes": 12917200
        }
    },
    "storage": {
        "mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY",
        "maximum_copy_bytes": 25598848712,
        "minimum_free_after_bytes": 268435456
    }
}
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
NATIVE_RESULT_INTAKE = {
    "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
    "sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
    "bytes": 95776
}
SOURCE_CONTROL_BINDINGS = [
    {
        "role": "nested_sibling",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_even_local_siblings_v1.py",
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_even_local_siblings_v1.py",
        "sha256": "56dbb2c074091c104bf5cf7006cb55e076d9bd80209a979bafdab134d1837e8b",
        "bytes": 55308
    },
    {
        "role": "nested_sibling_profile",
        "path": "research/ci/e8_prefix_certificate_recovery/even_local_sibling_profile_v1.json",
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/even_local_sibling_profile_v1.json",
        "sha256": "23b04fca6ba2c6050be4aa52c86b58d068a0f59b3c8d3a2ee39acb6c5a27c72f",
        "bytes": 25057
    },
    {
        "role": "sibling",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py",
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_physical_width_compatible620_v1.py",
        "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058",
        "bytes": 65482
    },
    {
        "role": "sibling_profile",
        "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json",
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/physical_width_compatible620_profile_v1.json",
        "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b",
        "bytes": 49578
    },
    {
        "role": "compatible",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py",
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_scalar_moving_compatible622_v1.py",
        "sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231",
        "bytes": 65768
    },
    {
        "role": "compatible_profile",
        "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/scalar_moving_compatible622_profile_v1.json",
        "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
        "bytes": 44980
    },
    {
        "role": "current_sixth_carry625_input_and_future_result_intake",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
        "control_path": "research/ci/e8_late_terminal_three_sixth625_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py",
        "sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
        "bytes": 95776
    },
    {
        "role": "mandatory_historical_after622",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py",
        "control_path": "research/ci/e8_sixth03_carry624_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_c458_history.py",
        "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
        "bytes": 78898
    },
    {
        "role": "mandatory_prior_c6b_parent_context",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c6b42d5_history.py",
        "control_path": "research/ci/e8_sixth03_carry624_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py",
        "sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",
        "bytes": 90387
    }
]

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
        need(repo == controls / "e8-late-terminal-three-sixth62501-checkout", "Unexpected nested source checkout")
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
             for item in STAGING["actual_metadata"]), "Actual distinct Sixth-on-Carry625 bindings remain unclosed")
    need(isinstance(NATIVE_RESULT_INTAKE, dict) and
         set(NATIVE_RESULT_INTAKE) == {"path", "sha256", "bytes"} and
         isinstance(NATIVE_RESULT_INTAKE["path"], str) and
         isinstance(NATIVE_RESULT_INTAKE["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", NATIVE_RESULT_INTAKE["sha256"]) and
         type(NATIVE_RESULT_INTAKE["bytes"]) is int and NATIVE_RESULT_INTAKE["bytes"] > 0,
         "Current distinct Sixth-on-Carry625 native-result dispatch remains unbound")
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
        for name in ("inputs", "accepted_sixth_carry625", "input_bundle", "freeze"):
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
         "Actual distinct Sixth-on-Carry625 source plan differs from the admitted original")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    need(plan["schema"] == "e8-native-passed-prefix-intake-plan-v1" and
         plan["status"] == "ORIGINAL_SIXTH03_PASSED_NATIVE_BATCH_INPUT_PLAN" and
         plan["intake_path"] == INPUT_VALIDATOR_PATH and
         plan["intake_sha256"] == INPUT_VALIDATOR_SHA and
         plan["utility_sha256"] == UTILITY and plan["legacy_intake_sha256"] == LEGACY,
         "Current Sixth-on-Carry625 validator or original ancestor controls differ")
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
    spec = importlib.util.spec_from_file_location("unchanged_279f_sixth_carry625_original_contexts", helper_path)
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
             "Original admitted Sixth-on-Carry625 existing-input validation mismatch")
        need(accepted_metadata(c) == actual, "Original Sixth-on-Carry625 metadata changed during validation")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": INPUT_VALIDATOR_SHA, "accepted_input": actual,
             "input": str(accepted), "context": c["context"], "proof_actions": 0,
             "original_intake_main_invocations": 0, "original_receipts_rewritten": False,
             "original622_and_accepted_Tail_Carry_and_Sixth_contexts_preserved": True})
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
    command(c, "restore_sixth_carry625", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "625",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted_sixth_carry625")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted_sixth_carry625/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == PARTITION_TRANSPORT,
         "Original exact Sixth-on-Carry625 delta restore failed")
    original_recovered(c, c["root"] / "accepted_sixth_carry625/intake")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", dict(ACCEPTED))
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ADMITTED_SIXTH_CARRY625_RESTORED", "accepted_input": ACCEPTED,
            "unchanged_279f_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# No result_archive, intake main, result packer or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-late-terminal-three-sixth625-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 24 and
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
    root = c["root"] / "accepted_sixth_carry625/intake"
    keys = {"source_pins.json": "source_plan_sha256",
            "intake_receipt.json": "intake_receipt_sha256", "modules.json": "modules_sha256"}
    for item in STAGING["actual_metadata"]:
        need(item["filename"] in keys and item["sha256"] == ACCEPTED[keys[item["filename"]]],
             "Actual metadata descriptor differs")
        pinned(root, {"path": item["filename"], "sha256": item["sha256"], "bytes": item["bytes"]})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["schema"] == "e8-native-after-scalar-moving622-receipt-v1" and
         receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 625,
         "Original admitted Sixth-on-Carry625 metadata differs")
    need(receipt["accepted_target_count"] == 1 and receipt["reused_existing_pair_count"] == 624 and
         receipt["parent_master_status"] == "passed" and
         receipt["parent_intake_receipt_sha256"] ==
         "d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348" and
         receipt["all_original_bytes_unchanged"] is True and
         receipt["ancestor_extraction_required"] is False and
         receipt["unaccepted_objects_preserved_but_excluded"] == {},
         "The exact Carry624 plus accepted Sixth-only ancestry differs")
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
         sorted(expected, key=lambda item: item["path"]), "Exact 24-input copy readback differs")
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
    need(accepted_metadata(c) == ACCEPTED, "Actual Sixth-on-Carry625 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Tail_native_required_result_intake",
               "late_terminal_three_sixth625_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed three-target late-terminal source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Sixth-on-Carry625 validator differs")
    need(new["historical_Tail_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Tail native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 625, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Sixth-on-Carry625 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["late_terminal_three_sixth625_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SIXTH_CARRY625_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 104 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 102 and
         stage["accepted_tail_count"] == stage["accepted_carry_count"] == 1 and
         stage["accepted_sixth_logical_count"] == 0 and stage["actual_input_pairs"] == 625 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         stage["endpoint_counts"] == [10, 2, 1] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all104_required_imports_must_equal_actual_restored_map"] is True and
         stage["all105_historical_records_preserved"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True,
         "Exact accepted104 and three-target source scope differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, source_dependencies = bound("source_api"), bound("source_dependencies")
    source_custody = bound("source_review_custody")
    base_author, base_checks, base_custody = (bound(key) for key in
        ("base_source_author", "base_source_checks", "base_source_custody"))
    interface_inverse, root_source_adoption = (bound(key) for key in
        ("source_interface_inverse", "source_root_adoption"))
    need(specification["schema"] == "p196.late-terminal-three-sixth625-closed-source-descriptor.v1" and
         specification["status"] == "EXACT_THREE_TARGET_SOURCE_COHORT_ROOT_ADOPTED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 3 and
         specification["scope"] == STAGING["source_scope"] and
         specification["source_revision"] == "SOURCE01" and specification["preparation_sequence"] == 1 and
         specification["actual_source_freeze"] is None and specification["native_result"] is None and
         specification["root_source_adoption"] == text_pin("source_root_adoption"),
         "Closed three-target ordinary-source descriptor differs")
    need(packet["schema"] == "p196.late-terminal-three-source01.source-packet.v1" and
         packet["status"] == "THREE_TARGET_SOURCE_ONLY_UNCOMPILED_READY_FOR_ROOT_SOURCE_REVIEW" and
         packet["source_order"] == TARGET_ORDER and
         packet["source_API"] == text_pin("source_api") and
         packet["dependencies"] == text_pin("source_dependencies") and
         packet["accepted_external_count"] == 104 and
         packet["same_cohort_edges"] == STAGING["same_cohort_imports"] and
         packet["no_Q13_Q18_prerequisite"] is True and packet["no_accepted_source_rebuild"] is True and
         packet["new_kernel_credit"] == 0 and
         all(packet[key] is None for key in ("actual_source_freeze", "actual_object", "native_result")) and
         source_api["schema"] == "p196.late-terminal-three-source01.complete-source-api.v1" and
         source_api["status"] == "FULL_SOURCE_IMPLEMENTATION_BINDINGS_UNCOMPILED" and
         source_api["source_compiled"] is False and
         source_api["actual_source_freeze"] is None and source_api["actual_native"] is None and
         [item["module"] for item in source_api["source_modules"]] == TARGET_ORDER and
         [len(item["declarations"]) for item in source_api["source_modules"]] == [30, 21, 8] and
         [len(item["endpoints"]) for item in source_api["source_modules"]] == [10, 2, 1] and
         len(source_api["accepted_provider_files"]) == 14 and
         len(source_api["macro_targets"]) == len(source_api["inherited_macro_bindings"]) == 19,
         "Complete cohort packet, interface or uncompiled source scope differs")
    need(packet["Boundary_DoubleNine"]["author"] == text_pin("base_source_author") and
         packet["Boundary_DoubleNine"]["checks"] == text_pin("base_source_checks") and
         packet["Boundary_DoubleNine"]["custody"] == text_pin("base_source_custody") and
         base_author["schema"] == "p196.e8-late-terminal-double-nine-full-author-report.v1" and
         base_author["status"] == "FULL_AUTHOR_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         base_author["API"] == packet["Boundary_DoubleNine"]["API"] and
         base_author["dependencies"] == packet["Boundary_DoubleNine"]["dependencies"] and
         base_author["source_corrections"] == 0 and base_author["compiled"] is False and
         base_author["kernel_credit"] == 0 and base_author["actual_source_freeze"] is None and
         base_checks["schema"] == "p196.e8-late-terminal-double-nine-author-checks.v1" and
         base_checks["status"] == "PASS_STATIC_SOURCE_ONLY_UNCOMPILED" and
         base_checks["check_count"] == len(base_checks["checks"]) == 1124 and
         base_checks["failed"] == [] and all(item["pass"] is True for item in base_checks["checks"]) and
         base_checks["kernel_execution"] is False and base_checks["python_execution"] is False and
         base_checks["old_census_reexecution"] is False and
         base_custody["schema"] == "p196.e8-late-terminal-double-nine-author-custody.v1" and
         base_custody["status"] == "FULL_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         base_custody["candidate"] == base_author["candidate"] and
         base_custody["tree"] == base_author["tree"] and
         base_custody["primary_file_count"] == 53 and base_custody["primary_total_bytes"] == 4318447 and
         base_custody["identity_checks"] == 159 and base_custody["static_checks"] == 1124 and
         base_custody["canonical_checks"] == 956 and base_custody["corrections_requested"] == 0 and
         base_custody["native_admission"] is None and base_custody["kernel_credit"] == 0,
         "Boundary and DoubleNine original full author scope or custody differs")
    c12 = source_api["source_modules"][2]
    need(peer["schema"] == "p196.late-terminal-preparation01.c12-genuine-source-review.v1" and
         peer["status"] == "PASS_INDEPENDENT_SOURCE_AND_IMPLEMENTATION_REVIEW_UNCOMPILED" and
         peer["author"] == "Root" and peer["reviewer"] == "spatial_cap_search" and
         peer["source"] == c12["source"] == packet["C12"]["current"] == checks["source"] == source_custody["source"] and
         peer["API"] == packet["C12"]["API"] and
         peer["whole_interface_inverse"] == packet["C12"]["exact_interface_inverse"] ==
         text_pin("source_interface_inverse") and
         peer["checks"] == packet["C12"]["checks"] == text_pin("source_checks") and
         packet["C12"]["report"] == text_pin("source_review") and
         packet["C12"]["custody"] == text_pin("source_review_custody") and
         peer["counts"] == {
             "independent_checks": 378, "trace_steps": 91, "scalar_assignments": 52,
             "full_own_declarations": 8, "private_helpers": 6,
             "unchanged_headers": 8, "unchanged_whole_mathematical_declarations": 8,
             "public_endpoints": 1} and
         peer["finding_count"] == len(peer["findings"]) == 9 and peer["corrections_requested"] == 0 and
         peer["source_compiled"] is False and peer["new_kernel_credit"] == 0 and
         peer["old_census_replayed"] is False and peer["accepted_proof_repetition"] is False and
         checks["schema"] == "p196.late-terminal-preparation01.c12-independent-source-checks.v1" and
         checks["status"] == "PASS_SOURCE_AND_TRACE_REVIEW_UNCOMPILED" and
         checks["check_count"] == checks["passed"] == len(checks["checks"]) == 378 and
         checks["failed"] == 0 and all(item["pass"] is True for item in checks["checks"]) and
         len(checks["trace_steps"]) == 91 and checks["scalar_assignment_count"] ==
         len(checks["scalar_assignments"]) == 52 and
         all(item["pass"] is True for item in checks["scalar_assignments"]) and
         source_custody["schema"] == "p196.late-terminal-preparation01.c12-genuine-custody.v1" and
         source_custody["status"] == "FULL_CLOSED_ORDINARY_SOURCE_REVIEW_UNCOMPILED" and
         source_custody["report"] == text_pin("source_review") and
         source_custody["inverse"] == text_pin("source_interface_inverse") and
         source_custody["payload_count"] == 19 and source_custody["payload_bytes"] == 2300546 and
         source_custody["identity_checks"] == 57 and source_custody["independent_checks"] == 378 and
         source_custody["all_full_readbacks_verified"] is True and
         source_custody["corrections_requested"] == 0 and source_custody["new_kernel_credit"] == 0,
         "C12 independent full source review, arithmetic or custody differs")
    need(interface_inverse["schema"] == "p196.late-terminal-preparation01.c12-exact-interface-lineage.v1" and
         interface_inverse["status"] == "EXACT_AUDIT_INSERTION_AND_REDUNDANT_IMPORT_REMOVAL_NO_MATHEMATICAL_EDITS" and
         interface_inverse["original"]["pin"] == packet["C12"]["original_source"] and
         interface_inverse["audit_only"]["pin"] == packet["C12"]["audit_only"] and
         interface_inverse["current"]["pin"] == c12["source"] and
         interface_inverse["mathematical_declarations_unchanged"] is True and
         interface_inverse["options_unchanged"] is True and interface_inverse["gate_unchanged"] is True and
         len(interface_inverse["stages"]) == 2,
         "C12 audit/import-only lineage differs")
    need(root_source_adoption == STAGING["source_root_adoption_snapshot"] and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         specification["current_source_review"] == text_pin("source_review") and
         specification["current_source_checks"] == text_pin("source_checks") and
         specification["source_review_custody"] == text_pin("source_review_custody") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"] and
         stage["current_source_root_adoption"] == STAGING["source_root_adoption"],
         "Exact Root cohort source adoption or current evidence bindings differ")
    admission, parent_admission, sixth_proof, carry_proof, tail_proof, bindings = (bound(key) for key in
        ("root_admission", "parent_admission", "Sixth_root_proof",
         "Carry_root_proof", "Tail_root_proof", "input_bindings"))
    sixth_module = "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
    carry_module = "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
    tail_module = "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
    need(admission["schema"] == "p196.e8.sixth-on-carry625-actual-input-root-admission.v1" and
         admission["status"] ==
         "ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03" and
         admission["actual_input"]["kind"] == "ACTUAL_SIXTH_ON_CARRY625" and
         admission["actual_input"]["pairs"] == 625 and
         admission["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual_input"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual_input"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["parent"]["all624_complete_records_unchanged"] is True and
         admission["parent"]["admission"] == text_pin("parent_admission") and
         admission["added"]["module"] == sixth_module and
         admission["added"]["prior_lean_admission"] == text_pin("Sixth_root_proof") and
         admission["added"]["proof_reused_without_recompilation"] is True and
         admission["added"]["new_mathematical_credit"] == 0 and
         bindings["input"] == ACCEPTED and bindings["root_admission"] == text_pin("root_admission") and
         bindings["no_input_union"] is True and bindings["accepted_Sixth"] == admission["added"] and
         bindings["current_controller"] ==
         {"git_blob": "279f66538bac846a5d49278ae81989fc8f0a1c80",
          "sha256": INPUT_VALIDATOR_SHA, "bytes": NATIVE_RESULT_INTAKE["bytes"]} and
         specification["root_admission"] == specification["historical_runtime_obligation_resolved_by"] ==
         text_pin("root_admission"),
         "Exact actual625 source/object admission differs")
    need(parent_admission["schema"] == "p196.e8-actual-carry-tail624-original-intake-root-admission.v1" and
         parent_admission["status"] == "ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT" and
         parent_admission["actual_input"]["pairs"] == 624 and
         parent_admission["actual_input"]["map"] == admission["parent"]["map"] and
         parent_admission["actual_input"]["receipt"] == admission["parent"]["receipt"] and
         parent_admission["predecessor"]["all623_complete_records_unchanged"] is True and
         parent_admission["added_module"]["module"] == carry_module and
         parent_admission["added_module"]["established_acceptance"] == text_pin("Carry_root_proof") and
         carry_proof["schema"] == "p196.e8-carry08-root-passed-prefix-admission.v1" and
         carry_proof["status"] == "ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX" and
         carry_proof["accepted_module"] == carry_module and
         carry_proof["accepted_source"] == parent_admission["added_module"]["source"] and
         carry_proof["accepted_object"] == parent_admission["added_module"]["object"] and
         tail_proof["schema"] == "e8-tail-original-passed-prefix-root-acceptance-v1" and
         tail_proof["status"] == "LEAN_VERIFIED_THREE_CONDITIONAL_TAIL_ENDPOINTS" and
         sixth_proof["status"] == "ACCEPTED_LEAN_KERNEL_VERIFIED_EXACT_ONE_MODULE_ONE_ENDPOINT" and
         sixth_proof["module"] == sixth_module and
         sixth_proof["source"] == admission["added"]["source"] and
         sixth_proof["object"] == admission["added"]["object"] and
         sixth_proof["endpoint"] == admission["added"]["endpoint"] and
         not {sixth_module, carry_module, tail_module}.intersection(TARGET_BINDINGS),
         "Accepted Sixth, Carry or Tail proof identities differ")
    need(source_dependencies["schema"] == "p196.late-terminal-three-source01.complete-dependencies.v1" and
         source_dependencies["status"] == "EXACT_ACCEPTED104_EXTERNAL_CLOSURE_WITH_THREE_PENDING_TARGETS" and
         source_dependencies["accepted_logical"]["count"] ==
         len(source_dependencies["accepted_logical"]["records"]) == 104 and
         source_dependencies["accepted_logical"]["order_kind"] == "TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER" and
         source_dependencies["cohort_order"] == TARGET_ORDER and
         source_dependencies["same_cohort_edges"] == STAGING["same_cohort_imports"] and
         source_dependencies["Q13_Q18_imported"] is False and
         source_dependencies["source_compiled"] is False and source_dependencies["native_result"] is None and
         source_dependencies["actual_runtime_input"]["root_admission"] == text_pin("root_admission") and
         source_dependencies["actual_runtime_input"]["pair_count"] == 625 and
         source_dependencies["actual_runtime_input"]["all_original_105_records_unchanged"] is True and
         source_dependencies["actual_runtime_input"]["selected_historical_required105"] ==
         text_pin("complete105_binding"),
         "Exact accepted104 closure or unchanged625 context differs")
    source_texts = {}
    for name, original, api_row, packet_row in zip(TARGET_ORDER, specification["targets"],
            source_api["source_modules"], packet["sources"]):
        target = TARGET_BINDINGS[name]
        need(api_row["module"] == packet_row["module"] == original["module"] == name and
             all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             {key: original[key] for key in ("git_blob", "sha256", "bytes")} == api_row["source"] ==
             packet_row["source"] and original["actual_acceptance"] is False and
             target["new_mathematical_credit"] is True and
             api_row["imports"] == target["imports"] and api_row["options"] == target["options"],
             "Fixed mathematical source descriptor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        source_texts[name] = text
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             [item["name"] for item in api_row["endpoints"]] == target["endpoints"] and
             [item["full_header"] for item in api_row["endpoints"]] ==
             [item["statement"] for item in original["intended_types"]] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]) and
             all(text.count(item["header"]) == text.count(item["text"]) == 1
                 for item in api_row["declarations"]),
             "Complete source declarations or public statement differ")
    need(source_texts[TARGET_ORDER[2]] == interface_inverse["current"]["full_text"],
         "Exact C12 two-change derivative differs")
    accepted_root = c["root"] / "accepted_sixth_carry625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    historical = bound("complete105_binding")
    need(historical["schema"] == "p196.e8-upper-tail-ten-sixth625-complete105.v1" and
         historical["status"] == "EXACT_ORIGINAL_ACCEPTED105_PREREQUISITE_RECORDS_FROM_ADMITTED625" and
         historical["target"] == "P196.NeutralNineCap.EightBulkUpperTailTenRefinement" and
         historical["count"] == len(historical["records"]) == 105 and
         historical["original_record_count"] == 102 and
         historical["accepted_tail_count"] == historical["accepted_carry_count"] ==
         historical["accepted_sixth_count"] == 1 and
         historical["canonical_map_created"] is False and historical["input_union"] is False and
         historical["input"] == ACCEPTED and historical["all_original104_records_exact"] is True and
         historical["admission"] == text_pin("root_admission") and
         historical["compiler_imports"] == ["Lean.PrivateName", "Std"] and
         historical["accepted_sources_recompiled"] is False and historical["accepted_sources_replayed"] is False and
         historical["pending_external_source_dependencies"] == [] and historical["new_target_accepted"] is False and
         historical["native_result"] is None and historical["order_verified_dependency_before_consumer"] is True and
         historical["all105_records_equal_actual_admitted_map"] is True and
         specification["historical_complete105"] == bindings["complete105"] == text_pin("complete105_binding"),
         "Exact historical accepted105 records or preserved inventory differs")
    for name, record in historical["records"].items():
        need(name in accepted and accepted[name] == record, "Complete historical accepted record changed: " + name)
    historical_positions = {name: index for index, name in enumerate(historical["ordered_required_modules"])}
    need(len(historical_positions) == len(historical["ordered_required_modules"]) == 105 and
         set(historical_positions) == set(historical["records"]) and
         all(child in historical_positions and historical_positions[child] < historical_positions[name]
             for name in historical_positions for child in historical["records"][name]["imports"]
             if child.startswith("P196.")),
         "Historical true-DFS105 order differs")
    complete = bound("complete104_binding")
    need(complete["schema"] == "p196.late-terminal-three-source01.complete-accepted104.v1" and
         complete["status"] == "EXACT_ACCEPTED104_EXTERNAL_RECORDS_FROM_ADMITTED_SIXTH625" and
         complete["target_order"] == TARGET_ORDER and complete["count"] == len(complete["records"]) == 104 and
         complete["original_record_count"] == 102 and complete["accepted_tail_count"] == 1 and
         complete["accepted_carry_count"] == 1 and complete["accepted_sixth_logical_count"] == 0 and
         complete["input"] == ACCEPTED and complete["admission"] == text_pin("root_admission") and
         complete["historical_required105"] == text_pin("complete105_binding") and
         complete["order_kind"] == "TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER" and
         complete["compiler_imports"] == ["Lean.PrivateName", "Std"] and
         complete["all104_records_equal_actual625"] is True and
         complete["all105_historical_records_retained"] is True and
         complete["canonical_map_created"] is False and complete["input_union"] is False and
         complete["accepted_sources_recompiled"] is False and complete["accepted_sources_replayed"] is False and
         complete["pending_external_source_dependencies"] == [] and
         complete["new_target_accepted"] is False and complete["native_result"] is None and
         specification["complete104"] == bindings["complete104"] == text_pin("complete104_binding"),
         "Exact current accepted104 logical closure differs")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    ordered = complete["ordered_required_modules"]
    order_positions = {name: index for index, name in enumerate(ordered)}
    need(len(ordered) == len(order_positions) == 104 and set(ordered) == set(complete["records"]) and
         ordered == source_dependencies["accepted_logical"]["order"] and
         all(child in order_positions and order_positions[child] < order_positions[name]
             for name in ordered for child in complete["records"][name]["imports"]
             if child.startswith("P196.")),
         "Actual complete104 dependency-before-consumer order differs")
    need(complete["records"] == source_dependencies["accepted_logical"]["records"] and
         {**complete["records"], sixth_module: accepted[sixth_module]} == historical["records"] and
         accepted[sixth_module] == admission["added"]["exact_record"],
         "All104 source records or the preserved accepted Sixth supplement changed")
    for module, proof, source_key, object_key in (
            (sixth_module, sixth_proof, "source", "object"),
            (carry_module, carry_proof, "accepted_source", "accepted_object"),
            (tail_module, tail_proof, "source", "object")):
        record = accepted[module]
        need(record["source_sha256"] == proof[source_key]["sha256"] and
             record["object_sha256"] == proof[object_key]["sha256"],
             "Accepted source/object identity differs: " + module)
        pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": proof[source_key]["bytes"]})
        pinned(accepted_root / "payload",
            {"path": record["object"], "sha256": record["object_sha256"], "bytes": proof[object_key]["bytes"]})
    supplier_texts, supplier_keys, source_pool = {}, {}, dict(source_texts)
    for item in source_api["accepted_provider_files"]:
        record = accepted[item["module"]]
        need(record["source_sha256"] == item["source"]["sha256"], "Accepted API source differs")
        path = pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": item["source"]["bytes"]})
        supplier_texts[item["module"]] = path.read_text(encoding="utf-8")
        supplier_keys[item["key"]] = item["module"]
        source_pool[item["module"]] = supplier_texts[item["module"]]
    need(len(supplier_texts) == 14 and len(supplier_keys) == 14 and
         all(supplier_texts[item["module"]].count(item["text"]) == 1 and
             supplier_texts[item["module"]].count(item["header"]) == 1
             for item in source_api["direct_supplier_regions"]) and
         all(supplier_texts[carry_module].count(item["statement"]) == 1
             for item in carry_proof["public_statements"]),
         "Complete accepted supplier bodies or Carry interface differs")
    for binding, target in zip(source_api["inherited_macro_bindings"], source_api["macro_targets"]):
        region = binding["region"] if "region" in binding else binding
        supplied = target["target_region"]
        need(binding["alias"] == region["name"] == target["alias"] and
             source_pool[region["module"]].count(region["text"]) == 1 and
             source_pool[region["module"]].count(region["header"]) == 1 and
             supplied["module"] == target["target_module"] and
             supplied["qualified_name"] == target["target_name"] and supplied["private"] is True and
             supplier_texts[supplied["module"]].count(supplied["text"]) == 1 and
             supplier_texts[supplied["module"]].count(supplied["header"]) == 1 and
             re.findall(r"\x60([A-Za-z0-9_.]+)", region["text"]) ==
             [target["target_module"], target["target_name"]],
             "Complete inherited macro and accepted private declaration differ")
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual Sixth-on-Carry625")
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
        need(local_pending == set(next(item for item in specification["targets"] if item["module"] == name)["pending_same_cohort"]),
             "Exact pending same-cohort suppliers differ")
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source project dependency closure differs")
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 104,
         "Exact accepted104 closure and the two pending same-cohort edges differ")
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
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ADMITTED_SIXTH_CARRY625_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual Sixth-on-Carry625 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, plan = build_actual_specification(c)
    dependencies = validate_primitive_plan(c, bundle, plan)
    prepared = [(TARGET_BINDINGS[name]["path"],
                 regular(bundle, "source/" + name.replace(".", "/") + ".lean")) for name in TARGET_ORDER]
    prepared.append((NEW_PLAN, regular(bundle, "proof_plan.json")))
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted_sixth_carry625/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 27, "Exact fresh data-write scope differs")
    for path, _ in prepared:
        destination = c["source_repo"] / relative(path)
        need(not os.path.lexists(destination), "Preserve every existing source or evidence destination: " + path)
    object_root = c["root"] / "accepted_sixth_carry625/intake/payload"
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
        "schema": "e8-late-terminal-three-sixth625-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 3, "selected_endpoint_count": 13,
        "accepted_dependency_count": len(dependencies),
        "accepted_dependency_bindings": dependencies, "all_accepted_source_files_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invoked": False, "checker_invoked": False,
        "intake_main_invoked": False, "predicate_evaluated": False, "catalog_invoked": False,
        "git_mutation": False, "source_commit_or_context_created": False,
        "new_acceptance_claimed": False})
    checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original Sixth-on-Carry625 metadata changed while staging")
    return {"status": "LATE_TERMINAL_THREE_SIXTH625_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 3, "printed_endpoints": 13, "required_project_dependencies": 104,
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
    need(record["schema"] == "e8-late-terminal-three-sixth625-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed three-target late-terminal scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 3 and record["selected_endpoint_count"] == 13 and
         record["accepted_dependency_count"] == 104, "Source preservation or scope differs")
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
    prior = prior_phase(c, "prepare", "LATE_TERMINAL_THREE_SIXTH625_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original Sixth-on-Carry625 changed before source freeze")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "late_terminal_three_sixth625_source_pins.json")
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
        "Freeze reviewed three-target late-terminal sources over admitted Sixth-on-Carry625"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "late_terminal_three_sixth625_source.bundle"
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
    need(accepted_metadata(c) == ACCEPTED, "Original Sixth-on-Carry625 metadata changed during local freeze")
    result = {"schema": "e8-late-terminal-three-sixth625-source-freeze-receipt-v1",
        "status": "LATE_TERMINAL_THREE_SIXTH625_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "late_terminal_three_sixth625_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 3, "printed_endpoints": 13, "literal_modules": 0, "proof_modules": 3,
        "required_project_dependencies": 104, "accepted_parent_module": STAGING["accepted_parent_module"],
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




