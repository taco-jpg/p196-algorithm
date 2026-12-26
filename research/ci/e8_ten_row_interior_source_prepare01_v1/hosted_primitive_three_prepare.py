#!/usr/bin/env python3
"""Restore original LocalColumns616 and freeze the reviewed TenRow interior countercontrol.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-ten-row-interior-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-ten-row-interior-source-prepare01.yml"
SCHEMA = "e8-ten-row-interior-hosted-source-prepare-plan-v1"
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
PARTITION_TRANSPORT = "b87588c8dc9da1d56bc6bc8ad24331c9c8f3a3b2cd6b5620aa7fdd8c68679458"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12"
INTAKE_STATUS = "EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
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
    "bytes": 72039070,
    "sha256": "3f3baa1651ad2cf491c6a5816413f8a767eab237f119b6221e4f862e856d342a"
}
RESULT_ZIP = {
    "bytes": 24224966,
    "sha256": "1613989c9caefa507dc9ac1017403fdd35eec667785895af9c614bc029ad7844"
}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "1007d5b8afe1f549442677da89c6b20a4a4a67d2b54dcda1ada40df6f3f023d3"
MASTER = "4d4fbfad2a662d9901f776209b61f6d2bb9f66582333e5cee49691423ad5c7d9"
GATE_MANIFEST = "b5d20d68fe7514c1f10072fe1e8a07b8e79580735bc7eae4391571f2d82dd132"
NATIVE_CONTEXT = "1615f0e31ef44406d52a138b5dbd2e0e6ddb5cc105bf56cd71755282ce654730"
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
        "path": "research/ci/e8_ten_row_interior_source_prepare01_v1/reassemble_local616_original_member.py",
        "sha256": "aea6fe450cad266ed39fe09e4ffa7fe4e37b31c393f663764b0e749b6138a1c8",
        "bytes": 6088
    },
    "delta_content": {
        "path": "research/ci/e8_ten_row_interior_source_prepare01_v1/intake_delta_content_transport_partitioned_v1.py",
        "sha256": "b87588c8dc9da1d56bc6bc8ad24331c9c8f3a3b2cd6b5620aa7fdd8c68679458",
        "bytes": 15482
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
            "bytes": 72039070,
            "sha256": "3f3baa1651ad2cf491c6a5816413f8a767eab237f119b6221e4f862e856d342a"
        },
        "manifest_sha256": "1007d5b8afe1f549442677da89c6b20a4a4a67d2b54dcda1ada40df6f3f023d3",
        "parts_manifest": {
            "path": "reports/research/EightLocalColumnsPrefixIntake/51799160201/original_member_parts/17854106537/packed/intake_delta_content.zip/PARTS.json",
            "sha256": "1465f63d747cba97af2c0c30b23180b921702d027a0f5258118c0ed6f78c4434",
            "bytes": 8425
        },
        "logical_archive_path": "reports/research/EightLocalColumnsPrefixIntake/51799160201/original_output/packed/intake_delta_content.zip"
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
        "path": "research/ci/e8_ten_row_interior_source_prepare01_v1/references/actual_local616_source_pins.json",
        "sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
        "bytes": 3489
    },
    "controller_sha256": "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
}
C11 = "research/ci/e8_ten_row_interior_source_prepare01_v1"
ACCEPTED = {
    "pairs": 616,
    "source_plan_sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
    "intake_receipt_sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
    "modules_sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_ten_row_interior_source_prepare01_v1/STATIC_FILES.json",
    "sha256": "42b2ff98776ad63d9285b65bc298d4e3219bf917d6afc08ffaeeaf2f22ca84c9",
    "bytes": 4045
}
INPUT_CHECKPOINT = "research/checkpoints/e8-ten-row-interior-source-prepare01"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-ten-row-interior-source-prepare01",
    "static_inputs": {
        "path": "research/ci/e8_ten_row_interior_source_prepare01_v1/STATIC_FILES.json",
        "sha256": "42b2ff98776ad63d9285b65bc298d4e3219bf917d6afc08ffaeeaf2f22ca84c9",
        "bytes": 4045
    },
    "source_branch": "e8-native-source/e8-ten-row-interior01",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/ten_row_interior01_source_pins.json",
    "proof_plan": {
        "path": "research/checkpoints/e8-ten-row-interior-source-prepare01/bundle/proof_plan.json",
        "sha256": "3912456035257e70607c66e85e64b882b4edc088cd87f13ed0dc1b7c1542f0b4",
        "bytes": 293048
    },
    "evidence_copies": [
        {
            "bundle_path": "contracts/TenRowInterior.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/contracts__TenRowInterior.json",
            "sha256": "46ec6e0f3da4adbb14bd3cc83a0fe99a8f649fe225f93af005d6df0d27b2c972",
            "bytes": 2500
        },
        {
            "bundle_path": "proof_source/AUTHORING_HISTORY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/proof_source__AUTHORING_HISTORY.json",
            "sha256": "606d9fd994963f2ec242ba7465932cf94c4ee16117a986392041c24e84e528c3",
            "bytes": 783
        },
        {
            "bundle_path": "proof_source/API_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/proof_source__API_BINDINGS.json",
            "sha256": "4f7cc78d1175ede16ff2f8a9da109f7257944df4a135ceca3fd8515fd37890d7",
            "bytes": 39451
        },
        {
            "bundle_path": "proof_source/STATIC_CHECKS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/proof_source__STATIC_CHECKS.json",
            "sha256": "7aafdd763feb9cd7cb2a9983c9250a79eeba6f4d79fc46e5ada5b437886d1081",
            "bytes": 37378
        },
        {
            "bundle_path": "dependencies/TEN_ROW_REQUIRED_IMPORTS100.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/dependencies__TEN_ROW_REQUIRED_IMPORTS100.json",
            "sha256": "ee999f45a542121f0f9f4ba55ac41d03ae7c47b99bf6461c595cb6066c77535f",
            "bytes": 137879
        },
        {
            "bundle_path": "reviews/TenRowInterior.root.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/reviews__TenRowInterior.root.json",
            "sha256": "c263fd564b33f66cfa8ea6eaf23f6dae46fbb822d2fcce39655ee7dc5cc0458a",
            "bytes": 34499
        },
        {
            "bundle_path": "packets/TenRowInterior.SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/packets__TenRowInterior.SOURCE_PACKET.json",
            "sha256": "5877551a29cf3416b05507809f139f6b7cca6a0dbfb9ce3587eb21b4ac6390d6",
            "bytes": 9737
        },
        {
            "bundle_path": "dependencies/ORIGINAL99_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/dependencies__ORIGINAL99_BINDINGS.json",
            "sha256": "a86130de4bbaea3088a4ca0867057b8073657df0212b2a12e1e0df95efa53584",
            "bytes": 136024
        },
        {
            "bundle_path": "dependencies/LOCAL616_IMPORTS100.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/dependencies__LOCAL616_IMPORTS100.json",
            "sha256": "2a6ee875aae77215c298dbdd5a217d1b3bdda7e75d14ef9bd6bdbc188afe0fed",
            "bytes": 142468
        },
        {
            "bundle_path": "native_original/ACCEPTANCE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/native_original__ACCEPTANCE.json",
            "sha256": "75bcd218d037b82fa49baa3e319e021338eda293fce1b6ebfea53a1d7a33a069",
            "bytes": 12928
        },
        {
            "bundle_path": "native_original/target000_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/native_original__target000_receipt.json",
            "sha256": "26cacc24bd03aae98677ec3e83a16f3670380b58d74cd6431a1c1b35ae03aff8",
            "bytes": 5687
        },
        {
            "bundle_path": "native_original/transport_artifact.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/native_original__transport_artifact.json",
            "sha256": "5f1d2ceaedd192e3a3dc60805c1012b93ae6a248fda2b3cad28bc4d1749f5d0e",
            "bytes": 2095
        },
        {
            "bundle_path": "specification/PRIMITIVE_TARGET_DESCRIPTOR.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/specification__PRIMITIVE_TARGET_DESCRIPTOR.json",
            "sha256": "1c9ccb72b4148dbd0955b6e04f38b06d539eb5ed19bfb47df1a03ab94f3a87ef",
            "bytes": 14050
        },
        {
            "bundle_path": "actual_binding/ACTUAL_PRIMITIVE_LOCAL616_BINDING.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/actual_binding__ACTUAL_PRIMITIVE_LOCAL616_BINDING.json",
            "sha256": "a00d0d52eef0045f419c1c93a49e170bd7d10baf3e6d2012bc419842cf9512e4",
            "bytes": 15391
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/actual_accepted_input_source_pins.json",
            "sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
            "bytes": 3489
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/actual_accepted_input_receipt.json",
            "sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
            "bytes": 551070
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1/actual_accepted_input_modules.json",
            "sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a",
            "bytes": 1792082
        }
    ],
    "required_project_dependency_count": 100,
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
        "P196.NeutralNineCap.EightBulkLocalColumns",
        "P196.NeutralNineCap.EightBulkMass",
        "P196.NeutralNineCap.EightBulkPeriod",
        "P196.NeutralNineCap.EightBulkPrefixLift",
        "P196.NeutralNineCap.EightBulkPrefixReturn",
        "P196.NeutralNineCap.EightBulkRotation",
        "P196.NeutralNineCap.EightBulkTwoColumnGraph",
        "P196.NeutralNineCap.EightBulkWidth",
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
    "original99_binding": {
        "path": "bundle/dependencies/ORIGINAL99_BINDINGS.json",
        "sha256": "a86130de4bbaea3088a4ca0867057b8073657df0212b2a12e1e0df95efa53584",
        "bytes": 136024
    },
    "accepted_parent_module": "P196.NeutralNineCap.EightBulkLocalColumns",
    "accepted_parent_source_sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
    "accepted_parent_object_sha256": "aeb599a9f5d875984b28d5b88ad9b5add751623fdb03ef3b170aff7599477836",
    "target_count": 1,
    "printed_endpoints": 1,
    "original_bundle_members": 16,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_modules": [
        {
            "module": "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkTenRowInteriorCountercontrol.lean",
            "sha256": "150409be502da0fa07e4467c03fafd35d0e20f80dc4c5c279b60b8f994eb9b15",
            "bytes": 8734,
            "imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkTenRowInteriorCountercontrol.ten_rows_admit_inner_uniform_window"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 4000000",
                "set_option maxRecDepth 1000"
            ],
            "new_mathematical_credit": True,
            "source_scope": "One fixed coherent ten-row physical prefix: nine original Accept edges, actual crop-following observation, five inner reference cells and both true carry arrays. No positive304*k closing return, Fields.Laws, cap exclusion or original196 claim; phase10 terminal mismatch concerns only this same-width27 continuation. Twenty written closed kernel obligations remain uncompiled."
        }
    ],
    "target_order": [
        "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol"
    ],
    "endpoint_counts": [
        1
    ],
    "same_cohort_imports": [],
    "closed_source_descriptor": {
        "path": "specification/PRIMITIVE_TARGET_DESCRIPTOR.json",
        "sha256": "1c9ccb72b4148dbd0955b6e04f38b06d539eb5ed19bfb47df1a03ab94f3a87ef",
        "bytes": 14050
    },
    "mathematical_reviews": [
        {
            "path": "reviews/TenRowInterior.root.json",
            "git_blob": "a210a9b59f2c56975ad39848b964d72519f314fd",
            "sha256": "c263fd564b33f66cfa8ea6eaf23f6dae46fbb822d2fcce39655ee7dc5cc0458a",
            "bytes": 34499,
            "module": "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol",
            "schema": "e8-ten-row-interior-countercontrol-root-source-peer-v1",
            "status": "PASS_MATHEMATICAL_SOURCE_API_REVIEW_ONLY_UNCOMPILED",
            "status_key": "status",
            "source_key": "source",
            "reviewer": "root"
        }
    ],
    "cached_parent_not_imported": False,
    "per_source_project_dependency_counts": {
        "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol": 100
    },
    "complete100_binding": {
        "path": "bundle/dependencies/LOCAL616_IMPORTS100.json",
        "sha256": "2a6ee875aae77215c298dbdd5a217d1b3bdda7e75d14ef9bd6bdbc188afe0fed",
        "bytes": 142468
    },
    "original_source_packet": {
        "path": "packets/TenRowInterior.SOURCE_PACKET.json",
        "git_blob": "49c1c6c2a5b82d6cabbc5cafc66a971e27f04cf3",
        "sha256": "5877551a29cf3416b05507809f139f6b7cca6a0dbfb9ce3587eb21b4ac6390d6",
        "bytes": 9737
    },
    "source_dependency_packet": {
        "path": "dependencies/TEN_ROW_REQUIRED_IMPORTS100.json",
        "git_blob": "e3ede3038145c7601d42e02a5f0ca3306be4c9a0",
        "sha256": "ee999f45a542121f0f9f4ba55ac41d03ae7c47b99bf6461c595cb6066c77535f",
        "bytes": 137879
    }
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkTenRowInteriorCountercontrol.lean",
        "sha256": "150409be502da0fa07e4467c03fafd35d0e20f80dc4c5c279b60b8f994eb9b15",
        "bytes": 8734
    },
    {
        "path": "bundle/contracts/TenRowInterior.json",
        "sha256": "46ec6e0f3da4adbb14bd3cc83a0fe99a8f649fe225f93af005d6df0d27b2c972",
        "bytes": 2500
    },
    {
        "path": "bundle/proof_source/AUTHORING_HISTORY.json",
        "sha256": "606d9fd994963f2ec242ba7465932cf94c4ee16117a986392041c24e84e528c3",
        "bytes": 783
    },
    {
        "path": "bundle/proof_source/API_BINDINGS.json",
        "sha256": "4f7cc78d1175ede16ff2f8a9da109f7257944df4a135ceca3fd8515fd37890d7",
        "bytes": 39451
    },
    {
        "path": "bundle/proof_source/STATIC_CHECKS.json",
        "sha256": "7aafdd763feb9cd7cb2a9983c9250a79eeba6f4d79fc46e5ada5b437886d1081",
        "bytes": 37378
    },
    {
        "path": "bundle/dependencies/TEN_ROW_REQUIRED_IMPORTS100.json",
        "sha256": "ee999f45a542121f0f9f4ba55ac41d03ae7c47b99bf6461c595cb6066c77535f",
        "bytes": 137879
    },
    {
        "path": "bundle/reviews/TenRowInterior.root.json",
        "sha256": "c263fd564b33f66cfa8ea6eaf23f6dae46fbb822d2fcce39655ee7dc5cc0458a",
        "bytes": 34499
    },
    {
        "path": "bundle/packets/TenRowInterior.SOURCE_PACKET.json",
        "sha256": "5877551a29cf3416b05507809f139f6b7cca6a0dbfb9ce3587eb21b4ac6390d6",
        "bytes": 9737
    },
    {
        "path": "bundle/dependencies/ORIGINAL99_BINDINGS.json",
        "sha256": "a86130de4bbaea3088a4ca0867057b8073657df0212b2a12e1e0df95efa53584",
        "bytes": 136024
    },
    {
        "path": "bundle/dependencies/LOCAL616_IMPORTS100.json",
        "sha256": "2a6ee875aae77215c298dbdd5a217d1b3bdda7e75d14ef9bd6bdbc188afe0fed",
        "bytes": 142468
    },
    {
        "path": "bundle/native_original/ACCEPTANCE.json",
        "sha256": "75bcd218d037b82fa49baa3e319e021338eda293fce1b6ebfea53a1d7a33a069",
        "bytes": 12928
    },
    {
        "path": "bundle/native_original/target000_receipt.json",
        "sha256": "26cacc24bd03aae98677ec3e83a16f3670380b58d74cd6431a1c1b35ae03aff8",
        "bytes": 5687
    },
    {
        "path": "bundle/native_original/transport_artifact.json",
        "sha256": "5f1d2ceaedd192e3a3dc60805c1012b93ae6a248fda2b3cad28bc4d1749f5d0e",
        "bytes": 2095
    },
    {
        "path": "bundle/specification/PRIMITIVE_TARGET_DESCRIPTOR.json",
        "sha256": "1c9ccb72b4148dbd0955b6e04f38b06d539eb5ed19bfb47df1a03ab94f3a87ef",
        "bytes": 14050
    },
    {
        "path": "bundle/actual_binding/ACTUAL_PRIMITIVE_LOCAL616_BINDING.json",
        "sha256": "a00d0d52eef0045f419c1c93a49e170bd7d10baf3e6d2012bc419842cf9512e4",
        "bytes": 15391
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "3912456035257e70607c66e85e64b882b4edc088cd87f13ed0dc1b7c1542f0b4",
        "bytes": 293048
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/ten_row_interior01_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/ten_row_interior_from_local616_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-ten-row-interior01"
COHORT_ID = "tenrowinterior01"
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol": {
        "module": "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkTenRowInteriorCountercontrol.lean",
        "sha256": "150409be502da0fa07e4467c03fafd35d0e20f80dc4c5c279b60b8f994eb9b15",
        "bytes": 8734,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkTenRowInteriorCountercontrol.ten_rows_admit_inner_uniform_window"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 4000000",
            "set_option maxRecDepth 1000"
        ],
        "new_mathematical_credit": True,
        "source_scope": "One fixed coherent ten-row physical prefix: nine original Accept edges, actual crop-following observation, five inner reference cells and both true carry arrays. No positive304*k closing return, Fields.Laws, cap exclusion or original196 claim; phase10 terminal mismatch concerns only this same-width27 continuation. Twenty written closed kernel obligations remain uncompiled."
    }
}
EXPECTED_COUNTS = {
    "modules": 1,
    "restoration_modules": 0,
    "new_proof_modules": 1,
    "literal_data_modules": 0,
    "printed_endpoints": 1,
    "restored_endpoints": 0,
    "new_endpoints": 1
}
EXPECTED_SCOPE = {
    "graph_query": False,
    "reused_pairs": 616,
    "accepted_sources_repeated": False,
    "accepted_sources_recompiled": False,
    "accepted_sources_replayed": False,
    "source_only": True,
    "new_sources_uncompiled": True,
    "mathematical_acceptance_claimed": False,
    "literal_modules": 0,
    "proof_modules": 1,
    "printed_endpoints": 1,
    "endpoint_counts": [
        1
    ],
    "accepted_dependency_count": 100,
    "per_source_dependency_counts": {
        "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol": 100
    },
    "same_cohort_imports": [],
    "cached_LocalColumns_not_imported": False,
    "requires_EvenCharge": False,
    "requires_LocalColumns": True,
    "requires_NarrowCapExclusion": False,
    "requires_Recurrence": False,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED",
    "MassCover_target_or_import": False,
    "Scalar_or_Moving_target_or_import": False,
    "full_cap_exclusion_or_physical_realization_claimed": False,
    "graph_witness_target_or_import": False,
    "ten_row_interior_fixed_countercontrol_pending": True
}
INDEPENDENT_SOURCE_REVIEW = {
    "schema": "e8-ten-row-interior-countercontrol-root-source-peer-v1",
    "status": "PASS_MATHEMATICAL_SOURCE_API_REVIEW_ONLY_UNCOMPILED",
    "p196_status": "UNDECIDED",
    "source": {
        "git_blob": "1ca455ef4413cf5e0694a880fd703e80471810ac",
        "sha256": "150409be502da0fa07e4467c03fafd35d0e20f80dc4c5c279b60b8f994eb9b15",
        "bytes": 8734
    },
    "module": "P196.NeutralNineCap.EightBulkTenRowInteriorCountercontrol",
    "endpoints": [
        "NeutralNineCap.EightBulkTenRowInteriorCountercontrol.ten_rows_admit_inner_uniform_window"
    ],
    "candidate": "23d60e1c03acfaa9d26172279da90b0b51adf73c",
    "tree": "41dcfe3427813ef3efd2eba419438b86d4700256",
    "packet": {
        "git_blob": "49c1c6c2a5b82d6cabbc5cafc66a971e27f04cf3",
        "sha256": "5877551a29cf3416b05507809f139f6b7cca6a0dbfb9ce3587eb21b4ac6390d6",
        "bytes": 9737
    },
    "scope": {
        "cap_width": 19,
        "complete_width": 27,
        "source_phases": [
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9
        ],
        "rows": [
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            10
        ],
        "rotation": 5,
        "absolute_observation": "15 for phases1..7,14 for phases8..10",
        "observation_update": "observation(u+1)=observation(u)-actual targetLeft.length",
        "uniform_cells": "Five SAME actual coefficients at observation(u)+d,0<=d<=4",
        "actual_carries": "Both actual forward-prefix and reversed-suffix carries at observation(u)+d,0<=d<=5, equal sixValue5u/10",
        "actual_guards": "Nine full original rightFrameAt Accept propositions, including exterior and terminal guards",
        "strict_cap_margin": "8<=observation(u), observation(u)+4<complete row length",
        "terminal_stop": "At source phase10 the actual raw terminal at complete length27 is0; the original target-left is[] and target-right is[5]."
    },
    "accepted_input": {
        "name": "Local616",
        "map": {
            "git_blob": "91ab69d07929147801518e10c2574cbb02811c93",
            "sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a",
            "bytes": 1792082
        },
        "complete_required_records": 100,
        "recursive_project_count": 100,
        "direct_imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns"
        ],
        "mixed_context_required": False,
        "pending_imports": []
    },
    "mathematical_review": {
        "witness": "Ten explicit cap rows of width19 are combined with the original eight-cell word; nine complete original Accept propositions reuse each target as the next source.",
        "observation": "The five actual cells at observation15 on phases1..7 and observation14 on phases8..10 are the same six-clock reference values. Both actual normalization scans are asserted at six window boundaries.",
        "crop": "The source tracks the original phase7 target-left crop through observation(u+1)=observation(u)-crop. It does not identify fixed and moving windows without an explicit coordinate equation.",
        "same_source": "Cell values, prefix carries, suffix carries, exterior guards and terminal columns all use the SAME complete row function and original rightFrameAt fields.",
        "finite_scope": "The statement quantifies only over the displayed ten rows and nine edges. It has no positive304*k return, no closing edge, no Fields.Laws or graph-realization premise or conclusion.",
        "terminal_limit": "The exact source records raw position27 as0 and phase10 target-right[5]. This obstructs a continuation of the same complete width27; the public endpoint records these concrete terminal facts without claiming a global cap exclusion.",
        "proof_structure": "Twenty separate closed decidable propositions are written for kernel checking, then combined by finite index cases. Root has not evaluated them or run a census.",
        "significance_if_compiled": "A deeper uniform window can survive nine genuine physical edges including a crop. The six-edge terminal obstruction alone therefore cannot eliminate every inward reference window; a whole-return argument must use further temporal or closing constraints."
    },
    "checks": [
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/source/EightBulkTenRowInteriorCountercontrol.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/history/initial_seven_row_source.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/CONTRACT.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/API_BINDINGS.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/DEPENDENCIES.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/SYMBOLIC_DERIVATION.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/AUTHORING_HISTORY.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/OWNERSHIP_AND_SCOPE.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/LocalColumns.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/Rotation.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/PeriodicCapGluingCore.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/LiteralAdapter.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/AcceptedWidthFourFrames.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/SevenFrameLiteralBridge.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/CarrySeparation.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/TraceExit.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/SixChecker.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/FrontierZeroCycle.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/NeutralRunInverse.lean",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/STATIC_CHECKS.json",
            "ok": True
        },
        {
            "name": "Exact complete evidence research/checkpoints/e8-ten-row-interior-countercontrol-source-v1/references/CONTROL_AGENTS.md",
            "ok": True
        },
        {
            "name": "Source exact",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.Drafts.Agent120NeutralBandCalibration.A120Base",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.Drafts.Agent120NeutralBandCalibration.A120Template",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.LatticeBand.Band",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.LatticeBand.Digits",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.MovingWall.Norm",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.LatticeBand.Pairs",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.MovingWall.NineWireCore",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.FrontierZeroCycle",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.CarrySeparation",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.TraceExit",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.NeutralRunInverse",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.NeutralEvenBarrier",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.TerminalPrefixProduct",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.TerminalPrefixConstruct",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.SevenFrameEntry",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.SevenFrameConstruct",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.SevenFrameLiteralBridge",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.TwoColumnJoin",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.PhaseSevenCutJoin",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.PhaseSevenRenewalHead",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.PhaseSevenTwelve",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.WidthEighteenRepair",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.RenewalPrefixBarrier",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.MovingWall.Step",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.MovingWall.Cert",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.LatticeBand.Step",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.LatticeBand.Cert",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.Agent2SaturatedProfile.ExteriorCharge",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.RootedAllPhaseMod11.Core",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.PaperMod11.Words",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76AssemblyMod11.Core",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76AssemblyMod11.Data",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.PhaseFacts",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderData",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.P8UniversalPump.Data",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.V3JunctionClosure.Phases",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.V3JunctionClosure.Step",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.Normalization",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.Junction",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.Window",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderChecks",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock00",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock01",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock02",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock03",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock04",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock05",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock06",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock07",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock08",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock09",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock10",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock11",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock12",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock13",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock14",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock15",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock16",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock17",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderBlock18",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.BorderFacts",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.Acceptance",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.VariableWindow",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.VariableAcceptance",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.Assembly",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.Lift",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76CycleLift.VariableLift",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76DeterministicSuccessor.WidthControl",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76WidthFourExclusion.WidthFourFrames",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76LiteralBridge.Adapter",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N228CycleLift.PhaseReduction",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N228CycleLift.Target",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N76LiteralBridge.PeriodicAdapter",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.AlternateEntry",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.RepairedEntry",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CarrySeparation.RepairedUniform",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.UniformCapGluing.Core",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.UniformCapGluing.Collar",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CycleLift.Target",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CycleLift.Lift",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N152CycleLift.Assembly",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N228CycleLift.ClosedAssembly",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.N228CycleLift.Assembly",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.UniformCapGluing.First228",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.PeriodicCapGluing.Core",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkRotation",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkTwoColumnGraph",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkPrefixLift",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.UniformCapAccounting.Charge",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkMass",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.UniformCapGluing.SixChecker",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.UniformCapGluing.Right114",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkCuts",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkPeriod",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkCutPeriod",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkWidth",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkPrefixReturn",
            "ok": True
        },
        {
            "name": "Full accepted input record P196.NeutralNineCap.EightBulkLocalColumns",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkLocalColumns",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkPrefixReturn",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkPrefixLift",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkTwoColumnGraph",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkRotation",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.FrontierZeroCycle",
            "ok": True
        },
        {
            "name": "Dependency available P196.MovingWall.NineWireCore",
            "ok": True
        },
        {
            "name": "Dependency available P196.MovingWall.Norm",
            "ok": True
        },
        {
            "name": "Dependency available P196.LatticeBand.Band",
            "ok": True
        },
        {
            "name": "Dependency available P196.Drafts.Agent120NeutralBandCalibration.A120Template",
            "ok": True
        },
        {
            "name": "Dependency available P196.Drafts.Agent120NeutralBandCalibration.A120Base",
            "ok": True
        },
        {
            "name": "Dependency available P196.LatticeBand.Digits",
            "ok": True
        },
        {
            "name": "Dependency available P196.LatticeBand.Pairs",
            "ok": True
        },
        {
            "name": "Dependency available P196.UniformCapGluing.First228",
            "ok": True
        },
        {
            "name": "Dependency available P196.UniformCapGluing.Collar",
            "ok": True
        },
        {
            "name": "Dependency available P196.UniformCapGluing.Core",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76LiteralBridge.PeriodicAdapter",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76LiteralBridge.Adapter",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.SevenFrameLiteralBridge",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.SevenFrameConstruct",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.SevenFrameEntry",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.TerminalPrefixConstruct",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.TerminalPrefixProduct",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.NeutralEvenBarrier",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.NeutralRunInverse",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.TraceExit",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.CarrySeparation",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.RenewalPrefixBarrier",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.WidthEighteenRepair",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.TwoColumnJoin",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.PhaseSevenTwelve",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.PhaseSevenRenewalHead",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.PhaseSevenCutJoin",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76WidthFourExclusion.WidthFourFrames",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76DeterministicSuccessor.WidthControl",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.VariableLift",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.VariableAcceptance",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.Acceptance",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.Junction",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.Normalization",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderData",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.PhaseFacts",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76AssemblyMod11.Data",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76AssemblyMod11.Core",
            "ok": True
        },
        {
            "name": "Dependency available P196.MovingWall.Cert",
            "ok": True
        },
        {
            "name": "Dependency available P196.MovingWall.Step",
            "ok": True
        },
        {
            "name": "Dependency available P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
            "ok": True
        },
        {
            "name": "Dependency available P196.RootedAllPhaseMod11.Core",
            "ok": True
        },
        {
            "name": "Dependency available P196.LatticeBand.Cert",
            "ok": True
        },
        {
            "name": "Dependency available P196.LatticeBand.Step",
            "ok": True
        },
        {
            "name": "Dependency available P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
            "ok": True
        },
        {
            "name": "Dependency available P196.Agent2SaturatedProfile.ExteriorCharge",
            "ok": True
        },
        {
            "name": "Dependency available P196.PaperMod11.Words",
            "ok": True
        },
        {
            "name": "Dependency available P196.V3JunctionClosure.Step",
            "ok": True
        },
        {
            "name": "Dependency available P196.V3JunctionClosure.Phases",
            "ok": True
        },
        {
            "name": "Dependency available P196.P8UniversalPump.Data",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.Window",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderFacts",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock00",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderChecks",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock01",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock02",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock03",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock04",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock05",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock06",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock07",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock08",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock09",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock10",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock11",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock12",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock13",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock14",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock15",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock16",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock17",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.BorderBlock18",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.VariableWindow",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.Lift",
            "ok": True
        },
        {
            "name": "Dependency available P196.N76CycleLift.Assembly",
            "ok": True
        },
        {
            "name": "Dependency available P196.N228CycleLift.Target",
            "ok": True
        },
        {
            "name": "Dependency available P196.N228CycleLift.PhaseReduction",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.RepairedUniform",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.RepairedEntry",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CarrySeparation.AlternateEntry",
            "ok": True
        },
        {
            "name": "Dependency available P196.N228CycleLift.Assembly",
            "ok": True
        },
        {
            "name": "Dependency available P196.N228CycleLift.ClosedAssembly",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CycleLift.Assembly",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CycleLift.Lift",
            "ok": True
        },
        {
            "name": "Dependency available P196.N152CycleLift.Target",
            "ok": True
        },
        {
            "name": "Dependency available P196.PeriodicCapGluing.Core",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkWidth",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkCutPeriod",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkCuts",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkMass",
            "ok": True
        },
        {
            "name": "Dependency available P196.UniformCapAccounting.Charge",
            "ok": True
        },
        {
            "name": "Dependency available P196.UniformCapGluing.Right114",
            "ok": True
        },
        {
            "name": "Dependency available P196.UniformCapGluing.SixChecker",
            "ok": True
        },
        {
            "name": "Dependency available P196.NeutralNineCap.EightBulkPeriod",
            "ok": True
        },
        {
            "name": "Exactly100 current accepted dependencies",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N152CarrySeparation.CarrySeparation digits",
            "ok": True
        },
        {
            "name": "Exact API excerpt digits",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N152CarrySeparation.CarrySeparation window",
            "ok": True
        },
        {
            "name": "Exact API excerpt window",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N152CarrySeparation.TraceExit exitCarry",
            "ok": True
        },
        {
            "name": "Exact API excerpt exitCarry",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N152CarrySeparation.SevenFrameLiteralBridge bounded",
            "ok": True
        },
        {
            "name": "Exact API excerpt bounded",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N152CarrySeparation.SevenFrameLiteralBridge frameWindow",
            "ok": True
        },
        {
            "name": "Exact API excerpt frameWindow",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N152CarrySeparation.SevenFrameLiteralBridge Accept",
            "ok": True
        },
        {
            "name": "Exact API excerpt Accept",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkLocalColumns cell",
            "ok": True
        },
        {
            "name": "Exact API excerpt cell",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkLocalColumns lowAt",
            "ok": True
        },
        {
            "name": "Exact API excerpt lowAt",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkLocalColumns highAt",
            "ok": True
        },
        {
            "name": "Exact API excerpt highAt",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation phase",
            "ok": True
        },
        {
            "name": "Exact API excerpt phase",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation shift",
            "ok": True
        },
        {
            "name": "Exact API excerpt shift",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation word",
            "ok": True
        },
        {
            "name": "Exact API excerpt word",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation lowIn",
            "ok": True
        },
        {
            "name": "Exact API excerpt lowIn",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation highIn",
            "ok": True
        },
        {
            "name": "Exact API excerpt highIn",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation highA",
            "ok": True
        },
        {
            "name": "Exact API excerpt highA",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.EightBulkRotation rightFrameAt",
            "ok": True
        },
        {
            "name": "Exact API excerpt rightFrameAt",
            "ok": True
        },
        {
            "name": "Accepted API source P196.PeriodicCapGluing.Core rightFrame",
            "ok": True
        },
        {
            "name": "Exact API excerpt rightFrame",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N76LiteralBridge.Adapter ofPublic",
            "ok": True
        },
        {
            "name": "Exact API excerpt ofPublic",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N76LiteralBridge.Adapter tableFrame",
            "ok": True
        },
        {
            "name": "Exact API excerpt tableFrame",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N76WidthFourExclusion.WidthFourFrames Frame",
            "ok": True
        },
        {
            "name": "Exact API excerpt Frame",
            "ok": True
        },
        {
            "name": "Accepted API source P196.N76WidthFourExclusion.WidthFourFrames frames",
            "ok": True
        },
        {
            "name": "Exact API excerpt frames",
            "ok": True
        },
        {
            "name": "Accepted API source P196.UniformCapGluing.SixChecker sixCycle",
            "ok": True
        },
        {
            "name": "Exact API excerpt sixCycle",
            "ok": True
        },
        {
            "name": "Accepted API source P196.UniformCapGluing.SixChecker sixValue",
            "ok": True
        },
        {
            "name": "Exact API excerpt sixValue",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.FrontierZeroCycle eightEven",
            "ok": True
        },
        {
            "name": "Exact API excerpt eightEven",
            "ok": True
        },
        {
            "name": "Accepted API source P196.NeutralNineCap.FrontierZeroCycle eightOdd",
            "ok": True
        },
        {
            "name": "Exact API excerpt eightOdd",
            "ok": True
        },
        {
            "name": "One direct accepted LocalColumns import",
            "ok": True
        },
        {
            "name": "Sole public endpoint",
            "ok": True
        },
        {
            "name": "Twenty distinct closed proof obligations written",
            "ok": True
        },
        {
            "name": "Nine full same-row edges",
            "ok": True
        },
        {
            "name": "Bounded finite horizon",
            "ok": True
        },
        {
            "name": "Actual prefix and suffix carries",
            "ok": True
        },
        {
            "name": "Actual crop-linked coordinates",
            "ok": True
        },
        {
            "name": "No placeholder or new axiom",
            "ok": True
        },
        {
            "name": "Kernel evaluation not invoked by root",
            "ok": True
        }
    ],
    "compiler_calls": 0,
    "checker_calls": 0,
    "original_payload_reads": 0,
    "ground_witness_evaluations": 0,
    "new_mathematical_credit": 0,
    "remaining_gate": "First strict Lean compilation of this exact source against unchanged accepted Local616 objects, same-object official replay and sole-endpoint axiom audit."
}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "staging", "limits"}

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
        need(repo == controls / "e8-primitive-three-checkout", "Unexpected nested source checkout")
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
    need(p["runner"]["path"] == C11 + "/hosted_primitive_three_prepare.py", "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    need(all(isinstance(ACCEPTED[key], str) for key in
             ("intake_receipt_sha256", "modules_sha256")) and
         all(isinstance(item["bytes"], int) and item["bytes"] > 0
             for item in STAGING["actual_metadata"]), "Actual LocalColumns616 bindings remain unclosed")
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
         os.environ.get("GITHUB_JOB") == "three-primitive-source-prepare", "Wrong workflow event or job")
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
        for name in ("inputs", "accepted616", "input_bundle", "freeze"):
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
    for path_key, hash_key, wanted in (("intake_path", "intake_sha256", RESULT_INTAKE),
            ("utility_path", "utility_sha256", UTILITY),
            ("legacy_intake_path", "legacy_intake_sha256", LEGACY)):
        need(plan[hash_key] == wanted and sha(regular(c["source_repo"], plan[path_key])) == wanted,
             "Original intake control mismatch")
    artifact = plan["transport_artifact"]
    for key, value in (("bytes", RESULT_ZIP["bytes"]), ("sha256", RESULT_ZIP["sha256"]),
            ("source_commit", SOURCE), ("source_tree", SOURCE_TREE), ("source_plan_sha256", SOURCE_PLAN_SHA),
            ("baseline_pair_count", 615), ("baseline_source_plan_sha256", PARENT["source_plan_sha256"]),
            ("baseline_intake_receipt_sha256", PARENT["intake_receipt_sha256"]),
            ("baseline_modules_sha256", PARENT["modules_sha256"]), ("baseline_intake_prefix", None),
            ("execution_sha256", MASTER), ("gate_manifest_sha256", GATE_MANIFEST),
            ("native_context_sha256", NATIVE_CONTEXT), ("accepted_pair_count", 616),
            ("master_status", "passed"), ("execution_mode", "native")):
        need(artifact[key] == value, "Original result transport mismatch: " + key)
    need(len(artifact["accepted_target_order"]) == len(set(artifact["accepted_target_order"])) == 1,
         "Original complete prefix cardinality mismatch")
    proof = read_json(c["source_repo"] / SOURCE_PLAN_PATH)
    need(artifact["accepted_target_order"] == proof["target_order"], "Original passed prefix changed")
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
    spec = importlib.util.spec_from_file_location("unchanged_original_ded888", helper_path)
    helper = importlib.util.module_from_spec(spec)
    cwd = Path.cwd()
    write_json(c["evidence"] / "ORIGINAL_RECOVERED_STARTED.json",
        {"controller_sha256": RESULT_INTAKE, "input": str(accepted), "context": c["context"],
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
        need(len(recovered["modules"]) == 616 and
             sha(recovered["receipt_path"]) == ACCEPTED["intake_receipt_sha256"],
             "Original ded888 existing616 validation mismatch")
        need(accepted_metadata(c) == actual, "Original616 metadata changed during validation")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": RESULT_INTAKE, "accepted_input": actual,
             "input": str(accepted), "context": c["context"], "proof_actions": 0,
             "original_intake_main_invocations": 0, "original_receipts_rewritten": False})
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
    intake_plan(c)
    command(c, "restore616", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "616",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted616")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted616/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == PARTITION_TRANSPORT,
         "Original exact616 delta restore failed")
    original_recovered(c, c["root"] / "accepted616/intake")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", dict(ACCEPTED))
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ORIGINAL616_RESTORED", "accepted_input": ACCEPTED,
            "original_ded888_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# No result_archive, intake main, result packer or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-ten-row-interior-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 16 and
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
    root = c["root"] / "accepted616/intake"
    keys = {"source_pins.json": "source_plan_sha256",
            "intake_receipt.json": "intake_receipt_sha256", "modules.json": "modules_sha256"}
    for item in STAGING["actual_metadata"]:
        need(item["filename"] in keys and item["sha256"] == ACCEPTED[keys[item["filename"]]],
             "Actual metadata descriptor differs")
        pinned(root, {"path": item["filename"], "sha256": item["sha256"], "bytes": item["bytes"]})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 616,
         "Original actual616 metadata differs")
    need(receipt["accepted_target_count"] == 1 and receipt["reused_existing_pair_count"] == 615 and
         receipt["parent_master_status"] == "passed" and
         receipt["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Original complete passed LocalColumns result changed")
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
         sorted(expected, key=lambda item: item["path"]), "Exact sixteen-input copy readback differs")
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
    need(accepted_metadata(c) == ACCEPTED, "Actual616 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE,
         "New source plan remains unbound or has a different parent")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "primitive_three_staging"}
    need(all(old.get(k) == new.get(k) for k in set(old) | set(new) if k not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed TenRowInterior source and one endpoint are allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == RESULT_INTAKE and
         new["intake_path"] == RESULT_INTAKE_PATH and new["utility_sha256"] == UTILITY and
         new["required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258},
         "Original gate, corrected-parent intake or required result pairing changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 616, "intake_source_sha256": RESULT_INTAKE,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual616 validation authority differs")
    extra = [{"path": item["path"], "sha256": item["sha256"], "bytes": item["bytes"]}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    need(new["evidence"] == old["evidence"] + extra, "Original evidence was removed or rebound")
    stage = new["primitive_three_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 100 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         stage["endpoint_counts"] == [1], "Current dependency binding differs")
    specification = read_json(regular(bundle, "specification/PRIMITIVE_TARGET_DESCRIPTOR.json"))
    need(specification["schema"] == "e8-ten-row-interior-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCE_AND_INDEPENDENT_MATHEMATICAL_REVIEWS_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 1 and
         specification["scope"]["endpoint_counts"] == [1] and
         specification["scope"]["printed_endpoints"] == 1 and
         specification["scope"]["same_cohort_imports"] == STAGING["same_cohort_imports"] == [] and
         specification["scope"]["required_project_dependency_count"] == 100 and
         specification["scope"]["required_project_dependency_names"] ==
         STAGING["required_project_dependency_names"] and
         specification["scope"]["LocalColumns_imported"] is True and
         specification["scope"]["EvenCharge_imported"] is False and
         specification["scope"]["pending_imports"] == [],
         "Closed TenRowInterior source descriptor changed")
    need(specification["mathematical_reviews"] == STAGING["mathematical_reviews"] and
         len(STAGING["mathematical_reviews"]) == 1, "Exact mathematical review scope differs")
    need(stage["original_source_packet"] == specification["original_source_packet"] ==
         STAGING["original_source_packet"] and
         stage["source_dependency_packet"] == specification["source_dependency_packet"] ==
         STAGING["source_dependency_packet"], "TenRowInterior source/API packet bindings differ")
    for item in STAGING["mathematical_reviews"]:
        report = read_json(pinned(bundle, {key: item[key] for key in ("path", "sha256", "bytes")}))
        need(item["module"] == TARGET_ORDER[0] and item["reviewer"] == "root" and
             report == INDEPENDENT_SOURCE_REVIEW and
             report["schema"] == item["schema"] and report["status"] == item["status"],
             "Genuine complete root TenRowInterior source/API review differs")
    packet = read_json(pinned(bundle, {key: STAGING["original_source_packet"][key]
                                      for key in ("path", "sha256", "bytes")}))
    source_pin = {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")}
    need(packet["schema"] == "E8_TEN_ROW_INTERIOR_COUNTERCONTROL_SOURCE_PACKET_V1" and
         packet["module"] == TARGET_ORDER[0] and packet["target_count"] == 1 and
         packet["endpoint_count"] == 1 and packet["endpoints"] == TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         packet["recursive_import_count"] == 100 and packet["source"] == source_pin and
         packet["direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         packet["actual_context"]["publication"] == "b9539404939e4a7a27ee16baf3eb34fae0b2bd60" and
         packet["actual_context"]["source_commit"] == SOURCE and
         packet["actual_context"]["source_tree"] == SOURCE_TREE and
         packet["actual_context"]["module_map"]["git_blob"] == "91ab69d07929147801518e10c2574cbb02811c93" and
         packet["actual_context"]["module_map"]["sha256"] == ACCEPTED["modules_sha256"] and
         packet["actual_context"]["whole_module_count"] == 616 and
         packet["pending_project_imports"] == [] and packet["mixed_input_required"] is False and
         packet["physical_scope"]["cap_width"] == 19 and
         packet["physical_scope"]["complete_width"] == 27 and
         packet["physical_scope"]["source_phases"] == [1,2,3,4,5,6,7,8,9] and
         packet["physical_scope"]["rows"] == [1,2,3,4,5,6,7,8,9,10] and
         packet["no_original_Actions_or_archive_or_object_reads"] is True and
         packet["no_runtime_or_census_or_ref_action"] is True and
         packet["new_source_freeze"] is None and packet["new_object"] is None and
         packet["new_native_acceptance"] is None,
         "Original TenRowInterior source packet or claim boundary differs")
    binding = read_json(regular(bundle, "actual_binding/ACTUAL_PRIMITIVE_LOCAL616_BINDING.json"))
    need(binding["schema"] == "e8-ten-row-interior-actual-local616-source-binding-v1" and
         binding["status"] == "ACTUAL_LOCAL616_BOUND_TEN_ROW_INTERIOR_UNCOMPILED" and
         binding["accepted_input"] == ACCEPTED and binding["target_order"] == TARGET_ORDER and
         binding["source_universe"]["commit"] == SOURCE and
         binding["source_universe"]["tree"] == SOURCE_TREE and
         binding["accepted_external_dependency_names"] == STAGING["required_project_dependency_names"] and
         binding["accepted_external_dependency_count"] == 100 and
         binding["same_cohort_imports"] == [] and
         binding["LocalColumns_is_cached_ancestry_not_target_import"] is False and
         binding["LocalColumns_is_exact_accepted_direct_import_of_TenRowInterior"] is True,
         "Actual preserved Local616 source binding differs")
    for name, original in zip(TARGET_ORDER, specification["targets"]):
        target = TARGET_BINDINGS[name]
        need(all(original[key] == target[key] for key in
                 ("module", "path", "sha256", "bytes", "imports", "endpoints", "options",
                  "classification", "definition_only")), "Fixed mathematical source descriptor differs")
        need(original["new_mathematical_credit"] is False and original["acceptance_claimed"] is False and
             target["new_mathematical_credit"] is True,
             "Historical source-only status or future proof-target classification changed")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and
             source_path.stat().st_size == target["bytes"], "Original mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"], "Source imports differ")
        need(re.findall(r"^set_option .+$", text, re.M) == target["options"], "Source options differ")
        need(re.findall(r"^namespace (\S+)$", text, re.M) == [name.removeprefix("P196.")],
             "Expected one module namespace")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]),
             "Original one theorem header differ")
    accepted = read_json(regular(c["root"], "accepted616/intake/modules.json"))
    need(len(accepted) == 616 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    parent = accepted[STAGING["accepted_parent_module"]]
    need(parent == binding["accepted_parent_record"], "Full cached LocalColumns record changed")
    need(parent["source_sha256"] == STAGING["accepted_parent_source_sha256"] and
         parent["object_sha256"] == STAGING["accepted_parent_object_sha256"] and
         parent["imports"] == ["P196.NeutralNineCap.EightBulkPrefixReturn"],
         "Actual616 corrected LocalColumns pair differs")
    old_parent = old["modules"][STAGING["accepted_parent_module"]]
    pinned(c["source_repo"], {key: old_parent[key] for key in ("path", "sha256", "bytes")})
    need(old_parent["sha256"] == parent["source_sha256"], "Original source universe has different LocalColumns")
    original99 = read_json(regular(bundle, "dependencies/ORIGINAL99_BINDINGS.json"))
    need(original99["project_dependency_pairs"] == len(original99["records"]) == 99,
         "Original99 dependency metadata scope changed")
    names = set()
    for original in original99["records"]:
        name = original["module"]
        need(name not in names and name in accepted, "Duplicate or missing original dependency")
        names.add(name)
        need(accepted[name] == {key: value for key, value in original.items() if key != "module"},
             "Inherited original dependency record changed: " + name)
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual616")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    per_source = {}
    for name in TARGET_ORDER:
        local_seen = set()
        def local_visit(child):
            need(child not in TARGET_BINDINGS and child in accepted,
                 "Primitive imports must be existing accepted project modules")
            if child in local_seen:
                return
            local_seen.add(child)
            for dependency in accepted[child]["imports"]:
                if dependency.startswith("P196."):
                    local_visit(dependency)
        for child in TARGET_BINDINGS[name]["imports"]:
            need(child.startswith("P196.") and child not in TARGET_BINDINGS,
                 "No standard or same-cohort direct import is allowed")
            local_visit(child)
            visit(child)
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source original project dependency closure differs")
        per_source[name] = len(local_seen)
    need(STAGING["same_cohort_imports"] == [] and
         per_source == STAGING["per_source_project_dependency_counts"] and
         STAGING["accepted_parent_module"] in seen and
         seen == names | {STAGING["accepted_parent_module"]} and
         sorted(seen) == STAGING["required_project_dependency_names"] and len(seen) == 100,
         "Exact original99 plus accepted LocalColumns import closure differs")
    complete100 = read_json(pinned(bundle, {**STAGING["complete100_binding"],
        "path": STAGING["complete100_binding"]["path"].removeprefix("bundle/")}))
    need(complete100["schema"] == "e8-canonical-moving-stencil-exact-dependencies-v1" and
         complete100["modules"] == {name: accepted[name] for name in sorted(seen)} and
         set(complete100["topological_order"]) == seen and
         len(complete100["topological_order"]) == 100 and
         stage["all100_required_imports_must_equal_actual_restored_map"] is True,
         "Exact complete100 source/object/import/provenance records differ")
    direct_dependencies = read_json(pinned(bundle, {key: STAGING["source_dependency_packet"][key]
                                                    for key in ("path", "sha256", "bytes")}))
    need(direct_dependencies["schema"] == "E8_TEN_ROW_INTERIOR_COUNTERCONTROL_DEPENDENCIES_V1" and
         direct_dependencies["direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         direct_dependencies["project_recursive_count"] == 100 and
         direct_dependencies["actual_context"]["whole_module_count"] == 616 and
         direct_dependencies["actual_context"]["module_map"]["sha256"] == ACCEPTED["modules_sha256"] and
         direct_dependencies["complete_required_records"] ==
         {name: accepted[name] for name in sorted(seen)} and
         direct_dependencies["pending_project_imports"] == [] and
         direct_dependencies["mixed_context_required"] is False and
         direct_dependencies["original_object_or_archive_bodies_read"] is False and
         direct_dependencies["new_compilation"] is None,
         "Original TenRowInterior complete dependency records or acceptance boundary differs")
    for item in list(old["modules"].values()) + old["evidence"] + old["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    for path, key in ((new["runner_path"], "runner_sha256"), (new["intake_path"], "intake_sha256"),
                      (new["utility_path"], "utility_sha256")):
        need(sha(regular(c["source_repo"], path)) == new[key], "Original control bytes changed")
    pinned(c["source_repo"], new["required_result_intake"])
    return {name: accepted[name] for name in sorted(seen)}

def prepare(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ORIGINAL616_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual616 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, plan = build_actual_specification(c)
    dependencies = validate_primitive_plan(c, bundle, plan)
    prepared = [(TARGET_BINDINGS[name]["path"],
                 regular(bundle, "source/" + name.replace(".", "/") + ".lean")) for name in TARGET_ORDER]
    prepared.append((NEW_PLAN, regular(bundle, "proof_plan.json")))
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted616/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 19, "Exact fresh write scope differs")
    writes = []
    for path, source in prepared:
        binding = copy_file(source, c["source_repo"] / relative(path))
        writes.append({"path": path, **binding, "replaced_original_sha256": None})
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-ten-row-interior-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED, "initial_git_status": [],
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 1, "selected_endpoint_count": 1,
        "accepted_dependency_count": len(dependencies),
        "accepted_dependency_bindings": dependencies, "all_accepted_source_files_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invoked": False, "checker_invoked": False,
        "intake_main_invoked": False, "predicate_evaluated": False, "catalog_invoked": False,
        "git_mutation": False, "source_commit_or_context_created": False,
        "new_acceptance_claimed": False})
    checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original616 metadata changed while staging")
    return {"status": "TEN_ROW_INTERIOR_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 1, "printed_endpoints": 1, "required_project_dependencies": 100,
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
    need(record["schema"] == "e8-ten-row-interior-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed TenRowInterior scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and record["initial_git_status"] == [] and
         record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 1 and
         record["accepted_dependency_count"] == 100, "Source preservation or scope differs")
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
    expected_writes = [{key: TARGET_BINDINGS[name][key] for key in ("path", "sha256", "bytes")}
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
    prior = prior_phase(c, "prepare", "TEN_ROW_INTERIOR_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original616 changed before source freeze")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "primitive_three_source_pins.json")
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
        "Preserve reviewed TenRowInterior source over unchanged LocalColumns616 ancestry"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "primitive_three_source.bundle"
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
    need(accepted_metadata(c) == ACCEPTED, "Original616 metadata changed during local freeze")
    result = {"schema": "e8-ten-row-interior-source-freeze-receipt-v1",
        "status": "TEN_ROW_INTERIOR_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "primitive_three_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 1, "printed_endpoints": 1, "literal_modules": 0, "proof_modules": 1,
        "required_project_dependencies": 100, "accepted_parent_module": STAGING["accepted_parent_module"],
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
        rec.update(status="FAILED_FOUR_SOURCE_PREPARATION_PRESERVED", error_type=type(error).__name__,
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




