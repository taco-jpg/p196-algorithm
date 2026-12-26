#!/usr/bin/env python3
"""Restore original646 and freeze only sixteen32 children plus four next unattempted128 facades.
Universal D2Inverse and sourceCheck4 remain exact. No compiler/checker, census, accepted-proof replay or intake main.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-d4-next028736-split32-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-d4-next028736-split32-source-prepare01.yml"
SCHEMA = "e8-d4-next028736-split32-hosted-source-prepare-plan-v1"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
BASE_TREE = "920207a90fd9c0209ec66ab9059bd149e27a532f"
SOURCE = "94c171247ad921718389433438b1e8d10f993a5f"
SOURCE_TREE = "915f6129e74da27f9158ec5e6deac146a1f44fb6"
SOURCE_PLAN_PATH = "research/ci/e8_prefix_certificate_recovery/tree4_core01_source_pins.json"
SOURCE_PLAN_SHA = "21b4b8b75785e14965a6df0bd105f3ef77681fad43e371193e2a0e09125d1395"
SOURCE_PLAN_BYTES = 310906
BUNDLE_SHA = "ecf7a5634f4c28a8b5ed81f0b8ee7275955dd09faffe4e9eaad99a6b92341e9b"
BUNDLE_BYTES = 4911203
B00 = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
LEGACY = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
PARTITION_TRANSPORT = "b87588c8dc9da1d56bc6bc8ad24331c9c8f3a3b2cd6b5620aa7fdd8c68679458"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad"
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
    "pairs": 638,
    "source_plan_sha256": "88dda873ab77c02ea16e1a67bdccf552210dcabfd867cf64d40a48e7580f285a",
    "intake_receipt_sha256": "cdaa37a01ec670811f826312b3decd9f1710002e63d65d60daa6f63b3e9bff5a",
    "modules_sha256": "d114d6718a26f0d21a01bc65ffdf2221226f0d907f479b39ae5a9724052f1005"
}
BASE_ZIP = {
    "bytes": 50903004,
    "sha256": "d7b9d4bc37f4917f48678908d5a54c1b7ddf1013b959c2c9facee05b93e2c5b3"
}
DELTA_ZIP = {
    "bytes": 106447120,
    "sha256": "a5005f19399cdf8c2793069386c0f501ac15450b300aa4eda3a01e560955a995"
}
RESULT_ZIP = {
    "bytes": 26924447,
    "sha256": "226b5196ec9d395e168f41173ec671011d266f3c1f7e789451e87bdace5c9462"
}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "d9c01a64f6b019225119cce3583eef51518ead785c565dd236a3f0e055ae664c"
MASTER = "f8f8647283deecc51c9c13fa130703529c0aca29d4b7ddb3070a70315df81974"
GATE_MANIFEST = "f7495b6c6163884c614afcd1b8a50f27ee4494dd13a0802b95d42ac96661478e"
NATIVE_CONTEXT = "8aa3bb3e15e25dcd4de567bc1310a6c8b4609d45fb4fe67cf4ad13799ac96d7b"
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
        "path": "research/checkpoints/e8-d4-first4-actual646-source-staging-v1/source/reassemble_intake646_original_member.py",
        "sha256": "9df5880b22206227db16b52ea376cfa38e149a9a2787e7359176b99310a0d163",
        "bytes": 6074
    },
    "delta_content": {
        "path": "research/checkpoints/e8-d4-first4-actual646-source-staging-v1/source/intake_delta_content_transport_partitioned_v1.py",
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
            "bytes": 106447120,
            "sha256": "a5005f19399cdf8c2793069386c0f501ac15450b300aa4eda3a01e560955a995"
        },
        "manifest_sha256": "d9c01a64f6b019225119cce3583eef51518ead785c565dd236a3f0e055ae664c",
        "parts_manifest": {
            "path": "reports/research/EightCorePrefixIntake/51770437200/original_member_parts/17843115661/packed/intake_delta_content.zip/PARTS.json",
            "sha256": "0ec7fcb6d4cfc386740c98258c12efd58aeba31179ad380bea6b8d10d90c820b",
            "bytes": 11151
        },
        "logical_archive_path": "reports/research/EightCorePrefixIntake/51770437200/original_output/packed/intake_delta_content.zip"
    }
}
SOURCE_BINDING = {
    "base_commit": "d788998ed6ac44d7ec5c3549ab48990e47ec417d",
    "base_tree": "920207a90fd9c0209ec66ab9059bd149e27a532f",
    "commit": "94c171247ad921718389433438b1e8d10f993a5f",
    "tree": "915f6129e74da27f9158ec5e6deac146a1f44fb6",
    "bundle": {
        "path": "reports/research/EightTree4CoreSource/51756964341/original_output/freeze/tree4_core_source.bundle",
        "sha256": "ecf7a5634f4c28a8b5ed81f0b8ee7275955dd09faffe4e9eaad99a6b92341e9b",
        "bytes": 4911203
    },
    "proof_plan_path": "research/ci/e8_prefix_certificate_recovery/tree4_core01_source_pins.json",
    "proof_plan_sha256": "21b4b8b75785e14965a6df0bd105f3ef77681fad43e371193e2a0e09125d1395",
    "proof_plan_bytes": 310906
}
ORIGINAL_INTAKE = {
    "plan": {
        "path": "research/checkpoints/e8-d4-first4-actual646-source-staging-v1/references/actual646_source_pins.json",
        "sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad",
        "bytes": 6606
    },
    "controller_sha256": "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
}
C11 = "research/ci/e8_d4_next028736_split32_source_prepare01_v1"
ACCEPTED = {
    "intake_receipt_sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
    "modules_sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
    "pairs": 646,
    "source_plan_sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_d4_next028736_split32_source_prepare01_v1/STATIC_FILES.json",
    "sha256": "33a0585e916b2497410a249da45e0c411d065907b71dc1407e1f442b20a9679f",
    "bytes": 17493
}
INPUT_CHECKPOINT = "research/checkpoints/e8-d4-next028736-split32-source-prepare01"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-d4-next028736-split32-source-prepare01",
    "static_inputs": {
        "path": "research/ci/e8_d4_next028736_split32_source_prepare01_v1/STATIC_FILES.json",
        "sha256": "33a0585e916b2497410a249da45e0c411d065907b71dc1407e1f442b20a9679f",
        "bytes": 17493
    },
    "source_branch": "e8-native-source/e8-d4-next028736-split32-01",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/next028736_split32_01_source_pins.json",
    "source_modules": {
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
            "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28736,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28736,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28736 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
            "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28768,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28768,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28768 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
            "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28800,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28800,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28800 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
            "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28832,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28832,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28832 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
            "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
            "bytes": 1991,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28736,
                "count": 128,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28736 128"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
            "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28864,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28864,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28864 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
            "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28896,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28896,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28896 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
            "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28928,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28928,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28928 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
            "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28960,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28960,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28960 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
            "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
            "bytes": 1991,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28864,
                "count": 128,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28864 128"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
            "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28992,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 28992,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28992 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
            "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29024,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29024,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29024 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
            "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29056,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29056,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29056 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
            "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29088,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29088,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29088 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
            "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
            "bytes": 1991,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 28992,
                "count": 128,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28992 128"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
            "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29120,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29120,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29120 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
            "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29152,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29152,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29152 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
            "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29184,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29184,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29184 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
            "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
            "bytes": 1180,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29216,
                "count": 32,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [
                {
                    "start": 29216,
                    "count": 32
                }
            ],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29216 32"
        },
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128": {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
            "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
            "bytes": 1991,
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032"
            ],
            "endpoints": [
                "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128.valid"
            ],
            "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
            "definition_only": False,
            "new_mathematical_credit": True,
            "options": [
                "set_option autoImplicit false",
                "set_option Elab.async false",
                "set_option maxHeartbeats 12000000",
                "set_option maxRecDepth 1000"
            ],
            "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
            "range": {
                "kind": "source",
                "depth": 4,
                "start": 29120,
                "count": 128,
                "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
            },
            "private_intervals": [],
            "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
            "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29120 128"
        }
    },
    "source_files": [
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "03e541107acf3c5de5ebf4ab0a59d2928b995f66",
            "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28736,
                "count": 32,
                "end_exclusive": 28768
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "53276d05c86ecfad432ac57c294d4405529e54c1",
            "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28768,
                "count": 32,
                "end_exclusive": 28800
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "f6dad10d73ffb9dfc4538b196f1d388dd5be40d9",
            "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28800,
                "count": 32,
                "end_exclusive": 28832
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "e919c438eb9ce67d5a05ae1737d527826dfa341c",
            "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28832,
                "count": 32,
                "end_exclusive": 28864
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
            "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
            "git_blob": "a85c134cd72ee0af9bc68b766380ac6a5f541a0d",
            "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
            "bytes": 1991,
            "mode": "100644",
            "range": {
                "start": 28736,
                "count": 128,
                "end_exclusive": 28864
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032"
            ],
            "private_decisions": 0,
            "typed_joins": 3,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "0450a2066c42ee8ab21674d113a8f3659eede3a3",
            "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28864,
                "count": 32,
                "end_exclusive": 28896
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "bf1dcaf8deaf260d5ec5f3f1facb62681a4e1cb3",
            "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28896,
                "count": 32,
                "end_exclusive": 28928
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "d80eeb713f87bd6e5fc56c563865ae252492712e",
            "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28928,
                "count": 32,
                "end_exclusive": 28960
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "1fcf18eba67e7627f74cc78a22a5e4ef98ee7378",
            "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28960,
                "count": 32,
                "end_exclusive": 28992
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
            "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
            "git_blob": "43b62470017dbff8aecc3f07644146413c38c8b1",
            "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
            "bytes": 1991,
            "mode": "100644",
            "range": {
                "start": 28864,
                "count": 128,
                "end_exclusive": 28992
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032"
            ],
            "private_decisions": 0,
            "typed_joins": 3,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "c80335ddfd1ba43e47fcb3a7944744ea52eb47ef",
            "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 28992,
                "count": 32,
                "end_exclusive": 29024
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "2af622232a2ec31faa326551bf4596e1554cacdc",
            "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29024,
                "count": 32,
                "end_exclusive": 29056
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "ee82e7f8ba8187f99c9efb9162f646926c6c7577",
            "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29056,
                "count": 32,
                "end_exclusive": 29088
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "907df711891b130c98788b61da93ecc94354d93f",
            "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29088,
                "count": 32,
                "end_exclusive": 29120
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
            "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
            "git_blob": "332cdd785b12942f503cf576fe136e491bfa2fd7",
            "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
            "bytes": 1991,
            "mode": "100644",
            "range": {
                "start": 28992,
                "count": 128,
                "end_exclusive": 29120
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032"
            ],
            "private_decisions": 0,
            "typed_joins": 3,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "494efdadd95aae95b385766ae1dd0ee0b4f68da1",
            "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29120,
                "count": 32,
                "end_exclusive": 29152
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "56a8c96c260c0271c15f632232a94abbdb7d905a",
            "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29152,
                "count": 32,
                "end_exclusive": 29184
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "d454748a238bdc409374d131510a541e1814da4a",
            "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29184,
                "count": 32,
                "end_exclusive": 29216
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
            "role": "NEW32_CHILD_UNCOMPILED",
            "git_blob": "71baa2037834d353c322bb5328f196e0b4451c63",
            "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
            "bytes": 1180,
            "mode": "100644",
            "range": {
                "start": 29216,
                "count": 32,
                "end_exclusive": 29248
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
            ],
            "private_decisions": 1,
            "typed_joins": 0,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
            "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
            "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
            "git_blob": "4c720e78553b43eae4eb7ac467a24a9a7e10d510",
            "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
            "bytes": 1991,
            "mode": "100644",
            "range": {
                "start": 29120,
                "count": 128,
                "end_exclusive": 29248
            },
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128.valid",
            "imports": [
                "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
                "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032"
            ],
            "private_decisions": 0,
            "typed_joins": 3,
            "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        }
    ],
    "target_order": [
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
        "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
    ],
    "proof_plan": {
        "path": "research/checkpoints/e8-d4-next028736-split32-source-prepare01/bundle/proof_plan.json",
        "sha256": "c422e7680dc52fb52ba2738f440eed7f6e66c4cb5f6b3a9e7acd4ad019ab2c48",
        "bytes": 396445
    },
    "evidence_copies": [
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028736Count000032.lean",
            "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028768Count000032.lean",
            "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028800Count000032.lean",
            "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028832Count000032.lean",
            "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split128V1__Source028736Count000128.lean",
            "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
            "bytes": 1991
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028864Count000032.lean",
            "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028896Count000032.lean",
            "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028928Count000032.lean",
            "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028960Count000032.lean",
            "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split128V1__Source028864Count000128.lean",
            "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
            "bytes": 1991
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source028992Count000032.lean",
            "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029024Count000032.lean",
            "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029056Count000032.lean",
            "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029088Count000032.lean",
            "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split128V1__Source028992Count000128.lean",
            "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
            "bytes": 1991
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029120Count000032.lean",
            "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029152Count000032.lean",
            "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029184Count000032.lean",
            "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split32V1__Source029216Count000032.lean",
            "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthChainProduction__Depth4__Split128V1__Source029120Count000128.lean",
            "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
            "bytes": 1991
        },
        {
            "bundle_path": "original_source_packet/history/original_unstarted/Source028736Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__original_unstarted__Source028736Count000128.lean",
            "sha256": "fc04a82bfff324641bcae34545c7c7d173fc63ee0c7dd416093a19949140d6ee",
            "bytes": 1191
        },
        {
            "bundle_path": "original_source_packet/history/original_unstarted/Source028864Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__original_unstarted__Source028864Count000128.lean",
            "sha256": "b241135c54ea4399182202977748c5af07f082a0115dc3cde45ed35717093f32",
            "bytes": 1191
        },
        {
            "bundle_path": "original_source_packet/history/original_unstarted/Source028992Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__original_unstarted__Source028992Count000128.lean",
            "sha256": "b3fa05b129da9b5cebb17b1931f692131fab7bab0c9a7876021afba43b4b7916",
            "bytes": 1191
        },
        {
            "bundle_path": "original_source_packet/history/original_unstarted/Source029120Count000128.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__original_unstarted__Source029120Count000128.lean",
            "sha256": "88255079be8057c6228c7aa12c1d89c6ec42a6baa893326bdfecbdd4921601d4",
            "bytes": 1191
        },
        {
            "bundle_path": "original_source_packet/history/accepted32_child_template.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__accepted32_child_template.lean",
            "sha256": "061563b9e582bd0fc295749b35c30df5bfd32461f2b9ca0d9b6319b4ea543301",
            "bytes": 1180
        },
        {
            "bundle_path": "original_source_packet/history/accepted128_facade_template.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__accepted128_facade_template.lean",
            "sha256": "acd625aa7a95ee0eda7db584285b1913802f6b00afdb1a22892c8c0d5e13da18",
            "bytes": 1991
        },
        {
            "bundle_path": "original_source_packet/history/ACCEPTED_PREVIOUS20_ROOT.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__ACCEPTED_PREVIOUS20_ROOT.json",
            "sha256": "65a98e960c333d07341bca688bccac0819cf0c219bafc8e9ad1fc7e0abf55b07",
            "bytes": 39013
        },
        {
            "bundle_path": "original_source_packet/history/ACCEPTED_PREVIOUS20_SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__ACCEPTED_PREVIOUS20_SOURCE_PACKET.json",
            "sha256": "1aaea24de264ffb63824355d3780d4482f463ddc7bf638b23be0020af82f86b9",
            "bytes": 48637
        },
        {
            "bundle_path": "original_source_packet/history/ORIGINAL_PRESERVATION257.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__ORIGINAL_PRESERVATION257.json",
            "sha256": "4dfe1960b089e9f6ce09e889e050f55434310e39dc90b8e1f9d00158fe8b7fbe",
            "bytes": 594151
        },
        {
            "bundle_path": "original_source_packet/history/ORIGINAL_COLLECTION_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__ORIGINAL_COLLECTION_PACKET.json",
            "sha256": "5fee4eaad6d859473a2ee9d8d208c162d25258d15b604a3d7bfdb480a38cbe4e",
            "bytes": 7570
        },
        {
            "bundle_path": "original_source_packet/history/ORIGINAL288_COMPLETE_SOURCES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__history__ORIGINAL288_COMPLETE_SOURCES.json",
            "sha256": "a95fbbd80f465f37f61b6ce96c055062f85db0011a9bd7f4c88565e77be3a068",
            "bytes": 807420
        },
        {
            "bundle_path": "original_source_packet/references/previous_API_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__references__previous_API_BINDINGS.json",
            "sha256": "c4f176eafeb77306050819edfe0d8eb56e703c5414d6f868e31d57f67bf5a12a",
            "bytes": 24152
        },
        {
            "bundle_path": "original_source_packet/references/original_API_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__references__original_API_BINDINGS.json",
            "sha256": "21cefaf06ec3fc68d0825c1696c674ad712860622108bff79d748ddd47ef516a",
            "bytes": 23181
        },
        {
            "bundle_path": "original_source_packet/references/accepted_PackedRankData.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__references__accepted_PackedRankData.lean",
            "sha256": "90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9",
            "bytes": 3088
        },
        {
            "bundle_path": "original_source_packet/DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__DEPENDENCIES.json",
            "sha256": "2422770bc785b38eaee8b038ba3cad59fe0cc167f73320708f65d2c2c0f8e2bf",
            "bytes": 539100
        },
        {
            "bundle_path": "original_source_packet/SOURCE_INVENTORY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__SOURCE_INVENTORY.json",
            "sha256": "71b8ee34624f85ecf4c09e77985ed0741265f52a22f7984305eaa32216ad196b",
            "bytes": 30912
        },
        {
            "bundle_path": "original_source_packet/FULL_SOURCE_COLLECTION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__FULL_SOURCE_COLLECTION.json",
            "sha256": "aae1d094432c354593bffce842a2a15c432a58f544ddffbf39485a408fc8f9d9",
            "bytes": 52931
        },
        {
            "bundle_path": "original_source_packet/EXACT_SOURCE_INVERSES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__EXACT_SOURCE_INVERSES.json",
            "sha256": "809edd85a2f52f18faebd58a41a97700cca1c72b1711fb84249321251541d0b1",
            "bytes": 91458
        },
        {
            "bundle_path": "original_source_packet/COVERAGE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__COVERAGE.json",
            "sha256": "82acbfb2c937fb8262889142118a2647432e183e6f179e638f8c1b25cb8a5380",
            "bytes": 9171
        },
        {
            "bundle_path": "original_source_packet/ORIGINAL_PRESERVATION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__ORIGINAL_PRESERVATION.json",
            "sha256": "76b3c795ad86c3b9c22215765ce4c1345cb113d8ffcdff49a523f42e9066cce6",
            "bytes": 576474
        },
        {
            "bundle_path": "original_source_packet/API_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__API_BINDINGS.json",
            "sha256": "bc2d9e161b2daaa4c944d8dac846effb20fd11a25050606a3929a80deb445b8e",
            "bytes": 35827
        },
        {
            "bundle_path": "original_source_packet/TIMING_SCOPE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__TIMING_SCOPE.json",
            "sha256": "869875a50e89c81dba5edd40ba971136f976a6ebf7d74071e557c6371c98a7f2",
            "bytes": 1750
        },
        {
            "bundle_path": "original_source_packet/OWNERSHIP.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__OWNERSHIP.json",
            "sha256": "b3079c45419b30abe46fda52ad8371dd4701fed21b74706ccf496d94e38a69cb",
            "bytes": 15961
        },
        {
            "bundle_path": "original_source_packet/CONTRACT.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__CONTRACT.json",
            "sha256": "46f11057d2255c383652e146b78bce3bc5ba9498bddd33593263a365d75fa9ef",
            "bytes": 29498
        },
        {
            "bundle_path": "original_source_packet/STATIC_SOURCE_CHECKS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__STATIC_SOURCE_CHECKS.json",
            "sha256": "fb1d112c1b5fcaae6c1b93de99191c1aa0d695c85e7cab44d78bf4a6da8a6d42",
            "bytes": 293165
        },
        {
            "bundle_path": "original_source_packet/README.md",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__README.md",
            "sha256": "8f7e0543005b7a2169c5c9295266b103e9717c372cfb1c6434bf251b72c350c6",
            "bytes": 1779
        },
        {
            "bundle_path": "original_source_packet/review/SOURCE_DERIVATION_TEXT.js",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__review__SOURCE_DERIVATION_TEXT.js",
            "sha256": "77079b747b0249f08fc5c493f9b86a75e2c552d4d5e54d6fd1a85f57c59db89f",
            "bytes": 4962
        },
        {
            "bundle_path": "original_source_packet/review/STATIC_TEXT_CHECKS.js",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__review__STATIC_TEXT_CHECKS.js",
            "sha256": "09bafe3b46227b05720fc8d1554c7b86811119d40cf42a53ca19143fc79a09a0",
            "bytes": 9673
        },
        {
            "bundle_path": "original_source_packet/SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__SOURCE_PACKET.json",
            "sha256": "4554eafa901752daac9cb5193839e7cb43680b48284e8614a8c6ba0b77d38433",
            "bytes": 50735
        },
        {
            "bundle_path": "original_source_packet/AUTHOR_READBACK.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/original_source_packet__AUTHOR_READBACK.json",
            "sha256": "bfc8a3dcecc9426ac5ba2f1efbe0d678b7227f487daa6d030b77f1d03b376dc2",
            "bytes": 97059
        },
        {
            "bundle_path": "reviews/source_review.spatial_cap_search.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/reviews__source_review.spatial_cap_search.json",
            "sha256": "9ac5b6b0f5705de1af3342631c511ca5705ac26b8c460e1c46e4ccbef13c4306",
            "bytes": 35411
        },
        {
            "bundle_path": "reviews/static_checks.spatial_cap_search.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/reviews__static_checks.spatial_cap_search.json",
            "sha256": "2508f73416204453f62029fa8dbb35803d3bdc0160b6c0ee5ad4e1b69da19239",
            "bytes": 421690
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/actual_accepted_input_source_pins.json",
            "sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad",
            "bytes": 6606
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/actual_accepted_input_receipt.json",
            "sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
            "bytes": 556394
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/actual_accepted_input_modules.json",
            "sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
            "bytes": 1925556
        }
    ],
    "required_project_dependency_count": 203,
    "required_project_dependency_names": [
        "P196.Agent2SaturatedProfile.ExteriorCharge",
        "P196.CertifiedKeptRank",
        "P196.DeletionRank",
        "P196.Drafts.Agent120NeutralBandCalibration.A120Base",
        "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
        "P196.Drafts.Agent120NeutralBandCalibration.A120Template",
        "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
        "P196.FinitePrefixSuccessors",
        "P196.FiniteRankCertificate",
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
        "P196.NeutralNineCap.DepthTwoProduction.Retained000000Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000064Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000128Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000192Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000256Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000320Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000384Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000448Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000512Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000576Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000640Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000704Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000768Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000832Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000896Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained000960Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001024Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001088Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001152Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001216Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001280Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001344Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001408Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001472Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001536Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001600Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001664Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001728Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001792Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001856Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001920Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained001984Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002048Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002112Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002176Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002240Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002304Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002368Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002432Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002496Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002560Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002624Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002688Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002752Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002816Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002880Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained002944Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003008Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003072Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003136Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003200Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003264Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003328Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003392Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003456Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003520Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003584Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003648Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003712Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003776Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003840Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003904Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained003968Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained004032Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Retained004096Count000060",
        "P196.NeutralNineCap.EightBulkBaseDomain",
        "P196.NeutralNineCap.EightBulkBaseDomainCache",
        "P196.NeutralNineCap.EightBulkBaseRawCache",
        "P196.NeutralNineCap.EightBulkCanonicalDomain",
        "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3",
        "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
        "P196.NeutralNineCap.EightBulkDepthTwoProduction",
        "P196.NeutralNineCap.EightBulkFiniteCertificate",
        "P196.NeutralNineCap.EightBulkFrameCache",
        "P196.NeutralNineCap.EightBulkLiftedRawCache",
        "P196.NeutralNineCap.EightBulkPrefixLift",
        "P196.NeutralNineCap.EightBulkRawCachePilot",
        "P196.NeutralNineCap.EightBulkRawSnoc",
        "P196.NeutralNineCap.EightBulkRetainedTreeDomain",
        "P196.NeutralNineCap.EightBulkRotation",
        "P196.NeutralNineCap.EightBulkTwoColumnGraph",
        "P196.NeutralNineCap.FrontierZeroCycle",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
        "P196.NeutralNineCap.RankDataRecovered.Depth2",
        "P196.NeutralNineCap.RankDataRecovered.Depth3",
        "P196.NeutralNineCap.RankDataRecovered.Depth4",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep000",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep001",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep002",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep003",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept000",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept001",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank000",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank001",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank002",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank003",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank004",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank005",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank006",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank007",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank008",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank009",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank010",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank011",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank012",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank013",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank014",
        "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank015",
        "P196.NeutralNineCap.RetainedTreeRecovered.Depth3",
        "P196.NeutralNineCap.RetainedTreeRecovered.Depth4",
        "P196.P8UniversalPump.Data",
        "P196.PackedRankData",
        "P196.PaperMod11.Words",
        "P196.PeriodicCapGluing.Core",
        "P196.PeriodicCapGluing.Rotation",
        "P196.RetainedIntervalTree",
        "P196.RootedAllPhaseMod11.Core",
        "P196.UniformCapGluing.Collar",
        "P196.UniformCapGluing.Core",
        "P196.UniformCapGluing.First228",
        "P196.V3JunctionClosure.Phases",
        "P196.V3JunctionClosure.Step"
    ],
    "original203_binding": {
        "path": "original_source_packet/DEPENDENCIES.json",
        "git_blob": "115b310a5095c4602abc644aae865222b203bbc3",
        "sha256": "2422770bc785b38eaee8b038ba3cad59fe0cc167f73320708f65d2c2c0f8e2bf",
        "bytes": 539100
    },
    "target_count": 20,
    "printed_endpoints": 20,
    "original_bundle_members": 73,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_packet": {
        "path": "original_source_packet/SOURCE_PACKET.json",
        "git_blob": "c3a7eee1b01bb3c46bb7e4a48f853187372c050f",
        "sha256": "4554eafa901752daac9cb5193839e7cb43680b48284e8614a8c6ba0b77d38433",
        "bytes": 50735
    },
    "source_contract": {
        "path": "original_source_packet/CONTRACT.json",
        "git_blob": "159902a55615c87065ba34fb772aa2d7e4dea588",
        "sha256": "46f11057d2255c383652e146b78bce3bc5ba9498bddd33593263a365d75fa9ef",
        "bytes": 29498
    },
    "source_peer": {
        "path": "reviews/source_review.spatial_cap_search.json",
        "git_blob": "46180a6cfd5f21ceeb7fc2c674f529eb88d1390a",
        "sha256": "9ac5b6b0f5705de1af3342631c511ca5705ac26b8c460e1c46e4ccbef13c4306",
        "bytes": 35411,
        "status": "PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED"
    },
    "source_peer_checks": {
        "path": "reviews/static_checks.spatial_cap_search.json",
        "git_blob": "219ce2d5eb30f7adf52f06e8d6fed6e30794d9ed",
        "sha256": "2508f73416204453f62029fa8dbb35803d3bdc0160b6c0ee5ad4e1b69da19239",
        "bytes": 421690
    },
    "repair_candidate": {
        "commit": "555623b1a196e91b559e719af2047f741a19f318",
        "tree": "4839226b26dbfb88cf686b75ba6742986b3bb4ae",
        "parent": "430a80a4e0f265196233350450e6fec80cdcc0c3"
    },
    "whole_accepted_input_pairs": 646,
    "actual_input_publication": "18ca7cc527e7fcc8aae56ffacb028f653d26bbf1",
    "same_cohort_edges": [
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        },
        {
            "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
            "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
        }
    ],
    "external_pending_source_dependencies": [],
    "universal_D2Inverse_explicit": True,
    "source_stage": {
        "status": "SOURCE_ONLY_REVIEWED_UNCOMPILED",
        "original_source_commit": "94c171247ad921718389433438b1e8d10f993a5f",
        "original_source_tree": "915f6129e74da27f9158ec5e6deac146a1f44fb6",
        "original_source_plan_sha256": "21b4b8b75785e14965a6df0bd105f3ef77681fad43e371193e2a0e09125d1395",
        "repair_candidate": {
            "commit": "555623b1a196e91b559e719af2047f741a19f318",
            "tree": "4839226b26dbfb88cf686b75ba6742986b3bb4ae",
            "parent": "430a80a4e0f265196233350450e6fec80cdcc0c3"
        },
        "source_files": [
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "03e541107acf3c5de5ebf4ab0a59d2928b995f66",
                "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28736,
                    "count": 32,
                    "end_exclusive": 28768
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "53276d05c86ecfad432ac57c294d4405529e54c1",
                "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28768,
                    "count": 32,
                    "end_exclusive": 28800
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "f6dad10d73ffb9dfc4538b196f1d388dd5be40d9",
                "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28800,
                    "count": 32,
                    "end_exclusive": 28832
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "e919c438eb9ce67d5a05ae1737d527826dfa341c",
                "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28832,
                    "count": 32,
                    "end_exclusive": 28864
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
                "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
                "git_blob": "a85c134cd72ee0af9bc68b766380ac6a5f541a0d",
                "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
                "bytes": 1991,
                "mode": "100644",
                "range": {
                    "start": 28736,
                    "count": 128,
                    "end_exclusive": 28864
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032"
                ],
                "private_decisions": 0,
                "typed_joins": 3,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "0450a2066c42ee8ab21674d113a8f3659eede3a3",
                "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28864,
                    "count": 32,
                    "end_exclusive": 28896
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "bf1dcaf8deaf260d5ec5f3f1facb62681a4e1cb3",
                "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28896,
                    "count": 32,
                    "end_exclusive": 28928
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "d80eeb713f87bd6e5fc56c563865ae252492712e",
                "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28928,
                    "count": 32,
                    "end_exclusive": 28960
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "1fcf18eba67e7627f74cc78a22a5e4ef98ee7378",
                "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28960,
                    "count": 32,
                    "end_exclusive": 28992
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
                "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
                "git_blob": "43b62470017dbff8aecc3f07644146413c38c8b1",
                "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
                "bytes": 1991,
                "mode": "100644",
                "range": {
                    "start": 28864,
                    "count": 128,
                    "end_exclusive": 28992
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032"
                ],
                "private_decisions": 0,
                "typed_joins": 3,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "c80335ddfd1ba43e47fcb3a7944744ea52eb47ef",
                "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 28992,
                    "count": 32,
                    "end_exclusive": 29024
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "2af622232a2ec31faa326551bf4596e1554cacdc",
                "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29024,
                    "count": 32,
                    "end_exclusive": 29056
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "ee82e7f8ba8187f99c9efb9162f646926c6c7577",
                "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29056,
                    "count": 32,
                    "end_exclusive": 29088
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "907df711891b130c98788b61da93ecc94354d93f",
                "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29088,
                    "count": 32,
                    "end_exclusive": 29120
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
                "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
                "git_blob": "332cdd785b12942f503cf576fe136e491bfa2fd7",
                "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
                "bytes": 1991,
                "mode": "100644",
                "range": {
                    "start": 28992,
                    "count": 128,
                    "end_exclusive": 29120
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032"
                ],
                "private_decisions": 0,
                "typed_joins": 3,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "494efdadd95aae95b385766ae1dd0ee0b4f68da1",
                "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29120,
                    "count": 32,
                    "end_exclusive": 29152
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "56a8c96c260c0271c15f632232a94abbdb7d905a",
                "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29152,
                    "count": 32,
                    "end_exclusive": 29184
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "d454748a238bdc409374d131510a541e1814da4a",
                "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29184,
                    "count": 32,
                    "end_exclusive": 29216
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
                "role": "NEW32_CHILD_UNCOMPILED",
                "git_blob": "71baa2037834d353c322bb5328f196e0b4451c63",
                "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
                "bytes": 1180,
                "mode": "100644",
                "range": {
                    "start": 29216,
                    "count": 32,
                    "end_exclusive": 29248
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
                ],
                "private_decisions": 1,
                "typed_joins": 0,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "path": "sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
                "source_plan_path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
                "role": "ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",
                "git_blob": "4c720e78553b43eae4eb7ac467a24a9a7e10d510",
                "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
                "bytes": 1991,
                "mode": "100644",
                "range": {
                    "start": 29120,
                    "count": 128,
                    "end_exclusive": 29248
                },
                "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128.valid",
                "imports": [
                    "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
                    "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032"
                ],
                "private_decisions": 0,
                "typed_joins": 3,
                "parent_original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            }
        ],
        "source_packet": {
            "path": "original_source_packet/SOURCE_PACKET.json",
            "git_blob": "c3a7eee1b01bb3c46bb7e4a48f853187372c050f",
            "sha256": "4554eafa901752daac9cb5193839e7cb43680b48284e8614a8c6ba0b77d38433",
            "bytes": 50735
        },
        "source_peer": {
            "path": "reviews/source_review.spatial_cap_search.json",
            "git_blob": "46180a6cfd5f21ceeb7fc2c674f529eb88d1390a",
            "sha256": "9ac5b6b0f5705de1af3342631c511ca5705ac26b8c460e1c46e4ccbef13c4306",
            "bytes": 35411,
            "status": "PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED"
        },
        "source_peer_checks": {
            "path": "reviews/static_checks.spatial_cap_search.json",
            "git_blob": "219ce2d5eb30f7adf52f06e8d6fed6e30794d9ed",
            "sha256": "2508f73416204453f62029fa8dbb35803d3bdc0160b6c0ee5ad4e1b69da19239",
            "bytes": 421690
        },
        "accepted_dependency_count": 203,
        "accepted_dependency_names": [
            "P196.Agent2SaturatedProfile.ExteriorCharge",
            "P196.CertifiedKeptRank",
            "P196.DeletionRank",
            "P196.Drafts.Agent120NeutralBandCalibration.A120Base",
            "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
            "P196.Drafts.Agent120NeutralBandCalibration.A120Template",
            "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
            "P196.FinitePrefixSuccessors",
            "P196.FiniteRankCertificate",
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
            "P196.NeutralNineCap.DepthTwoProduction.Retained000000Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000064Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000128Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000192Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000256Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000320Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000384Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000448Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000512Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000576Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000640Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000704Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000768Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000832Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000896Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained000960Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001024Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001088Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001152Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001216Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001280Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001344Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001408Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001472Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001536Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001600Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001664Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001728Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001792Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001856Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001920Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained001984Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002048Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002112Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002176Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002240Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002304Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002368Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002432Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002496Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002560Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002624Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002688Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002752Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002816Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002880Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained002944Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003008Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003072Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003136Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003200Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003264Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003328Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003392Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003456Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003520Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003584Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003648Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003712Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003776Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003840Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003904Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained003968Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained004032Count000064",
            "P196.NeutralNineCap.DepthTwoProduction.Retained004096Count000060",
            "P196.NeutralNineCap.EightBulkBaseDomain",
            "P196.NeutralNineCap.EightBulkBaseDomainCache",
            "P196.NeutralNineCap.EightBulkBaseRawCache",
            "P196.NeutralNineCap.EightBulkCanonicalDomain",
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3",
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.EightBulkDepthTwoProduction",
            "P196.NeutralNineCap.EightBulkFiniteCertificate",
            "P196.NeutralNineCap.EightBulkFrameCache",
            "P196.NeutralNineCap.EightBulkLiftedRawCache",
            "P196.NeutralNineCap.EightBulkPrefixLift",
            "P196.NeutralNineCap.EightBulkRawCachePilot",
            "P196.NeutralNineCap.EightBulkRawSnoc",
            "P196.NeutralNineCap.EightBulkRetainedTreeDomain",
            "P196.NeutralNineCap.EightBulkRotation",
            "P196.NeutralNineCap.EightBulkTwoColumnGraph",
            "P196.NeutralNineCap.FrontierZeroCycle",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
            "P196.NeutralNineCap.RankDataRecovered.Depth2",
            "P196.NeutralNineCap.RankDataRecovered.Depth3",
            "P196.NeutralNineCap.RankDataRecovered.Depth4",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep000",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep001",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep002",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Keep003",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept000",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Kept001",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank000",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank001",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank002",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank003",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank004",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank005",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank006",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank007",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank008",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank009",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank010",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank011",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank012",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank013",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank014",
            "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks.Rank015",
            "P196.NeutralNineCap.RetainedTreeRecovered.Depth3",
            "P196.NeutralNineCap.RetainedTreeRecovered.Depth4",
            "P196.P8UniversalPump.Data",
            "P196.PackedRankData",
            "P196.PaperMod11.Words",
            "P196.PeriodicCapGluing.Core",
            "P196.PeriodicCapGluing.Rotation",
            "P196.RetainedIntervalTree",
            "P196.RootedAllPhaseMod11.Core",
            "P196.UniformCapGluing.Collar",
            "P196.UniformCapGluing.Core",
            "P196.UniformCapGluing.First228",
            "P196.V3JunctionClosure.Phases",
            "P196.V3JunctionClosure.Step"
        ],
        "accepted_dependency_modules_sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
        "original203_binding": {
            "path": "original_source_packet/DEPENDENCIES.json",
            "git_blob": "115b310a5095c4602abc644aae865222b203bbc3",
            "sha256": "2422770bc785b38eaee8b038ba3cad59fe0cc167f73320708f65d2c2c0f8e2bf",
            "bytes": 539100
        },
        "actual_metadata": [
            {
                "filename": "source_pins.json",
                "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/actual_accepted_input_source_pins.json",
                "sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad",
                "bytes": 6606
            },
            {
                "filename": "intake_receipt.json",
                "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/actual_accepted_input_receipt.json",
                "sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
                "bytes": 556394
            },
            {
                "filename": "modules.json",
                "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1/actual_accepted_input_modules.json",
                "sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
                "bytes": 1925556
            }
        ],
        "actual_input_publication": "18ca7cc527e7fcc8aae56ffacb028f653d26bbf1",
        "all203_required_imports_must_equal_actual_restored_map": True,
        "existing_646_records_not_rewritten": True,
        "accepted_proofs_rebuilt": 0,
        "original_intake_main_invocations": 0,
        "same_cohort_edges": [
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            },
            {
                "predecessor": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
                "dependent": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
            }
        ],
        "external_pending_source_dependencies": [],
        "universal_D2Inverse_preserved": True,
        "sourceCheck4_unchanged": True,
        "unique_interval": [
            28736,
            29248
        ],
        "unique_indices": 512,
        "accepted30_preserved": True,
        "restored_path_absence_requires_runtime_check": True,
        "complete_D4_certificate_proved": False,
        "physical_return_constructed": False,
        "new_source_freeze": None,
        "new_native_object": None,
        "new_intake": None,
        "original_unattempted_four_preserved": [
            {
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
                "range": {
                    "start": 28736,
                    "count": 128,
                    "end_exclusive": 28864
                },
                "pin": {
                    "sha256": "fc04a82bfff324641bcae34545c7c7d173fc63ee0c7dd416093a19949140d6ee",
                    "bytes": 1191,
                    "git_blob": "f5423a3dcf2bc777b93a9671fa2dc06418cbc84c"
                },
                "public_header_and_footer_exact": True
            },
            {
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
                "range": {
                    "start": 28864,
                    "count": 128,
                    "end_exclusive": 28992
                },
                "pin": {
                    "sha256": "b241135c54ea4399182202977748c5af07f082a0115dc3cde45ed35717093f32",
                    "bytes": 1191,
                    "git_blob": "1811ccae82396876a503825a9d7f387d2e59a8fd"
                },
                "public_header_and_footer_exact": True
            },
            {
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
                "range": {
                    "start": 28992,
                    "count": 128,
                    "end_exclusive": 29120
                },
                "pin": {
                    "sha256": "b3fa05b129da9b5cebb17b1931f692131fab7bab0c9a7876021afba43b4b7916",
                    "bytes": 1191,
                    "git_blob": "6259b2dfdeaeb8b276d4f40319da1b6da622a5ca"
                },
                "public_header_and_footer_exact": True
            },
            {
                "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
                "range": {
                    "start": 29120,
                    "count": 128,
                    "end_exclusive": 29248
                },
                "pin": {
                    "sha256": "88255079be8057c6228c7aa12c1d89c6ec42a6baa893326bdfecbdd4921601d4",
                    "bytes": 1191,
                    "git_blob": "a637bb76de38ee6a6d43dc86b23fd21d88be1281"
                },
                "public_header_and_footer_exact": True
            }
        ],
        "original_remaining257_records_preserved": True,
        "accepted_split32_5_preserved": True,
        "prior_accepted_unique_indices": 48192,
        "original_failure_and_repair_history_retained": True,
        "unselected249_not_scheduled": True,
        "prior_accepted155_not_scheduled": True,
        "prior4_of_original257_now_accepted_not_scheduled": True,
        "actual651_or666_or676_created": False
    },
    "original_unattempted_four": [
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
            "range": {
                "start": 28736,
                "count": 128,
                "end_exclusive": 28864
            },
            "pin": {
                "sha256": "fc04a82bfff324641bcae34545c7c7d173fc63ee0c7dd416093a19949140d6ee",
                "bytes": 1191,
                "git_blob": "f5423a3dcf2bc777b93a9671fa2dc06418cbc84c"
            },
            "public_header_and_footer_exact": True
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
            "range": {
                "start": 28864,
                "count": 128,
                "end_exclusive": 28992
            },
            "pin": {
                "sha256": "b241135c54ea4399182202977748c5af07f082a0115dc3cde45ed35717093f32",
                "bytes": 1191,
                "git_blob": "1811ccae82396876a503825a9d7f387d2e59a8fd"
            },
            "public_header_and_footer_exact": True
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
            "range": {
                "start": 28992,
                "count": 128,
                "end_exclusive": 29120
            },
            "pin": {
                "sha256": "b3fa05b129da9b5cebb17b1931f692131fab7bab0c9a7876021afba43b4b7916",
                "bytes": 1191,
                "git_blob": "6259b2dfdeaeb8b276d4f40319da1b6da622a5ca"
            },
            "public_header_and_footer_exact": True
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
            "range": {
                "start": 29120,
                "count": 128,
                "end_exclusive": 29248
            },
            "pin": {
                "sha256": "88255079be8057c6228c7aa12c1d89c6ec42a6baa893326bdfecbdd4921601d4",
                "bytes": 1191,
                "git_blob": "a637bb76de38ee6a6d43dc86b23fd21d88be1281"
            },
            "public_header_and_footer_exact": True
        }
    ],
    "exact_public_statements": [
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28736 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28768 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28800 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28832 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28736 128"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28864 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28896 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28928 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28960 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28864 128"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28992 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29024 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29056 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29088 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28992 128"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29120 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29152 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29184 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29216 32"
        },
        {
            "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
            "endpoint": "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128.valid",
            "type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29120 128"
        }
    ]
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
        "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
        "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
        "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
        "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
        "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
        "bytes": 1991
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
        "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
        "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
        "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
        "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
        "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
        "bytes": 1991
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
        "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
        "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
        "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
        "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
        "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
        "bytes": 1991
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
        "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
        "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
        "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
        "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
        "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
        "bytes": 1991
    },
    {
        "path": "bundle/original_source_packet/history/original_unstarted/Source028736Count000128.lean",
        "sha256": "fc04a82bfff324641bcae34545c7c7d173fc63ee0c7dd416093a19949140d6ee",
        "bytes": 1191
    },
    {
        "path": "bundle/original_source_packet/history/original_unstarted/Source028864Count000128.lean",
        "sha256": "b241135c54ea4399182202977748c5af07f082a0115dc3cde45ed35717093f32",
        "bytes": 1191
    },
    {
        "path": "bundle/original_source_packet/history/original_unstarted/Source028992Count000128.lean",
        "sha256": "b3fa05b129da9b5cebb17b1931f692131fab7bab0c9a7876021afba43b4b7916",
        "bytes": 1191
    },
    {
        "path": "bundle/original_source_packet/history/original_unstarted/Source029120Count000128.lean",
        "sha256": "88255079be8057c6228c7aa12c1d89c6ec42a6baa893326bdfecbdd4921601d4",
        "bytes": 1191
    },
    {
        "path": "bundle/original_source_packet/history/accepted32_child_template.lean",
        "sha256": "061563b9e582bd0fc295749b35c30df5bfd32461f2b9ca0d9b6319b4ea543301",
        "bytes": 1180
    },
    {
        "path": "bundle/original_source_packet/history/accepted128_facade_template.lean",
        "sha256": "acd625aa7a95ee0eda7db584285b1913802f6b00afdb1a22892c8c0d5e13da18",
        "bytes": 1991
    },
    {
        "path": "bundle/original_source_packet/history/ACCEPTED_PREVIOUS20_ROOT.json",
        "sha256": "65a98e960c333d07341bca688bccac0819cf0c219bafc8e9ad1fc7e0abf55b07",
        "bytes": 39013
    },
    {
        "path": "bundle/original_source_packet/history/ACCEPTED_PREVIOUS20_SOURCE_PACKET.json",
        "sha256": "1aaea24de264ffb63824355d3780d4482f463ddc7bf638b23be0020af82f86b9",
        "bytes": 48637
    },
    {
        "path": "bundle/original_source_packet/history/ORIGINAL_PRESERVATION257.json",
        "sha256": "4dfe1960b089e9f6ce09e889e050f55434310e39dc90b8e1f9d00158fe8b7fbe",
        "bytes": 594151
    },
    {
        "path": "bundle/original_source_packet/history/ORIGINAL_COLLECTION_PACKET.json",
        "sha256": "5fee4eaad6d859473a2ee9d8d208c162d25258d15b604a3d7bfdb480a38cbe4e",
        "bytes": 7570
    },
    {
        "path": "bundle/original_source_packet/history/ORIGINAL288_COMPLETE_SOURCES.json",
        "sha256": "a95fbbd80f465f37f61b6ce96c055062f85db0011a9bd7f4c88565e77be3a068",
        "bytes": 807420
    },
    {
        "path": "bundle/original_source_packet/references/previous_API_BINDINGS.json",
        "sha256": "c4f176eafeb77306050819edfe0d8eb56e703c5414d6f868e31d57f67bf5a12a",
        "bytes": 24152
    },
    {
        "path": "bundle/original_source_packet/references/original_API_BINDINGS.json",
        "sha256": "21cefaf06ec3fc68d0825c1696c674ad712860622108bff79d748ddd47ef516a",
        "bytes": 23181
    },
    {
        "path": "bundle/original_source_packet/references/accepted_PackedRankData.lean",
        "sha256": "90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9",
        "bytes": 3088
    },
    {
        "path": "bundle/original_source_packet/DEPENDENCIES.json",
        "sha256": "2422770bc785b38eaee8b038ba3cad59fe0cc167f73320708f65d2c2c0f8e2bf",
        "bytes": 539100
    },
    {
        "path": "bundle/original_source_packet/SOURCE_INVENTORY.json",
        "sha256": "71b8ee34624f85ecf4c09e77985ed0741265f52a22f7984305eaa32216ad196b",
        "bytes": 30912
    },
    {
        "path": "bundle/original_source_packet/FULL_SOURCE_COLLECTION.json",
        "sha256": "aae1d094432c354593bffce842a2a15c432a58f544ddffbf39485a408fc8f9d9",
        "bytes": 52931
    },
    {
        "path": "bundle/original_source_packet/EXACT_SOURCE_INVERSES.json",
        "sha256": "809edd85a2f52f18faebd58a41a97700cca1c72b1711fb84249321251541d0b1",
        "bytes": 91458
    },
    {
        "path": "bundle/original_source_packet/COVERAGE.json",
        "sha256": "82acbfb2c937fb8262889142118a2647432e183e6f179e638f8c1b25cb8a5380",
        "bytes": 9171
    },
    {
        "path": "bundle/original_source_packet/ORIGINAL_PRESERVATION.json",
        "sha256": "76b3c795ad86c3b9c22215765ce4c1345cb113d8ffcdff49a523f42e9066cce6",
        "bytes": 576474
    },
    {
        "path": "bundle/original_source_packet/API_BINDINGS.json",
        "sha256": "bc2d9e161b2daaa4c944d8dac846effb20fd11a25050606a3929a80deb445b8e",
        "bytes": 35827
    },
    {
        "path": "bundle/original_source_packet/TIMING_SCOPE.json",
        "sha256": "869875a50e89c81dba5edd40ba971136f976a6ebf7d74071e557c6371c98a7f2",
        "bytes": 1750
    },
    {
        "path": "bundle/original_source_packet/OWNERSHIP.json",
        "sha256": "b3079c45419b30abe46fda52ad8371dd4701fed21b74706ccf496d94e38a69cb",
        "bytes": 15961
    },
    {
        "path": "bundle/original_source_packet/CONTRACT.json",
        "sha256": "46f11057d2255c383652e146b78bce3bc5ba9498bddd33593263a365d75fa9ef",
        "bytes": 29498
    },
    {
        "path": "bundle/original_source_packet/STATIC_SOURCE_CHECKS.json",
        "sha256": "fb1d112c1b5fcaae6c1b93de99191c1aa0d695c85e7cab44d78bf4a6da8a6d42",
        "bytes": 293165
    },
    {
        "path": "bundle/original_source_packet/README.md",
        "sha256": "8f7e0543005b7a2169c5c9295266b103e9717c372cfb1c6434bf251b72c350c6",
        "bytes": 1779
    },
    {
        "path": "bundle/original_source_packet/review/SOURCE_DERIVATION_TEXT.js",
        "sha256": "77079b747b0249f08fc5c493f9b86a75e2c552d4d5e54d6fd1a85f57c59db89f",
        "bytes": 4962
    },
    {
        "path": "bundle/original_source_packet/review/STATIC_TEXT_CHECKS.js",
        "sha256": "09bafe3b46227b05720fc8d1554c7b86811119d40cf42a53ca19143fc79a09a0",
        "bytes": 9673
    },
    {
        "path": "bundle/original_source_packet/SOURCE_PACKET.json",
        "sha256": "4554eafa901752daac9cb5193839e7cb43680b48284e8614a8c6ba0b77d38433",
        "bytes": 50735
    },
    {
        "path": "bundle/original_source_packet/AUTHOR_READBACK.json",
        "sha256": "bfc8a3dcecc9426ac5ba2f1efbe0d678b7227f487daa6d030b77f1d03b376dc2",
        "bytes": 97059
    },
    {
        "path": "bundle/reviews/source_review.spatial_cap_search.json",
        "sha256": "9ac5b6b0f5705de1af3342631c511ca5705ac26b8c460e1c46e4ccbef13c4306",
        "bytes": 35411
    },
    {
        "path": "bundle/reviews/static_checks.spatial_cap_search.json",
        "sha256": "2508f73416204453f62029fa8dbb35803d3bdc0160b6c0ee5ad4e1b69da19239",
        "bytes": 421690
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
        "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
        "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
        "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
        "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
        "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
        "bytes": 1991
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
        "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
        "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
        "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
        "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
        "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
        "bytes": 1991
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
        "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
        "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
        "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
        "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
        "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
        "bytes": 1991
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
        "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
        "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
        "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
        "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
        "bytes": 1180
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
        "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
        "bytes": 1991
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "c422e7680dc52fb52ba2738f440eed7f6e66c4cb5f6b3a9e7acd4ad019ab2c48",
        "bytes": 396445
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/next028736_split32_01_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_next028736_split32_from646_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-d4-next028736-split32-01"
COHORT_ID = "d4next028736split32_01"
TARGET_ORDER = [
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028736Count000032.lean",
        "sha256": "cd1d4832145592e9b56827fddfbeaa04a6d47b130f846e7b8589c7bc886820ea",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28736,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28736,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28736 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028768Count000032.lean",
        "sha256": "44713920571e668bf8cf5129a00a3e67c141c9f7d4f3f06b0057d1db902deb55",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28768,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28768,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28768 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028800Count000032.lean",
        "sha256": "6676b56066b4443247e5184a297074de66957c57d33025ca748675533ce0f8cb",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28800,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28800,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28800 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028832Count000032.lean",
        "sha256": "2d9489bb9b38f2b6b5099a0f33b9552aa3852a7cddd323b943e1562ccdc8e39d",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28832,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28832,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28832 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028736Count000128.lean",
        "sha256": "64b6a97098d2206d5c971ca1ba6b9981f02039f5f521a78b6b4c22f203fabfc9",
        "bytes": 1991,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028736Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028768Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028800Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028832Count000032"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028736Count000128.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28736,
            "count": 128,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28736 128"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028864Count000032.lean",
        "sha256": "85b3a524b04caeda54144496acf0368eaf50fb1b5184f43c564bf580202bb865",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28864,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28864,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28864 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028896Count000032.lean",
        "sha256": "38be5e1db3b6f702b3b9ea357a5b1952b37f9b5c10236b38f94eacf22397fdb8",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28896,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28896,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28896 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028928Count000032.lean",
        "sha256": "f5e23c023f55c37576015971de839304a22a437a6a4792a3b793a476389c2741",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28928,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28928,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28928 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028960Count000032.lean",
        "sha256": "4645df675f480ffc13b7e4997e28a12771dff19f5e7d3ef481e0267e74922032",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28960,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28960,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28960 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028864Count000128.lean",
        "sha256": "3fc972e50f8618d878ce13368dabd2d095232d5b092fbe56ab654dcf66435f17",
        "bytes": 1991,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028864Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028896Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028928Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028960Count000032"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028864Count000128.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28864,
            "count": 128,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28864 128"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source028992Count000032.lean",
        "sha256": "c3d74058a174174d65b531e5dcf3f08c596620480391a5042b22df0492de69ea",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28992,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 28992,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28992 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029024Count000032.lean",
        "sha256": "10bf5ba3719a74104098fc564cdbc18e78001b59ea2af4ed5fb5e564b7f4f9e2",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29024,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29024,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29024 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029056Count000032.lean",
        "sha256": "2dac05e27fc3c4448255043705a705ad42e0e9b75e1dd5a5b3f3952d6d690403",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29056,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29056,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29056 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029088Count000032.lean",
        "sha256": "9a82558f03942a4c6029459f42fe2b22c8d625cb096a7d874f11587c37bad4fe",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29088,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29088,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29088 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source028992Count000128.lean",
        "sha256": "49a5354f3a40cdcfe692f7a507fbaed0ac26a19d63f43d2b93d10da2c4a4f4fa",
        "bytes": 1991,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028992Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029024Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029056Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029088Count000032"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028992Count000128.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 28992,
            "count": 128,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 28992 128"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029120Count000032.lean",
        "sha256": "58617c2495a5cbc82b3d0b35f14ffcc55531a41224f68198ee8ce2ff08bd0e9c",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29120,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29120,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29120 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029152Count000032.lean",
        "sha256": "00c845a935f349bf599adced28c6953dac2934c645e245ad3a82e9c59a739905",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29152,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29152,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29152 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029184Count000032.lean",
        "sha256": "8875af0fd9ecfe16a2764a8edec41fad72c8acc1b13d39d9e72a94d8556640ed",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29184,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29184,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29184 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split32V1/Source029216Count000032.lean",
        "sha256": "2b26a4e1cc98daf3c2106e852f46c52a8006215e0be23fd4946dc0880d60e7e3",
        "bytes": 1180,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Exact new32-index child within [28736,29248); unchanged universal D2Inverse and closed inverse witness. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29216,
            "count": 32,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [
            {
                "start": 29216,
                "count": 32
            }
        ],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29216 32"
    },
    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128": {
        "module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthChainProduction/Depth4/Split128V1/Source029120Count000128.lean",
        "sha256": "5d7cdaf5b4034a322507a06ea4d8e8bf7bcd2d662891e644c720abac3b8cf0a9",
        "bytes": 1991,
        "imports": [
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029120Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029152Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029184Count000032",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source029216Count000032"
        ],
        "endpoints": [
            "NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source029120Count000128.valid"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 12000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Original-name128 facade from four new32 children; exact original public theorem and footer. Strict kernel verification pending.",
        "range": {
            "kind": "source",
            "depth": 4,
            "start": 29120,
            "count": 128,
            "parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
        },
        "private_intervals": [],
        "public_parameter": "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse",
        "expanded_public_type": "forall (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse), P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4 hI) 29120 128"
    }
}
EXPECTED_COUNTS = {
    "modules": 20,
    "restoration_modules": 0,
    "new_proof_modules": 20,
    "literal_data_modules": 0,
    "printed_endpoints": 20,
    "restored_endpoints": 0,
    "new_endpoints": 20
}
EXPECTED_SCOPE = {
    "graph_query": False,
    "reused_pairs": 646,
    "accepted_sources_repeated": False,
    "accepted_sources_recompiled": False,
    "accepted_sources_replayed": False,
    "source_only": True,
    "new_sources_uncompiled": True,
    "mathematical_acceptance_claimed": False,
    "literal_modules": 0,
    "proof_modules": 20,
    "printed_endpoints": 20,
    "accepted_dependency_count": 203,
    "source_index_interval": [
        28736,
        29248
    ],
    "unique_source_indices": 512,
    "private_decisions": 16,
    "max_private_decision_indices": 32,
    "typed_joins": 12,
    "universal_D2Inverse_explicit": True,
    "sourceCheck4_unchanged": True,
    "accepted30_not_scheduled": True,
    "same_cohort_edges": 16,
    "complete_D4_certificate_proved": False,
    "retained_head_property_proved": False,
    "physical_return_constructed": False,
    "physical_return_exclusion_proved": False,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED",
    "original_unattempted128_public_statements_exact": True,
    "accepted_split32_5_not_scheduled": True,
    "prior_accepted155_not_scheduled": True,
    "prior4_of_original257_now_accepted_not_scheduled": True,
    "unselected249_not_scheduled": True,
    "no_actual666_or676_created": True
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
        need(repo == controls / "e8-d4-source028096-split32-source", "Unexpected nested source checkout")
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
    need(p["runner"]["path"] == C11 + "/hosted_next028736_split32_prepare.py", "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
    need(all(isinstance(ACCEPTED[key], str) for key in
             ("intake_receipt_sha256", "modules_sha256")) and
         all(isinstance(item["bytes"], int) and item["bytes"] > 0
             for item in STAGING["actual_metadata"]), "Actual Core646 bindings remain unclosed")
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
         os.environ.get("GITHUB_JOB") == "d4-next028736-split32-source-prepare", "Wrong workflow event or job")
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
        for name in ("inputs", "accepted646", "input_bundle", "freeze"):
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
                     "User-Agent": "e8-tail-carry-recurrence-source-prepare01", "X-GitHub-Api-Version": "2022-11-28"})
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
    need(old["runner_sha256"] == NEW_GATE and old["intake_sha256"] == RESULT_INTAKE and
         old["utility_sha256"] == UTILITY and old["native_input"] == PARENT and
         len(old["target_order"]) == 8 and old["target_counts"]["printed_endpoints"] == 14 and
         old["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258},
         "Original Core8 control/input mismatch")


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
            ("baseline_pair_count", 638), ("baseline_source_plan_sha256", PARENT["source_plan_sha256"]),
            ("baseline_intake_receipt_sha256", PARENT["intake_receipt_sha256"]),
            ("baseline_modules_sha256", PARENT["modules_sha256"]), ("baseline_intake_prefix", None),
            ("execution_sha256", MASTER), ("gate_manifest_sha256", GATE_MANIFEST),
            ("native_context_sha256", NATIVE_CONTEXT), ("accepted_pair_count", 646),
            ("master_status", "passed"), ("execution_mode", "native")):
        need(artifact[key] == value, "Original result transport mismatch: " + key)
    need(len(artifact["accepted_target_order"]) == len(set(artifact["accepted_target_order"])) == 8,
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
        need(len(recovered["modules"]) == 646 and
             sha(recovered["receipt_path"]) == ACCEPTED["intake_receipt_sha256"],
             "Original ded888 existing646 validation mismatch")
        need(accepted_metadata(c) == actual, "Original646 metadata changed during validation")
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
    command(c, "restore646", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "646",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted646")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted646/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == PARTITION_TRANSPORT,
         "Original exact646 delta restore failed")
    original_recovered(c, c["root"] / "accepted646/intake")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", dict(ACCEPTED))
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ORIGINAL646_RESTORED", "accepted_input": ACCEPTED,
            "original_ded888_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# No result_archive, intake main, result packer or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-d4-next028736-split32-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 73 and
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
    root = c["root"] / "accepted646/intake"
    for name, key, size in (("source_pins.json", "source_plan_sha256", 6606),
                            ("intake_receipt.json", "intake_receipt_sha256", 556394),
                            ("modules.json", "modules_sha256", 1925556)):
        pinned(root, {"path": name, "sha256": ACCEPTED[key], "bytes": size})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 646,
         "Original actual646 metadata differs")
    need(receipt["accepted_target_count"] == 8 and receipt["reused_existing_pair_count"] == 638 and
         receipt["parent_master_status"] == "passed" and
         receipt["parent_intake_receipt_sha256"] == PARENT["intake_receipt_sha256"],
         "Original complete passed Core8 result changed")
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
         sorted(expected, key=lambda item: item["path"]), "Exact 73-input copy readback differs")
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
def validate_split32_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual646 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original Core8 source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and len(old["target_order"]) == 8 and
         old["target_counts"]["printed_endpoints"] == 14,
         "Original Core8 parent or target scope changed")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE,
         "New source plan remains unbound or has a different parent")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "d4_next028736_split32_staging"}
    need(all(old.get(k) == new.get(k) for k in set(old) | set(new) if k not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the sixteen32 children and four original128 facades are allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == new["intake_sha256"] == RESULT_INTAKE and
         old["intake_path"] == new["intake_path"] == RESULT_INTAKE_PATH and
         new["utility_sha256"] == old["utility_sha256"] == UTILITY and
         new["required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258},
         "Original gate, actual646 intake or required result pairing changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 646, "intake_source_sha256": RESULT_INTAKE,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual646 validation authority differs")
    need(new["source_restoration_policy"] ==
         dict(old["source_restoration_policy"], reused_input_pairs=646),
         "Original restoration preservation policy changed")
    extra = [{"path": item["path"], "sha256": item["sha256"], "bytes": item["bytes"]}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    need(new["evidence"] == old["evidence"] + extra, "Original evidence was removed or rebound")
    need(new["d4_next028736_split32_staging"] == STAGING["source_stage"],
         "Fixed next split32 source, original history or dependency binding differs")
    for name in TARGET_ORDER:
        item = TARGET_BINDINGS[name]
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == item["sha256"] and source_path.stat().st_size == item["bytes"],
             "Selected source bytes differ: " + name)
        text = source_path.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$", text, re.M) == item["imports"], "Source imports differ")
        need(re.findall(r"^set_option .+$", text, re.M) == item["options"], "Source options differ")
        need(re.findall(r"^namespace (\S+)$", text, re.M) == [name.removeprefix("P196.")],
             "Expected one module namespace")
        scoped_endpoints(text, item["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
    review = read_json(regular(bundle, STAGING["source_peer"]["path"]))
    need(review["schema"] == "e8-d4-next028736-split32-independent-source-review-v1" and
         review["status"] == "PASS_SOURCE_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         review["reviewer"] == "spatial_cap_search" and
         review["subject"]["candidate"] == STAGING["repair_candidate"]["commit"] and
         review["subject"]["tree"] == STAGING["repair_candidate"]["tree"] and
         review["subject"]["parent"] == STAGING["repair_candidate"]["parent"] and
         review["subject"]["source_packet"] == review["source_packet"] ==
             {key: STAGING["source_packet"][key] for key in ("git_blob", "sha256", "bytes")} and
         review["source_files"] == STAGING["source_files"] and
         len(review["source_files"]) == 20 and sum(item["bytes"] for item in review["source_files"]) == 26844 and
         review["scope"] == {"start": 28736, "end_exclusive": 29248, "unique_indices": 512,
             "original128_sources": 4, "new32_children": 16, "new128_facades": 4,
             "modules": 20, "endpoints": 20, "private_decisions": 16, "typed_joins": 12,
             "external_imports": 203, "actual_input_pairs": 646} and
         review["dependencies"]["descriptor"] ==
             {key: STAGING["original203_binding"][key] for key in ("git_blob", "sha256", "bytes")} and
         review["dependencies"]["actual_input"] == dict(ACCEPTED, publication=STAGING["actual_input_publication"]) and
         review["dependencies"]["records_checked"] == 203 and
         all(review["dependencies"][key] is True for key in
             ("complete_records_equal_to_actual646", "complete_records_equal_to_previous_accepted_descriptor",
              "recursive_closure_exact", "all_internal_imports_earlier")) and
         review["dependencies"]["same_cohort_edges"] == 16 and
         review["inverse_groups"] == {"child": 48, "facade": 28, "original_facade": 16,
                                       "all_complete_forward_and_reverse": True} and
         review["original_history"]["prior_accepted128"] == 4 and
         review["original_history"]["selected_original128"] == 4 and
         review["original_history"]["other_original_unstarted"] == 249 and
         review["blockers"] == [] and review["source_changes_requested"] == [] and
         review["mathematical_acceptance"] is False and review["actual_new_map"] is None and
         review["checks"] == dict(
             {key: STAGING["source_peer_checks"][key] for key in ("git_blob", "sha256", "bytes")},
             schema="e8-d4-next028736-split32-independent-source-checks-v1", count=1313, all_pass=True) and
         review["actions"]["source_metadata_reads"] is True and
         review["actions"]["pure_text_and_hash_checks"] is True and
         all(type(review["actions"][key]) is int and review["actions"][key] == 0 for key in
             ("compiler", "project_helper", "source_predicate_evaluation", "original_Actions_API",
              "original_log_or_archive_read", "opaque_part_or_object_read", "refs", "activation")),
         "Genuine independent twenty-source review or its exact source bindings differ")
    review_checks = read_json(regular(bundle, STAGING["source_peer_checks"]["path"]))
    need(review_checks["schema"] == "e8-d4-next028736-split32-independent-source-checks-v1" and
         review_checks["status"] == review["status"] and
         review_checks["subject"] == {key: review["subject"][key]
                                      for key in ("candidate", "tree", "parent", "source_packet")} and
         review_checks["check_count"] == len(review_checks["checks"]) == 1313 and
         all(item["status"] == "PASS" for item in review_checks["checks"]) and
         all(type(review_checks[key]) is int and review_checks[key] == 0 for key in
             ("original_predicate_evaluations", "compiler_invocations", "project_helper_invocations",
              "original_API_calls", "opaque_body_reads", "ref_mutations")),
         "The complete genuine independent source checks differ")
    packet = read_json(regular(bundle, STAGING["source_packet"]["path"]))
    need(packet["schema"] == "e8-d4-next028736-split32-source-packet-v1" and
         packet["status"] == "SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW" and
         packet["source_count"] == 20 and packet["source_bytes"] == 26844 and
         packet["source_files"] == STAGING["source_files"] and
         packet["scope"] == {"start": 28736, "end_exclusive": 29248, "unique_indices": 512,
             "original128_sources": 4, "new32_children": 16, "new128_facades": 4,
             "modules": 20, "endpoints": 20, "private_decisions": 16, "typed_joins": 12,
             "external_imports": 203, "actual_input_pairs": 646} and
         type(packet["accepted_proofs_repeated"]) is int and packet["accepted_proofs_repeated"] == 0 and packet["source_predicate_evaluations"] == 0 and
         packet["complete_h4"] is False and
         all(packet[key] is None for key in
             ("source_preparation", "native_run", "new_objects", "new_acceptance")),
         "The closed twenty-source next-block packet differs")
    contract = read_json(regular(bundle, STAGING["source_contract"]["path"]))
    need(contract["schema"] == "e8-d4-next028736-split32-source-contract-v1" and
         contract["status"] == "SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE_FREEZE" and
         contract["scope"] == packet["scope"] and contract["source_order"] == TARGET_ORDER and
         contract["source_bindings"] == STAGING["source_files"] and
         contract["actual_input"] == dict(ACCEPTED, publication=STAGING["actual_input_publication"]) and
         contract["required_external_records"] == 203 and
         contract["dependency_descriptor"] == {key: STAGING["original203_binding"][key]
                                                for key in ("git_blob", "sha256", "bytes")} and
         contract["accepted_template_root"] == packet["accepted_root"] and
         all(contract[key] is True for key in
             ("universal_hI_required", "sourceCheck4_unchanged", "original128_interfaces_unchanged",
              "accepted155_not_scheduled", "original257_snapshot_preserved",
              "prior4_now_accepted_not_scheduled",
              "selected4_original128_replaced_by_exact16plus4_derivatives",
              "other249_not_scheduled", "excluded1024_not_scheduled")) and
         contract["required_future_guards"] == [
             "Restore the exact original646 source and object records under their original provenance.",
             "Require all20 new target paths absent in the restored original646 workspace; source915f absence was not independently inspected here.",
             "Create16 new32 children and four original-name128 typed facades in that restored workspace. Their four original unaccepted128 proof bodies remain immutable history; no accepted or existing source file may be overwritten.",
             "Reject any different or extra target, dependency, interval, public parameter, source body, or accepted-target replay.",
             "Use exact closed independent source/API peer; do not treat author static checks as compiler acceptance."] and
         all(contract[key] is None for key in
             ("source_preparation", "source_freeze", "native_controls", "native_run",
              "objects", "receipt", "canonical_map", "independent_peer", "mathematical_acceptance")) and
         contract["full_h4"] is False and contract["physical_return_exclusion"] is False and
         contract["P196_status"] == "UNDECIDED",
         "The four original public statements, exact new scope or preservation differs")
    accepted = read_json(regular(c["root"], "accepted646/intake/modules.json"))
    need(len(accepted) == 646 and not set(TARGET_ORDER).intersection(accepted), "Accepted target repetition")
    closure = read_json(regular(bundle, STAGING["original203_binding"]["path"]))
    need(closure["schema"] == "e8-d4-next028736-split32-dependencies-v1" and
         closure["status"] == "SOURCE_ONLY_UNCOMPILED" and
         closure["actual_input"] == dict(ACCEPTED, publication=STAGING["actual_input_publication"]) and
         closure["external_import_count"] == len(closure["exact_accepted_records"]) == 203 and
         closure["required_accepted_modules"] == STAGING["required_project_dependency_names"] and
         closure["target_order"] == TARGET_ORDER and
         closure["targets"] == [TARGET_BINDINGS[name] for name in TARGET_ORDER] and
         closure["same_cohort_edges"] == STAGING["same_cohort_edges"] and
         closure["accepted_post646_prefix_imports"] == [] and
         closure["all_203_complete_records_reused_unchanged"] is True and
         closure["actual651_or666_or676_created"] is False and
         closure["canonical_input_created"] is False and
         all(closure[key] is None for key in ("new_cached_map", "new_source_freeze", "new_objects")),
         "Exact203 dependency descriptor or pending boundary differs")
    names = set(closure["exact_accepted_records"])
    need(names == set(closure["required_accepted_modules"]), "Required original name set differs")
    for name, original in closure["exact_accepted_records"].items():
        need(name in accepted and accepted[name] == original, "Inherited original record changed: " + name)
    seen, active = set(), set()
    def visit(name):
        need(name in accepted and name not in active, "Missing or cyclic actual646 dependency")
        if name in seen:
            return
        active.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
        active.remove(name)
        seen.add(name)
    prior, edges, external_direct = set(), [], set()
    for name in TARGET_ORDER:
        item = TARGET_BINDINGS[name]
        need(len(item["imports"]) == len(set(item["imports"])), "Duplicate target import")
        for child in item["imports"]:
            if child in TARGET_BINDINGS:
                need(child in prior, "Same-cohort predecessor is not earlier")
                edges.append({"predecessor": child, "dependent": name})
            else:
                need(child.startswith("P196.") and child in accepted,
                     "Every external direct import must be accepted")
                external_direct.add(child)
                visit(child)
        prior.add(name)
    need(edges == STAGING["same_cohort_edges"] and len(edges) == 16 and
         sorted(external_direct) == sorted(closure["external_direct_imports"]) and
         seen == names and sorted(seen) == STAGING["required_project_dependency_names"] and len(seen) == 203,
         "Exact actual203 closure or sixteen child-to-facade edges differ")
    for name in old["target_order"]:
        item = old["modules"][name]
        need(name in accepted and accepted[name]["source_sha256"] == item["sha256"],
             "Original Core8 accepted source differs")
    for item in list(old["modules"].values()) + old["evidence"] + old["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    for path, key in ((new["runner_path"], "runner_sha256"), (new["intake_path"], "intake_sha256"),
                      (new["utility_path"], "utility_sha256")):
        need(sha(regular(c["source_repo"], path)) == new[key], "Original control bytes changed")
    pinned(c["source_repo"], new["required_result_intake"])
    return {name: accepted[name] for name in sorted(seen)}

def prepare(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ORIGINAL646_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual646 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, plan = build_actual_specification(c)
    dependencies = validate_split32_plan(c, bundle, plan)
    prepared = [(TARGET_BINDINGS[name]["path"],
                 regular(bundle, "source/" + name.replace(".", "/") + ".lean"))
                for name in TARGET_ORDER]
    prepared += [(NEW_PLAN, regular(bundle, "proof_plan.json"))]
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted646/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 76, "Exact fresh write scope differs")
    need(all(not os.path.lexists(c["source_repo"] / relative(path)) for path, _ in prepared),
         "Refuse any unexpected pre-existing selected source or evidence path")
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
        "schema": "e8-d4-next028736-split32-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED, "initial_git_status": [],
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 20, "selected_endpoint_count": 20,
        "accepted_dependency_count": len(dependencies),
        "accepted_dependency_bindings": dependencies, "all_accepted_source_files_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invoked": False, "checker_invoked": False,
        "intake_main_invoked": False, "predicate_evaluated": False, "catalog_invoked": False,
        "git_mutation": False, "source_commit_or_context_created": False,
        "new_acceptance_claimed": False})
    checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original646 metadata changed while staging")
    return {"status": "SPLIT32_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 20, "printed_endpoints": 20, "required_project_dependencies": 203,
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
    need(record["schema"] == "e8-d4-next028736-split32-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed twenty-source split32 scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and record["initial_git_status"] == [] and
         record["selected_target_count"] == 20 and record["selected_endpoint_count"] == 20 and
         record["accepted_dependency_count"] == 203, "Source preservation or scope differs")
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
    dependencies = validate_split32_plan(c, bundle, plan)
    need(record["accepted_dependency_bindings"] == dependencies, "Required original pair metadata changed")
    expected_writes = [{"path": TARGET_BINDINGS[name]["path"], "sha256": TARGET_BINDINGS[name]["sha256"],
                        "bytes": TARGET_BINDINGS[name]["bytes"]} for name in TARGET_ORDER]
    expected_writes += [{"path": NEW_PLAN, "sha256": output["sha256"], "bytes": output["bytes"]}]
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
    prior = prior_phase(c, "prepare", "SPLIT32_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original646 changed before source freeze")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "next028736_split32_source_pins.json")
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
        "Preserve only next028736 sixteen32 children and four original128 facades over original646"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "next028736_split32_source.bundle"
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
    need(accepted_metadata(c) == ACCEPTED, "Original646 metadata changed during local freeze")
    result = {"schema": "e8-d4-next028736-split32-source-freeze-receipt-v1",
        "status": "SPLIT32_SOURCE_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "next028736_split32_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 20, "printed_endpoints": 20, "literal_modules": 0, "proof_modules": 20,
        "required_project_dependencies": 203, "accepted_input_pairs": 646,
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
        rec.update(status="FAILED_SPLIT32_SOURCE_PREPARATION_PRESERVED", error_type=type(error).__name__,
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




