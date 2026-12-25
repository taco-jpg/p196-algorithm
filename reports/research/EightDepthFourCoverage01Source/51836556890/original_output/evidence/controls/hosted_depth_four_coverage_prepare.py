#!/usr/bin/env python3
"""Restore original646 and freeze the exact one-module/two-endpoint DepthFourCoverage source.
The complete D4 h4 premise remains explicit. No compiler/checker, census, accepted-proof replay or intake main.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-depth-four-coverage-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-depth-four-coverage-source-prepare01.yml"
SCHEMA = "e8-depth-four-coverage-hosted-source-prepare-plan-v1"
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
C11 = "research/ci/e8_depth_four_coverage_source_prepare01_v1"
ACCEPTED = {
    "intake_receipt_sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
    "modules_sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
    "pairs": 646,
    "source_plan_sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_depth_four_coverage_source_prepare01_v1/STATIC_FILES.json",
    "sha256": "294daebd1073027a702d4c5accc2814800ac90b0ef66d4bec44c3467530f8975",
    "bytes": 8028
}
INPUT_CHECKPOINT = "research/checkpoints/e8-depth-four-coverage-source-prepare01"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-depth-four-coverage-source-prepare01",
    "static_inputs": {
        "path": "research/ci/e8_depth_four_coverage_source_prepare01_v1/STATIC_FILES.json",
        "sha256": "294daebd1073027a702d4c5accc2814800ac90b0ef66d4bec44c3467530f8975",
        "bytes": 8028
    },
    "source_branch": "e8-native-source/e8-depth-four-coverage01",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/depth_four_coverage01_source_pins.json",
    "source_module": {
        "module": "P196.NeutralNineCap.DepthFourCoverage",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthFourCoverage.lean",
        "sha256": "cf4244f3e8ce8d858185522c5c948f766d422c0d80a7719ffe9904793292a44b",
        "bytes": 4211,
        "imports": [
            "P196.NeutralNineCap.DepthThreeCoverage",
            "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource",
            "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
            "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
        ],
        "endpoints": [
            "NeutralNineCap.DepthFourCoverage.periodic_walk_covered",
            "NeutralNineCap.DepthFourCoverage.returning_prefix_in_kept"
        ],
        "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
        "definition_only": False,
        "new_mathematical_credit": True,
        "options": [
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxHeartbeats 3000000",
            "set_option maxRecDepth 1000"
        ],
        "source_scope": "Universal depth-four periodic-walk coverage and conditional retention for the SAME complete positive304*k physical return of width at least4. The complete h4 source-check premise remains explicit; no pending D4 leaf, retained-head property, cap existence or original196 conclusion is asserted."
    },
    "proof_plan": {
        "path": "research/checkpoints/e8-depth-four-coverage-source-prepare01/bundle/proof_plan.json",
        "sha256": "cb409fa0547071848e9df9b31320897f8d874ae0d8f51c72c0041cda4bce4db9",
        "bytes": 347328
    },
    "evidence_copies": [
        {
            "bundle_path": "original_source_packet/sources/P196/NeutralNineCap/DepthFourCoverage.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__sources__P196__NeutralNineCap__DepthFourCoverage.lean",
            "sha256": "cf4244f3e8ce8d858185522c5c948f766d422c0d80a7719ffe9904793292a44b",
            "bytes": 4211
        },
        {
            "bundle_path": "original_source_packet/CONTRACT.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__CONTRACT.json",
            "sha256": "65f12e6fd9734d50208f996f4c5c775623b4fcb80185054c0e75a019e46cba12",
            "bytes": 6456
        },
        {
            "bundle_path": "original_source_packet/DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__DEPENDENCIES.json",
            "sha256": "33f2f6a3a69ae431d63cb8c2519c284104dc0dd572a0677b70342d875f21fb78",
            "bytes": 434564
        },
        {
            "bundle_path": "original_source_packet/API_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__API_BINDINGS.json",
            "sha256": "71e79db6238a57bc362a476eac396b4c4d5104932ea150812dd9a523672a42e9",
            "bytes": 18803
        },
        {
            "bundle_path": "original_source_packet/AUTHOR_STATIC_CHECKS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__AUTHOR_STATIC_CHECKS.json",
            "sha256": "89f8657827b34807e8c81ffe47e6a0ed17ceb911467f9f6de993c2e686e6f119",
            "bytes": 4505
        },
        {
            "bundle_path": "original_source_packet/MATHEMATICAL_AUDIT.md",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__MATHEMATICAL_AUDIT.md",
            "sha256": "1db93765dec966ca5eb9f0bae91b6be2d9e32f68012d847badc66e30570af418",
            "bytes": 8747
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/PackedRankData.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__PackedRankData.lean",
            "sha256": "90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9",
            "bytes": 3088
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDepthTwoProduction.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkDepthTwoProduction.lean",
            "sha256": "556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4",
            "bytes": 4684
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/RangeAssemblies/DepthTwoRetained.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__RangeAssemblies__DepthTwoRetained.lean",
            "sha256": "95a0e860e82aaa30c55b5068d90572da890d15520595cd7b682bdffc1a24779d",
            "bytes": 33092
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/RangeAssemblies/DepthTwoSource.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__RangeAssemblies__DepthTwoSource.lean",
            "sha256": "5a1d6b4cd9e1c0aee4636c48c3a193fcbec1347104b24b5aee4060a2f7762e91",
            "bytes": 1607
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/RangeAssemblies/DepthThreeSource.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__RangeAssemblies__DepthThreeSource.lean",
            "sha256": "a6b30a6e785e7fab1be6c9826b918f360f20306de390cf63e401ac48e7a7c012",
            "bytes": 4044
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/DepthThreeCoverage.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__DepthThreeCoverage.lean",
            "sha256": "92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826",
            "bytes": 2095
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth3.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkDepthChainProduction__Depth3.lean",
            "sha256": "8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4",
            "bytes": 3648
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth4.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkDepthChainProduction__Depth4.lean",
            "sha256": "100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7",
            "bytes": 2808
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDomainHierarchy.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkDomainHierarchy.lean",
            "sha256": "7da101d49e240033810b2bf6c483ff1491acd3bf3148ff588c4041d7ccb00a54",
            "bytes": 4755
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkHeadRigidityAssembly.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkHeadRigidityAssembly.lean",
            "sha256": "24aa337e7a60931a972ff41663d26c3bd38448257af522d70d6ae26f382af317",
            "bytes": 5471
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/CertifiedKeptRank.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__CertifiedKeptRank.lean",
            "sha256": "a0abf0944e515e755a414d360d7cc7e47564ce8b5b13963005f1e4059221c12d",
            "bytes": 2011
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/FiniteRankCertificate.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__FiniteRankCertificate.lean",
            "sha256": "c0ccf8eb84bbf526b1d258bb0108e76b5971c142124f1fadcc95af1c75e68997",
            "bytes": 4844
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkFiniteCertificate.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkFiniteCertificate.lean",
            "sha256": "94a394d3abedf1f5bde2039b3e55e282c02613114e8f2a63169f2db540831e91",
            "bytes": 4552
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkPrefixReturn.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkPrefixReturn.lean",
            "sha256": "8d1b8670e4026ec80ba6a77670fccb326f3e5e214b3f79d92f91c6511f639033",
            "bytes": 6514
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkPrefixCertificateWalk.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkPrefixCertificateWalk.lean",
            "sha256": "f8396f1222eeee658c34f7c3bb811b8422a80d864ee85eafa50d9e9da8a17023",
            "bytes": 4890
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkGuardedHeadRank.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkGuardedHeadRank.lean",
            "sha256": "5550dcff39f30a5e783596237febeb552657d4c1cca684f8487b483424c45466",
            "bytes": 4534
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/PeriodicCapGluing/First228.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__PeriodicCapGluing__First228.lean",
            "sha256": "f9bb9c88ba66c01f3d59d85a5bf29affef5f76517ab4b7e454c74e2bc7ddd935",
            "bytes": 3685
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/PeriodicCapGluing/Interface.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__PeriodicCapGluing__Interface.lean",
            "sha256": "26922e6ff7e9f57b3132914fc1f86f6ccac47b9f91edb1e69ce45e75998adfa3",
            "bytes": 3897
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/PeriodicCapGluing/Core.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__PeriodicCapGluing__Core.lean",
            "sha256": "bb347441cc0cb0b1da3cd1eb2bb14dafc20d2b03a726da10f7c73c51eccaf890",
            "bytes": 15104
        },
        {
            "bundle_path": "original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkWidth.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__accepted_api__sources__P196__NeutralNineCap__EightBulkWidth.lean",
            "sha256": "e13b55c3d75ef0110aba7080a57ad7a482f74d620cc4b897dfdc272c1e3fe4e7",
            "bytes": 3998
        },
        {
            "bundle_path": "original_source_packet/SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/original_source_packet__SOURCE_PACKET.json",
            "sha256": "2296fdf8e2c7ecd542bf8511ca764b58e23d5fc58e50774ccaabc4764e255f61",
            "bytes": 8918
        },
        {
            "bundle_path": "reviews/source_review.frontier_audit.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/reviews__source_review.frontier_audit.json",
            "sha256": "241e9cdd5a1e190e4dd24c51f5e5b0086ee6945de5a35c3422ace3bf71f69acc",
            "bytes": 7998
        },
        {
            "bundle_path": "reviews/STATIC_SOURCE_API_CHECKS.frontier_audit.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/reviews__STATIC_SOURCE_API_CHECKS.frontier_audit.json",
            "sha256": "6e22a067aa77a7dba53fee52feff3fca8eb654a7e6bebce573ef1e644c43fafa",
            "bytes": 155034
        },
        {
            "bundle_path": "dependencies/ORIGINAL600_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/dependencies__ORIGINAL600_BINDINGS.json",
            "sha256": "8d4369ba48f265f7e6c288d764d31298b1395e7f627bfc38a0af42feb95952c6",
            "bytes": 1938511
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/actual_accepted_input_source_pins.json",
            "sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad",
            "bytes": 6606
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/actual_accepted_input_receipt.json",
            "sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
            "bytes": 556394
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1/actual_accepted_input_modules.json",
            "sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
            "bytes": 1925556
        }
    ],
    "required_project_dependency_count": 600,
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
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source000000Count000064",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source000064Count000256",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source000320Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source001344Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source002368Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source003392Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source004416Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source005440Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source006464Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source007488Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source008512Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source009536Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source010560Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source011584Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source012608Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source013632Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source014656Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source015680Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source016704Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source017728Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source018752Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source019776Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source020800Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source021824Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source022848Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source023872Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source024896Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source025920Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source026944Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source027968Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source028992Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source030016Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source031040Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source032064Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source033088Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source034112Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source035136Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source036160Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source037184Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source038208Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source039232Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source040256Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source041280Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source042304Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source043328Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source044352Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source045376Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source046400Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source047424Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source048448Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source049472Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source050496Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source051520Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source052544Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source053568Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source054592Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source055616Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source056640Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source057664Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source058688Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source059712Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source060736Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source061760Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source062784Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source063808Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source064832Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source065856Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source066880Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source067904Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source068928Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source069952Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source070976Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source072000Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source073024Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source074048Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source075072Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source076096Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source077120Count001024",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source078144Count000564",
        "P196.NeutralNineCap.DepthChainProduction.Depth3.Source078708Count000256",
        "P196.NeutralNineCap.DepthThreeCoverage",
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
        "P196.NeutralNineCap.DepthTwoProduction.Source000000Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source000064Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source000320Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source000576Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source000832Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source001088Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source001152Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source001408Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source001664Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source001920Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source002176Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source002432Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source002496Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source002752Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source003008Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source003264Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source003520Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source003776Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source004032Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source004288Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source004544Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source004800Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source005056Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source005312Count000128",
        "P196.NeutralNineCap.DepthTwoProduction.Source005440Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source005504Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source005760Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source006016Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source006272Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source006528Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source006784Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source007040Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source007296Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source007552Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source007808Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source008064Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source008320Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source008576Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source008832Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source009088Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source009344Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source009600Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source009856Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source010112Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source010368Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source010624Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source010880Count000128",
        "P196.NeutralNineCap.DepthTwoProduction.Source011008Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source011264Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source011520Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source011776Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source012032Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source012288Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source012544Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source012800Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source013056Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source013312Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source013568Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source013824Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source014080Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source014336Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source014592Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source014848Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source015104Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source015360Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source015616Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source015872Count000192",
        "P196.NeutralNineCap.DepthTwoProduction.Source016064Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source016128Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source016384Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source016640Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source017664Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source018688Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source019712Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source020736Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source021760Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source022784Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source023808Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source024832Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source025856Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source026880Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source027904Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source028928Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source029952Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source030976Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source032000Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source033024Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source034048Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source035072Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source036096Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source037120Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source038144Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source039168Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source040192Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source041216Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source042240Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source043264Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source044288Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source045312Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source046336Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source047360Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source048384Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source049408Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source050432Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source051456Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source052480Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source053504Count000896",
        "P196.NeutralNineCap.DepthTwoProduction.Source054400Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source054464Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source055488Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source056512Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source057536Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source058560Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source059584Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source060608Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source061632Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source062656Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source063680Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source064704Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source065728Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source066752Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source067776Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source068800Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source069824Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source070848Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source071872Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source072896Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source073920Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source074944Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source075968Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source076992Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source078016Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source079040Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source080064Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source081088Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source082112Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source083136Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source084160Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source085184Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source086208Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source087232Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source088256Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source089280Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source090304Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source091328Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source092352Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source093376Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source094400Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source095424Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source096448Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source097472Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source098496Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source099520Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source100544Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source101568Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source102592Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source103616Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source104640Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source105664Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source106688Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source107712Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source108736Count000768",
        "P196.NeutralNineCap.DepthTwoProduction.Source109504Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source109568Count000256",
        "P196.NeutralNineCap.DepthTwoProduction.Source109824Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source109888Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source110912Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source111936Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source112960Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source113984Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source115008Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source116032Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source117056Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source118080Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source119104Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source120128Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source121152Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source122176Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source123200Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source124224Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source125248Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source126272Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source127296Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source128320Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source129344Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source130368Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source131392Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source132416Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source133440Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source134464Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source135488Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source136512Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source137536Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source138560Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source139584Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source140608Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source141632Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source142656Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source143680Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source144704Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source145728Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source146752Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source147776Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source148800Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source149824Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source150848Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source151872Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source152896Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source153920Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source154944Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source155968Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source156992Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source158016Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source159040Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source160064Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source161088Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source162112Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source163136Count000960",
        "P196.NeutralNineCap.DepthTwoProduction.Source164096Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source164160Count000960",
        "P196.NeutralNineCap.DepthTwoProduction.Source165120Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source165184Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source166208Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source167232Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source168256Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source169280Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source170304Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source171328Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source172352Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source173376Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source174400Count000960",
        "P196.NeutralNineCap.DepthTwoProduction.Source175360Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source175424Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source176448Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source177472Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source178496Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source179520Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source180544Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source181568Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source182592Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source183616Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source184640Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source185664Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source186688Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source187712Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source188736Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source189760Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source190784Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source191808Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source192832Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source193856Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source194880Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source195904Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source196928Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source197952Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source198976Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source200000Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source201024Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source202048Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source203072Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source204096Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source205120Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source206144Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source207168Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source208192Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source209216Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source210240Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source211264Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source212288Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source213312Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source214336Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source215360Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source216384Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source217408Count001024",
        "P196.NeutralNineCap.DepthTwoProduction.Source218432Count000448",
        "P196.NeutralNineCap.DepthTwoProduction.Source218880Count000064",
        "P196.NeutralNineCap.DepthTwoProduction.Source218944Count000544",
        "P196.NeutralNineCap.EightBulkBaseDomain",
        "P196.NeutralNineCap.EightBulkBaseDomainCache",
        "P196.NeutralNineCap.EightBulkBaseRawCache",
        "P196.NeutralNineCap.EightBulkCanonicalDomain",
        "P196.NeutralNineCap.EightBulkCutPeriod",
        "P196.NeutralNineCap.EightBulkCuts",
        "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3",
        "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4",
        "P196.NeutralNineCap.EightBulkDepthTwoProduction",
        "P196.NeutralNineCap.EightBulkDomainHierarchy",
        "P196.NeutralNineCap.EightBulkFiniteCertificate",
        "P196.NeutralNineCap.EightBulkFrameCache",
        "P196.NeutralNineCap.EightBulkLiftedRawCache",
        "P196.NeutralNineCap.EightBulkMass",
        "P196.NeutralNineCap.EightBulkPeriod",
        "P196.NeutralNineCap.EightBulkPeriodicPrefixErasure",
        "P196.NeutralNineCap.EightBulkPrefixCertificateWalk",
        "P196.NeutralNineCap.EightBulkPrefixLift",
        "P196.NeutralNineCap.EightBulkPrefixReturn",
        "P196.NeutralNineCap.EightBulkRawCachePilot",
        "P196.NeutralNineCap.EightBulkRawSnoc",
        "P196.NeutralNineCap.EightBulkRetainedTreeDomain",
        "P196.NeutralNineCap.EightBulkRotation",
        "P196.NeutralNineCap.EightBulkTwoColumnGraph",
        "P196.NeutralNineCap.EightBulkWidth",
        "P196.NeutralNineCap.FrontierZeroCycle",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000000",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000001",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000002",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000003",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource.Grouped.L000G000004",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000000",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000001",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000002",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000003",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000004",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000005",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000006",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000007",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000008",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000009",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000010",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000011",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000012",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000013",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000014",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000015",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000016",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000017",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000000",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000001",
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
        "P196.UniformCapAccounting.Charge",
        "P196.UniformCapGluing.Collar",
        "P196.UniformCapGluing.Core",
        "P196.UniformCapGluing.First228",
        "P196.UniformCapGluing.Right114",
        "P196.UniformCapGluing.SixChecker",
        "P196.V3JunctionClosure.Phases",
        "P196.V3JunctionClosure.Step"
    ],
    "original600_binding": {
        "path": "bundle/dependencies/ORIGINAL600_BINDINGS.json",
        "sha256": "8d4369ba48f265f7e6c288d764d31298b1395e7f627bfc38a0af42feb95952c6",
        "bytes": 1938511
    },
    "target_count": 1,
    "printed_endpoints": 2,
    "original_bundle_members": 32,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_packet": {
        "path": "original_source_packet/SOURCE_PACKET.json",
        "git_blob": "8d58ad6d2c08fe0f8a16dfc93ba6846bb54b20e1",
        "sha256": "2296fdf8e2c7ecd542bf8511ca764b58e23d5fc58e50774ccaabc4764e255f61",
        "bytes": 8918
    },
    "source_contract": {
        "path": "original_source_packet/CONTRACT.json",
        "sha256": "65f12e6fd9734d50208f996f4c5c775623b4fcb80185054c0e75a019e46cba12",
        "bytes": 6456
    },
    "source_peer": {
        "path": "reviews/source_review.frontier_audit.json",
        "git_blob": "00ee2ee144ec3717132b1b03c532404fe874c85c",
        "sha256": "241e9cdd5a1e190e4dd24c51f5e5b0086ee6945de5a35c3422ace3bf71f69acc",
        "bytes": 7998,
        "status": "PASS_SOURCE_API_REVIEW_ONLY_UNCOMPILED"
    },
    "whole_accepted_input_pairs": 646,
    "pending_source_dependencies": [],
    "complete_D4_premise_explicit": True
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/source/P196/NeutralNineCap/DepthFourCoverage.lean",
        "sha256": "cf4244f3e8ce8d858185522c5c948f766d422c0d80a7719ffe9904793292a44b",
        "bytes": 4211
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "cb409fa0547071848e9df9b31320897f8d874ae0d8f51c72c0041cda4bce4db9",
        "bytes": 347328
    },
    {
        "path": "bundle/original_source_packet/sources/P196/NeutralNineCap/DepthFourCoverage.lean",
        "sha256": "cf4244f3e8ce8d858185522c5c948f766d422c0d80a7719ffe9904793292a44b",
        "bytes": 4211
    },
    {
        "path": "bundle/original_source_packet/CONTRACT.json",
        "sha256": "65f12e6fd9734d50208f996f4c5c775623b4fcb80185054c0e75a019e46cba12",
        "bytes": 6456
    },
    {
        "path": "bundle/original_source_packet/DEPENDENCIES.json",
        "sha256": "33f2f6a3a69ae431d63cb8c2519c284104dc0dd572a0677b70342d875f21fb78",
        "bytes": 434564
    },
    {
        "path": "bundle/original_source_packet/API_BINDINGS.json",
        "sha256": "71e79db6238a57bc362a476eac396b4c4d5104932ea150812dd9a523672a42e9",
        "bytes": 18803
    },
    {
        "path": "bundle/original_source_packet/AUTHOR_STATIC_CHECKS.json",
        "sha256": "89f8657827b34807e8c81ffe47e6a0ed17ceb911467f9f6de993c2e686e6f119",
        "bytes": 4505
    },
    {
        "path": "bundle/original_source_packet/MATHEMATICAL_AUDIT.md",
        "sha256": "1db93765dec966ca5eb9f0bae91b6be2d9e32f68012d847badc66e30570af418",
        "bytes": 8747
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/PackedRankData.lean",
        "sha256": "90d0df45f4b8c8bdbd1858bb5a874bf56c3d62d8627c45b85238a337f03ccdc9",
        "bytes": 3088
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDepthTwoProduction.lean",
        "sha256": "556a4bf505cd3932eebf7f9c3642466615f3d6b9279a9f2cbf6fad6eaccfedc4",
        "bytes": 4684
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/RangeAssemblies/DepthTwoRetained.lean",
        "sha256": "95a0e860e82aaa30c55b5068d90572da890d15520595cd7b682bdffc1a24779d",
        "bytes": 33092
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/RangeAssemblies/DepthTwoSource.lean",
        "sha256": "5a1d6b4cd9e1c0aee4636c48c3a193fcbec1347104b24b5aee4060a2f7762e91",
        "bytes": 1607
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/RangeAssemblies/DepthThreeSource.lean",
        "sha256": "a6b30a6e785e7fab1be6c9826b918f360f20306de390cf63e401ac48e7a7c012",
        "bytes": 4044
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/DepthThreeCoverage.lean",
        "sha256": "92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826",
        "bytes": 2095
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth3.lean",
        "sha256": "8fad50294bb2d515c5ee19a22b3d89be8beef2a9365893bca960ddc37c5622f4",
        "bytes": 3648
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDepthChainProduction/Depth4.lean",
        "sha256": "100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7",
        "bytes": 2808
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkDomainHierarchy.lean",
        "sha256": "7da101d49e240033810b2bf6c483ff1491acd3bf3148ff588c4041d7ccb00a54",
        "bytes": 4755
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkHeadRigidityAssembly.lean",
        "sha256": "24aa337e7a60931a972ff41663d26c3bd38448257af522d70d6ae26f382af317",
        "bytes": 5471
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/CertifiedKeptRank.lean",
        "sha256": "a0abf0944e515e755a414d360d7cc7e47564ce8b5b13963005f1e4059221c12d",
        "bytes": 2011
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/FiniteRankCertificate.lean",
        "sha256": "c0ccf8eb84bbf526b1d258bb0108e76b5971c142124f1fadcc95af1c75e68997",
        "bytes": 4844
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkFiniteCertificate.lean",
        "sha256": "94a394d3abedf1f5bde2039b3e55e282c02613114e8f2a63169f2db540831e91",
        "bytes": 4552
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkPrefixReturn.lean",
        "sha256": "8d1b8670e4026ec80ba6a77670fccb326f3e5e214b3f79d92f91c6511f639033",
        "bytes": 6514
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkPrefixCertificateWalk.lean",
        "sha256": "f8396f1222eeee658c34f7c3bb811b8422a80d864ee85eafa50d9e9da8a17023",
        "bytes": 4890
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkGuardedHeadRank.lean",
        "sha256": "5550dcff39f30a5e783596237febeb552657d4c1cca684f8487b483424c45466",
        "bytes": 4534
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/PeriodicCapGluing/First228.lean",
        "sha256": "f9bb9c88ba66c01f3d59d85a5bf29affef5f76517ab4b7e454c74e2bc7ddd935",
        "bytes": 3685
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/PeriodicCapGluing/Interface.lean",
        "sha256": "26922e6ff7e9f57b3132914fc1f86f6ccac47b9f91edb1e69ce45e75998adfa3",
        "bytes": 3897
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/PeriodicCapGluing/Core.lean",
        "sha256": "bb347441cc0cb0b1da3cd1eb2bb14dafc20d2b03a726da10f7c73c51eccaf890",
        "bytes": 15104
    },
    {
        "path": "bundle/original_source_packet/accepted_api/sources/P196/NeutralNineCap/EightBulkWidth.lean",
        "sha256": "e13b55c3d75ef0110aba7080a57ad7a482f74d620cc4b897dfdc272c1e3fe4e7",
        "bytes": 3998
    },
    {
        "path": "bundle/original_source_packet/SOURCE_PACKET.json",
        "sha256": "2296fdf8e2c7ecd542bf8511ca764b58e23d5fc58e50774ccaabc4764e255f61",
        "bytes": 8918
    },
    {
        "path": "bundle/reviews/source_review.frontier_audit.json",
        "sha256": "241e9cdd5a1e190e4dd24c51f5e5b0086ee6945de5a35c3422ace3bf71f69acc",
        "bytes": 7998
    },
    {
        "path": "bundle/reviews/STATIC_SOURCE_API_CHECKS.frontier_audit.json",
        "sha256": "6e22a067aa77a7dba53fee52feff3fca8eb654a7e6bebce573ef1e644c43fafa",
        "bytes": 155034
    },
    {
        "path": "bundle/dependencies/ORIGINAL600_BINDINGS.json",
        "sha256": "8d4369ba48f265f7e6c288d764d31298b1395e7f627bfc38a0af42feb95952c6",
        "bytes": 1938511
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/depth_four_coverage01_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/depth_four_coverage_from646_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-depth-four-coverage01"
COHORT_ID = "depthfourcoverage01"
TARGET_MODULE = "P196.NeutralNineCap.DepthFourCoverage"
TARGET_BINDING = {
    "module": "P196.NeutralNineCap.DepthFourCoverage",
    "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/DepthFourCoverage.lean",
    "sha256": "cf4244f3e8ce8d858185522c5c948f766d422c0d80a7719ffe9904793292a44b",
    "bytes": 4211,
    "imports": [
        "P196.NeutralNineCap.DepthThreeCoverage",
        "P196.NeutralNineCap.RangeAssemblies.DepthThreeSource",
        "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained",
        "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
    ],
    "endpoints": [
        "NeutralNineCap.DepthFourCoverage.periodic_walk_covered",
        "NeutralNineCap.DepthFourCoverage.returning_prefix_in_kept"
    ],
    "classification": "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",
    "definition_only": False,
    "new_mathematical_credit": True,
    "options": [
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxHeartbeats 3000000",
        "set_option maxRecDepth 1000"
    ],
    "source_scope": "Universal depth-four periodic-walk coverage and conditional retention for the SAME complete positive304*k physical return of width at least4. The complete h4 source-check premise remains explicit; no pending D4 leaf, retained-head property, cap existence or original196 conclusion is asserted."
}
EXPECTED_COUNTS = {
    "modules": 1,
    "restoration_modules": 0,
    "new_proof_modules": 1,
    "literal_data_modules": 0,
    "printed_endpoints": 2,
    "restored_endpoints": 0,
    "new_endpoints": 2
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
    "proof_modules": 1,
    "printed_endpoints": 2,
    "accepted_dependency_count": 600,
    "preserves_same_common_clock_and_positive304k_period": True,
    "preserves_all_original_physical_guards_and_closing_edge": True,
    "complete_D4_h4_premise_explicit": True,
    "complete_D4_certificate_proved": False,
    "pending_D4_leaf_imports": 0,
    "retained_head_property_proved": False,
    "physical_return_constructed": False,
    "physical_return_exclusion_proved": False,
    "HeadRigid7_proved": False,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED"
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
        need(repo == controls / "e8-depth-four-coverage-source", "Unexpected nested source checkout")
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
    need(p["runner"]["path"] == C11 + "/hosted_depth_four_coverage_prepare.py", "Runner publication path changed")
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
         os.environ.get("GITHUB_JOB") == "depth-four-coverage-source-prepare", "Wrong workflow event or job")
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
    need(manifest["schema"] == "e8-depth-four-coverage-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 32 and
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
         sorted(expected, key=lambda item: item["path"]), "Exact thirty-two-input copy readback differs")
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
def validate_coverage_plan(c, bundle, new):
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
               "source_restoration_policy", "evidence", "depth_four_coverage_staging"}
    need(all(old.get(k) == new.get(k) for k in set(old) | set(new) if k not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == [TARGET_MODULE] and new["modules"] == {TARGET_MODULE: TARGET_BINDING} and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the unchanged single Coverage target and two endpoints are allowed")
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
    stage = new["depth_four_coverage_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 600 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_source_dependencies"] == [] and
         stage["complete_D4_h4_premise_explicit"] is True and
         stage["complete_D4_certificate_proved"] is False and
         stage["retained_head_property_proved"] is False and
         stage["physical_return_constructed"] is False,
         "Current conditional source or dependency binding differs")
    source_path = regular(bundle, "source/" + TARGET_MODULE.replace(".", "/") + ".lean")
    need(sha(source_path) == TARGET_BINDING["sha256"] and
         source_path.stat().st_size == TARGET_BINDING["bytes"], "Coverage source bytes differ")
    text = source_path.read_text(encoding="utf-8")
    need(re.findall(r"^import (\S+)$", text, re.M) == TARGET_BINDING["imports"],
         "Source imports differ")
    need(re.findall(r"^set_option .+$", text, re.M) == TARGET_BINDING["options"],
         "Source options differ")
    need(re.findall(r"^namespace (\S+)$", text, re.M) == [TARGET_MODULE.removeprefix("P196.")],
         "Expected one module namespace")
    scoped_endpoints(text, TARGET_BINDING["endpoints"], False)
    need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
         "Unacceptable source token")
    review = read_json(regular(bundle, STAGING["source_peer"]["path"]))
    need(review["schema"] == "e8-depth-four-physical-coverage-independent-source-api-review-v1" and
         review["status"] == "PASS_SOURCE_API_REVIEW_ONLY_UNCOMPILED" and
         review["blocker"] is None and review["source_changed_by_reviewer"] is False and
         review["source"]["module"] == TARGET_MODULE and
         review["source"]["sha256"] == TARGET_BINDING["sha256"] and
         review["source"]["bytes"] == TARGET_BINDING["bytes"] and
         review["source_packet"]["git_blob"] == STAGING["source_packet"]["git_blob"],
         "Independent source/API review differs")
    packet = read_json(regular(bundle, STAGING["source_packet"]["path"]))
    need(packet["source"] == review["source"] and packet["endpoints"] == TARGET_BINDING["endpoints"] and
         packet["required_import_count"] == 600 and packet["pending_D4_leaf_imports"] == 0,
         "Original closed source packet differs")
    contract = read_json(regular(bundle, STAGING["source_contract"]["path"]))
    need(contract["source"] == packet["source"] and
         contract["mathematical_result"]["complete_D4_premise_proved_here"] is False and
         contract["mathematical_result"]["physical_return_constructed"] is False and
         contract["mathematical_result"]["final_head_rigidity_proved"] is False,
         "Conditional complete h4 premise or mathematical scope changed")
    accepted = read_json(regular(c["root"], "accepted646/intake/modules.json"))
    need(len(accepted) == 646 and TARGET_MODULE not in accepted, "Accepted target repetition")
    original600 = read_json(regular(bundle, "dependencies/ORIGINAL600_BINDINGS.json"))
    need(original600["schema"] == "e8-depth-four-coverage-original600-bindings-v1" and
         original600["project_dependency_pairs"] == len(original600["records"]) == 600 and
         original600["pending_D4_leaf_imports"] == [] and
         original600["direct_imports"] == TARGET_BINDING["imports"],
         "Original600 dependency metadata scope changed")
    names = set()
    for original in original600["records"]:
        name = original["module"]
        need(name not in names and name in accepted, "Duplicate or missing original dependency")
        names.add(name)
        need(accepted[name] == {key: value for key, value in original.items() if key != "module"},
             "Inherited original dependency record changed: " + name)
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual646")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    for child in TARGET_BINDING["imports"]:
        need(child.startswith("P196.") and child in accepted, "Every direct import must be accepted")
        visit(child)
    need(seen == names and sorted(seen) == STAGING["required_project_dependency_names"] and
         len(seen) == 600, "Exact actual600-module import closure differs")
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
    dependencies = validate_coverage_plan(c, bundle, plan)
    prepared = [(TARGET_BINDING["path"],
                 regular(bundle, "source/" + TARGET_MODULE.replace(".", "/") + ".lean")),
                (NEW_PLAN, regular(bundle, "proof_plan.json"))]
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted646/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 35, "Exact fresh write scope differs")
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
        "schema": "e8-depth-four-coverage-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED, "initial_git_status": [],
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
    need(accepted_metadata(c) == ACCEPTED, "Original646 metadata changed while staging")
    return {"status": "COVERAGE_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 1, "printed_endpoints": 2, "required_project_dependencies": 600,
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
    need(record["schema"] == "e8-depth-four-coverage-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed Coverage scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and record["initial_git_status"] == [] and
         record["selected_target_count"] == 1 and record["selected_endpoint_count"] == 2 and
         record["accepted_dependency_count"] == 600, "Source preservation or scope differs")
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
    dependencies = validate_coverage_plan(c, bundle, plan)
    need(record["accepted_dependency_bindings"] == dependencies, "Required original pair metadata changed")
    expected_writes = [{"path": TARGET_BINDING["path"], "sha256": TARGET_BINDING["sha256"],
                        "bytes": TARGET_BINDING["bytes"]},
                       {"path": NEW_PLAN, "sha256": output["sha256"], "bytes": output["bytes"]}]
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
    need({name for name in writes if name.startswith(SOURCE_PREFIX + "/")} == {TARGET_BINDING["path"]},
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
    prior = prior_phase(c, "prepare", "COVERAGE_STAGED_SOURCE_ONLY_NOT_COMPILED")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "depth_four_coverage_source_pins.json")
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
        "Preserve unchanged conditional DepthFourCoverage over original accepted646"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "depth_four_coverage_source.bundle"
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
    result = {"schema": "e8-depth-four-coverage-source-freeze-receipt-v1",
        "status": "COVERAGE_SOURCE_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "depth_four_coverage_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 1, "printed_endpoints": 2, "literal_modules": 0, "proof_modules": 1,
        "required_project_dependencies": 600, "accepted_input_pairs": 646,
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
        rec.update(status="FAILED_COVERAGE_SOURCE_PREPARATION_PRESERVED", error_type=type(error).__name__,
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




