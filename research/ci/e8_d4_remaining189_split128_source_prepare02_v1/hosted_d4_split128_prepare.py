#!/usr/bin/env python3
"""Restore original646 and freeze fixed remaining189 cohort02: 288 split128 D4 sources.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-d4-remaining189-split128-source-prepare02"
WORKFLOW = ".github/workflows/research-e8-d4-remaining189-split128-source-prepare02.yml"
SCHEMA = "e8-d4-remaining189-split128-hosted-source-prepare-plan-v1"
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
C11 = "research/ci/e8_d4_remaining189_split128_source_prepare02_v1"
ACCEPTED = {
    "intake_receipt_sha256": "71728843deeea6730cc52bf78c18f64afef487a324ba2255389dd407eb267102",
    "modules_sha256": "5d60b94a33f81531c879fd3e0064c3c47c2feb2ae2fe542a2ddad5143d7361d6",
    "pairs": 646,
    "source_plan_sha256": "6399ea4083e53d412c4637b24c0874afeb6237f0dcd262c5e324f7fbdccbdaad"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_d4_remaining189_split128_source_prepare02_v1/STATIC_FILES.json",
    "sha256": "db39eca8d74ee1813997ca1fe2a6e23a3bdf9c7c4853f299e1814c05c53df444",
    "bytes": 134731
}
INPUT_CHECKPOINT = "research/checkpoints/e8-d4-remaining189-split128-hosted-source-prepare-v1/cohorts/cohort02"
STAGER = "0b2fd8906f9834d77e88fe632da2eb280cb7ad6be8145d51509a4e05560935f1"
STAGER_BINDING = {
    "path": "research/checkpoints/e8-d4-remaining189-split128-hosted-source-prepare-v1/cohorts/cohort02/stager/source/stage_d4_split128_sources.py",
    "sha256": "0b2fd8906f9834d77e88fe632da2eb280cb7ad6be8145d51509a4e05560935f1",
    "bytes": 81546
}
SPECIFICATION = {
    "path": "research/checkpoints/e8-d4-remaining189-split128-hosted-source-prepare-v1/cohorts/cohort02/bundle/specification.json",
    "sha256": "0abce91b6447b0d69b18ef1fe45cff1b7f1e54814a0f3f499fd5f1d882bdbf0c",
    "bytes": 202246
}
STAGING = {
    "input_checkpoint_commit": "ee4058e04ef098cfceb5a86a9261ce3aad5926fd",
    "input_checkpoint_prefix": "research/checkpoints/e8-d4-remaining189-split128-hosted-source-prepare-v1/cohorts/cohort02",
    "static_inputs": {
        "path": "research/ci/e8_d4_remaining189_split128_source_prepare02_v1/STATIC_FILES.json",
        "sha256": "db39eca8d74ee1813997ca1fe2a6e23a3bdf9c7c4853f299e1814c05c53df444",
        "bytes": 134731
    },
    "stager": {
        "path": "research/checkpoints/e8-d4-remaining189-split128-hosted-source-prepare-v1/cohorts/cohort02/stager/source/stage_d4_split128_sources.py",
        "sha256": "0b2fd8906f9834d77e88fe632da2eb280cb7ad6be8145d51509a4e05560935f1",
        "bytes": 81546
    },
    "specification": {
        "path": "research/checkpoints/e8-d4-remaining189-split128-hosted-source-prepare-v1/cohorts/cohort02/bundle/specification.json",
        "sha256": "0abce91b6447b0d69b18ef1fe45cff1b7f1e54814a0f3f499fd5f1d882bdbf0c",
        "bytes": 202246
    },
    "source_branch": "e8-native-source/e8-d4-remaining189-split128-02",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/e8-d4-remaining189-split128-02_source_pins.json",
    "cohort": {
        "id": "e8-d4-remaining189-split128-02",
        "branch": "e8-native-source/e8-d4-remaining189-split128-02",
        "output_plan_path": "research/ci/e8_prefix_certificate_recovery/e8-d4-remaining189-split128-02_source_pins.json",
        "d3_modules": [],
        "d4_modules": [
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058176Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058304Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source057408Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058432Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058560Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058688Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058816Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058944Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059072Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059200Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059328Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source058432Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059456Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059584Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059712Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059840Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059968Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060096Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060224Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060352Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source059456Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060480Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060608Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060736Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060864Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060992Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061120Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061248Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061376Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061504Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061632Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061760Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061888Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062016Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062144Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062272Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062400Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source061504Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062528Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062656Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062784Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062912Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063040Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063168Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063296Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063424Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source062528Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063552Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063680Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063808Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063936Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064064Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064192Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064320Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064448Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064576Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064704Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064832Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064960Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065088Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065216Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065344Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065472Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source064576Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065600Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065728Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065856Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065984Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066112Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066240Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066368Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066496Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source065600Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066624Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066752Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066880Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067008Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067136Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067264Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067392Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067520Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source066624Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067648Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067776Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067904Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068032Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068160Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068288Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068416Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068544Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source067648Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068672Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068800Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068928Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069056Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069184Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069312Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069440Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069568Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source068672Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069696Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069824Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069952Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070080Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070208Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070336Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070464Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070592Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source069696Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070720Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070848Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070976Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071104Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071232Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071360Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071488Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071616Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source070720Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071744Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071872Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072000Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072128Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072256Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072384Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072512Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072640Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source071744Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072768Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072896Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073024Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073152Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073280Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source072768Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074176Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074304Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074432Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074560Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074688Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source073792Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074816Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074944Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075072Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075200Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075328Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075456Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075584Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075712Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source074816Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075840Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075968Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076096Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076224Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076352Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076480Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076608Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076736Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source075840Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076864Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076992Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077120Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077248Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077376Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077504Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077632Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077760Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source076864Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077888Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078016Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078144Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078272Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078400Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078528Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078656Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078784Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source077888Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078912Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079040Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079168Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079296Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079424Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079552Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079680Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079808Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source078912Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079936Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080064Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080192Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080320Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080448Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080576Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080704Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080832Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source079936Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080960Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081088Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081216Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081344Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081472Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081600Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081728Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081856Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source080960Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081984Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082112Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082240Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082368Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082496Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082624Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082752Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082880Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source081984Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083008Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083136Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083264Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083392Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083520Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083648Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083776Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083904Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source083008Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084032Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084160Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084288Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084416Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084544Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084672Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084800Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084928Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source084032Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085056Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085184Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085312Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085440Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085568Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085696Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085824Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085952Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source085056Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086080Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086208Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086336Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086464Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086592Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086720Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086848Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086976Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source086080Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087104Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087232Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087360Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087488Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087616Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087744Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087872Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088000Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source087104Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088128Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088256Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088384Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088512Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088640Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088768Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088896Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089024Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source088128Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089152Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089280Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source090048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source089152Count001024"
        ],
        "target_order": [
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058176Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058304Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source057408Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058432Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058560Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058688Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058816Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058944Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059072Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059200Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059328Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source058432Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059456Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059584Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059712Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059840Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059968Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060096Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060224Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060352Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source059456Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060480Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060608Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060736Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060864Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060992Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061120Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061248Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061376Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061504Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061632Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061760Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061888Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062016Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062144Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062272Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062400Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source061504Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062528Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062656Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062784Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062912Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063040Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063168Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063296Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063424Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source062528Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063552Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063680Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063808Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063936Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064064Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064192Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064320Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064448Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064576Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064704Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064832Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064960Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065088Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065216Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065344Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065472Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source064576Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065600Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065728Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065856Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065984Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066112Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066240Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066368Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066496Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source065600Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066624Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066752Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066880Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067008Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067136Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067264Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067392Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067520Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source066624Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067648Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067776Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067904Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068032Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068160Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068288Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068416Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068544Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source067648Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068672Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068800Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068928Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069056Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069184Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069312Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069440Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069568Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source068672Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069696Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069824Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069952Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070080Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070208Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070336Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070464Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070592Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source069696Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070720Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070848Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070976Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071104Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071232Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071360Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071488Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071616Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source070720Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071744Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071872Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072000Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072128Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072256Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072384Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072512Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072640Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source071744Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072768Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072896Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073024Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073152Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073280Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source072768Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074176Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074304Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074432Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074560Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074688Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source073792Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074816Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074944Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075072Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075200Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075328Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075456Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075584Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075712Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source074816Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075840Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075968Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076096Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076224Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076352Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076480Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076608Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076736Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source075840Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076864Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076992Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077120Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077248Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077376Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077504Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077632Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077760Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source076864Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077888Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078016Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078144Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078272Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078400Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078528Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078656Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078784Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source077888Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078912Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079040Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079168Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079296Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079424Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079552Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079680Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079808Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source078912Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079936Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080064Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080192Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080320Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080448Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080576Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080704Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080832Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source079936Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080960Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081088Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081216Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081344Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081472Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081600Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081728Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081856Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source080960Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081984Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082112Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082240Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082368Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082496Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082624Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082752Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082880Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source081984Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083008Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083136Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083264Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083392Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083520Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083648Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083776Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083904Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source083008Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084032Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084160Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084288Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084416Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084544Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084672Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084800Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084928Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source084032Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085056Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085184Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085312Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085440Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085568Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085696Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085824Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085952Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source085056Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086080Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086208Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086336Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086464Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086592Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086720Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086848Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086976Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source086080Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087104Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087232Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087360Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087488Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087616Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087744Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087872Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088000Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source087104Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088128Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088256Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088384Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088512Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088640Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088768Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088896Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089024Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source088128Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089152Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089280Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source090048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source089152Count001024"
        ],
        "expected_endpoint_count": 288
    },
    "target_count": 288,
    "printed_endpoints": 288,
    "d4_indices": 32768,
    "private_decisions": 256,
    "typed_joins": 224,
    "original_bundle_members": 260,
    "d3_assembly_modules_reused": 6,
    "d3_assembly_endpoints_reused": 7,
    "selected_complete_universe": False,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "total_bundle_members": 562,
    "split128_repair": {
        "source_packet_sha256": "f6135e14d1b1303d364ce3f7d19a39f01a8cfa2b14f401b5b820f797636b04bb",
        "dependency_closure_sha256": "df31c15a7e7ad1a0361c31d408208b3c1528fa8991aa428cb85976e77eda8b65",
        "source_review_sha256": "9bdd4a844cdda9805bd9bf5204e1884e0826d3cdf5cbc5d00ad6129eb3a7273e",
        "source_checks_sha256": "e3e1c5bd1512824ac929237f029cdaa07d73afab929f44e83348b4438d63a1d7",
        "target_order": [
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058176Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058304Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source057408Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058432Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058560Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058688Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058816Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058944Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059072Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059200Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059328Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source058432Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059456Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059584Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059712Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059840Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059968Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060096Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060224Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060352Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source059456Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060480Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060608Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060736Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060864Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060992Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061120Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061248Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061376Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061504Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061632Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061760Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061888Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062016Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062144Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062272Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062400Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source061504Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062528Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062656Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062784Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062912Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063040Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063168Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063296Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063424Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source062528Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063552Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063680Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063808Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063936Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064064Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064192Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064320Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064448Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064576Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064704Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064832Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064960Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065088Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065216Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065344Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065472Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source064576Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065600Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065728Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065856Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065984Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066112Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066240Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066368Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066496Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source065600Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066624Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066752Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066880Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067008Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067136Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067264Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067392Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067520Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source066624Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067648Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067776Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067904Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068032Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068160Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068288Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068416Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068544Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source067648Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068672Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068800Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068928Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069056Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069184Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069312Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069440Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069568Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source068672Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069696Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069824Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069952Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070080Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070208Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070336Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070464Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070592Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source069696Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070720Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070848Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070976Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071104Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071232Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071360Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071488Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071616Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source070720Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071744Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071872Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072000Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072128Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072256Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072384Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072512Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072640Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source071744Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072768Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072896Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073024Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073152Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073280Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source072768Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074176Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074304Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074432Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074560Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074688Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source073792Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074816Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074944Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075072Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075200Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075328Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075456Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075584Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075712Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source074816Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075840Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075968Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076096Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076224Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076352Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076480Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076608Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076736Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source075840Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076864Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076992Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077120Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077248Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077376Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077504Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077632Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077760Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source076864Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077888Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078016Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078144Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078272Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078400Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078528Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078656Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078784Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source077888Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078912Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079040Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079168Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079296Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079424Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079552Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079680Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079808Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source078912Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079936Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080064Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080192Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080320Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080448Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080576Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080704Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080832Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source079936Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080960Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081088Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081216Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081344Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081472Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081600Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081728Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081856Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source080960Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081984Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082112Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082240Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082368Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082496Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082624Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082752Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082880Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source081984Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083008Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083136Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083264Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083392Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083520Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083648Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083776Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083904Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source083008Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084032Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084160Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084288Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084416Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084544Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084672Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084800Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084928Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source084032Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085056Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085184Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085312Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085440Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085568Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085696Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085824Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085952Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source085056Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086080Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086208Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086336Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086464Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086592Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086720Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086848Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086976Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source086080Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087104Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087232Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087360Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087488Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087616Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087744Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087872Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088000Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source087104Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088128Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088256Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088384Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088512Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088640Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088768Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088896Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089024Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source088128Count001024",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089152Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089280Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089408Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089536Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089664Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089792Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089920Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source090048Count000128",
            "P196.NeutralNineCap.DepthChainProduction.Depth4.Source089152Count001024"
        ],
        "groups": [
            {
                "start": 57408,
                "count": 1024,
                "end_exclusive": 58432,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source057408Count001024",
                "original_source_sha256": "f2f0079f7098a6b3f76e0e065d2fab7c2a92e4c59c269853a629dd4e1117a856",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057408Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057536Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057664Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057792Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source057920Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058048Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058176Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058304Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source057408Count001024"
            },
            {
                "start": 58432,
                "count": 1024,
                "end_exclusive": 59456,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source058432Count001024",
                "original_source_sha256": "edf8a05ef1710a568f034c36c0fde664fe38fd332d162b12181c9fdfe52f88f4",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058432Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058560Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058688Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058816Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source058944Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059072Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059200Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059328Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source058432Count001024"
            },
            {
                "start": 59456,
                "count": 1024,
                "end_exclusive": 60480,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source059456Count001024",
                "original_source_sha256": "b288208c0756ea5628035ef6980c91b9c81bba3f8e43a81f7c4f3de91aec2361",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059456Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059584Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059712Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059840Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source059968Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060096Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060224Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060352Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source059456Count001024"
            },
            {
                "start": 60480,
                "count": 1024,
                "end_exclusive": 61504,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024",
                "original_source_sha256": "d9c4c5001a24bbee452d6befae2d77478c80bfc4ff5b0184c670eca00c48b14e",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060480Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060608Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060736Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060864Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060992Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061120Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061248Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061376Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024"
            },
            {
                "start": 61504,
                "count": 1024,
                "end_exclusive": 62528,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source061504Count001024",
                "original_source_sha256": "24f4961ed9165cc14542809755d9655970114e0ccb78b69ecee997938c4f8edd",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061504Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061632Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061760Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061888Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062016Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062144Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062272Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062400Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source061504Count001024"
            },
            {
                "start": 62528,
                "count": 1024,
                "end_exclusive": 63552,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source062528Count001024",
                "original_source_sha256": "2267331d46ea2a3223c7cf9802c8304aca0d42380027e1ae0c4d56ec28abde01",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062528Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062656Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062784Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source062912Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063040Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063168Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063296Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063424Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source062528Count001024"
            },
            {
                "start": 63552,
                "count": 1024,
                "end_exclusive": 64576,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024",
                "original_source_sha256": "af8b0e6b293e8df5b3b5ac29eb0a187504ff6aadf8b9720b17b5543744a4913d",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063552Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063680Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063808Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063936Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064064Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064192Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064320Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064448Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024"
            },
            {
                "start": 64576,
                "count": 1024,
                "end_exclusive": 65600,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source064576Count001024",
                "original_source_sha256": "3b8711fe23085677054a2bec65b7b4c43b39029d70f73d58e0e0f6b68ff3c57e",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064576Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064704Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064832Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064960Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065088Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065216Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065344Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065472Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source064576Count001024"
            },
            {
                "start": 65600,
                "count": 1024,
                "end_exclusive": 66624,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source065600Count001024",
                "original_source_sha256": "b1adf146aea6678d55febea94bfe95d8cde933ac30690951e8ce64d50c285eca",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065600Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065728Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065856Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source065984Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066112Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066240Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066368Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066496Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source065600Count001024"
            },
            {
                "start": 66624,
                "count": 1024,
                "end_exclusive": 67648,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source066624Count001024",
                "original_source_sha256": "d5ce3ed6f04fe9154090e4b27fc267cdc882320aa0242ead81ec87552b2de8da",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066624Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066752Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source066880Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067008Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067136Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067264Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067392Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067520Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source066624Count001024"
            },
            {
                "start": 67648,
                "count": 1024,
                "end_exclusive": 68672,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source067648Count001024",
                "original_source_sha256": "3101895a48ac170486b21225c7f6f9856924f8cde7548ca079a7c754ba9209e8",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067648Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067776Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source067904Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068032Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068160Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068288Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068416Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068544Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source067648Count001024"
            },
            {
                "start": 68672,
                "count": 1024,
                "end_exclusive": 69696,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source068672Count001024",
                "original_source_sha256": "90eea96d801648381e3f0f8ceb232cf9f06012eca750e65b37a09f5eaf2ae80f",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068672Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068800Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source068928Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069056Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069184Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069312Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069440Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069568Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source068672Count001024"
            },
            {
                "start": 69696,
                "count": 1024,
                "end_exclusive": 70720,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source069696Count001024",
                "original_source_sha256": "4a594be48d1ec0c28ed6d35d0b3b3009ac1f2b68ca7ee98d81acdcc93ebcd79e",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069696Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069824Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source069952Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070080Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070208Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070336Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070464Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070592Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source069696Count001024"
            },
            {
                "start": 70720,
                "count": 1024,
                "end_exclusive": 71744,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source070720Count001024",
                "original_source_sha256": "afbce5bd03c2fe82cb4926a0b09dd05c295c07ba795e9798b22452376d78d695",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070720Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070848Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source070976Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071104Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071232Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071360Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071488Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071616Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source070720Count001024"
            },
            {
                "start": 71744,
                "count": 1024,
                "end_exclusive": 72768,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source071744Count001024",
                "original_source_sha256": "9b7771f1db88e7a9d0f9db37f27339270c4b2cd6bf6e12456e3b3118cac53156",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071744Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source071872Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072000Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072128Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072256Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072384Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072512Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072640Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source071744Count001024"
            },
            {
                "start": 72768,
                "count": 1024,
                "end_exclusive": 73792,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source072768Count001024",
                "original_source_sha256": "f6ec948037057da6057513127b41e259ec57e4301d2f3fa431e5994d87aa87ba",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072768Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source072896Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073024Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073152Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073280Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073408Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073536Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073664Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source072768Count001024"
            },
            {
                "start": 73792,
                "count": 1024,
                "end_exclusive": 74816,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source073792Count001024",
                "original_source_sha256": "fd4942fa7d34cbf0d030f2be33ad7a83368fe06ddd54df18cf2849345c75e3f5",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073792Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source073920Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074048Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074176Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074304Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074432Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074560Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074688Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source073792Count001024"
            },
            {
                "start": 74816,
                "count": 1024,
                "end_exclusive": 75840,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source074816Count001024",
                "original_source_sha256": "326b6cca17ecac94e86112f5404ac1f2f4f4df7215614337295e43f5165a75cd",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074816Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source074944Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075072Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075200Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075328Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075456Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075584Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075712Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source074816Count001024"
            },
            {
                "start": 75840,
                "count": 1024,
                "end_exclusive": 76864,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source075840Count001024",
                "original_source_sha256": "62b4e0a28e03d8c7d6fa6dcda481b07751f24014433cb3bb4d964d74cf491f91",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075840Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source075968Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076096Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076224Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076352Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076480Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076608Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076736Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source075840Count001024"
            },
            {
                "start": 76864,
                "count": 1024,
                "end_exclusive": 77888,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source076864Count001024",
                "original_source_sha256": "a9ee94384dd9a3dfc9c0c98156d241c3050e23983f86d2e7c859879caa486f40",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076864Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source076992Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077120Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077248Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077376Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077504Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077632Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077760Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source076864Count001024"
            },
            {
                "start": 77888,
                "count": 1024,
                "end_exclusive": 78912,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source077888Count001024",
                "original_source_sha256": "a3a94d2aae6c23323cf6f88401852e740a8e1d35ca668a41177750e5103a03f6",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source077888Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078016Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078144Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078272Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078400Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078528Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078656Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078784Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source077888Count001024"
            },
            {
                "start": 78912,
                "count": 1024,
                "end_exclusive": 79936,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source078912Count001024",
                "original_source_sha256": "451f6ba4928fd3a0e820b2f49e5c397a58b9d265bc34f3b1069e3186dcb20d0f",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source078912Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079040Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079168Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079296Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079424Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079552Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079680Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079808Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source078912Count001024"
            },
            {
                "start": 79936,
                "count": 1024,
                "end_exclusive": 80960,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source079936Count001024",
                "original_source_sha256": "ba36b91b1515e95d464dd2692e7568f2f5d36cd809251a736a5609348a9ff7e7",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source079936Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080064Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080192Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080320Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080448Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080576Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080704Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080832Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source079936Count001024"
            },
            {
                "start": 80960,
                "count": 1024,
                "end_exclusive": 81984,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source080960Count001024",
                "original_source_sha256": "4987924858742edc3743bed0bedd78a3df232cb5065830090e5a781fedf6cb46",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source080960Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081088Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081216Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081344Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081472Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081600Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081728Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081856Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source080960Count001024"
            },
            {
                "start": 81984,
                "count": 1024,
                "end_exclusive": 83008,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source081984Count001024",
                "original_source_sha256": "a1c252f65aba7c93673643a69eca338699a379b7afe95059846c8a99fa58e3c2",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source081984Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082112Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082240Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082368Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082496Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082624Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082752Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source082880Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source081984Count001024"
            },
            {
                "start": 83008,
                "count": 1024,
                "end_exclusive": 84032,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source083008Count001024",
                "original_source_sha256": "61e828bb65786dd9a404928f808801ec48bd5a2e40b8c56cc7be0e506601b0f2",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083008Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083136Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083264Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083392Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083520Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083648Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083776Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source083904Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source083008Count001024"
            },
            {
                "start": 84032,
                "count": 1024,
                "end_exclusive": 85056,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source084032Count001024",
                "original_source_sha256": "09f887b9114c8f57906228a23f5803f073e13600b37313360a78ac6a4d5a5cc6",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084032Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084160Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084288Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084416Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084544Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084672Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084800Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source084928Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source084032Count001024"
            },
            {
                "start": 85056,
                "count": 1024,
                "end_exclusive": 86080,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source085056Count001024",
                "original_source_sha256": "3d287bb8472518f9013b3c713f19b8a8340fcc755be912e4f0ab36e8b8d39a65",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085056Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085184Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085312Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085440Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085568Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085696Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085824Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source085952Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source085056Count001024"
            },
            {
                "start": 86080,
                "count": 1024,
                "end_exclusive": 87104,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source086080Count001024",
                "original_source_sha256": "60c09c26cb0435e6ed5275645334df36359a40469b048458bdc3b83db9701cb0",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086080Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086208Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086336Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086464Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086592Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086720Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086848Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source086976Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source086080Count001024"
            },
            {
                "start": 87104,
                "count": 1024,
                "end_exclusive": 88128,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source087104Count001024",
                "original_source_sha256": "890acc5c031160fa4ca7239c9aaf37d22bc8c7d057de9f565dfd793018bc7ba0",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087104Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087232Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087360Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087488Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087616Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087744Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source087872Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088000Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source087104Count001024"
            },
            {
                "start": 88128,
                "count": 1024,
                "end_exclusive": 89152,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source088128Count001024",
                "original_source_sha256": "7b8f42820afd9d2c5a5644cfa1095eb64b9d1dd3cb77764be2e46563f3e7c555",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088128Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088256Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088384Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088512Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088640Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088768Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source088896Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089024Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source088128Count001024"
            },
            {
                "start": 89152,
                "count": 1024,
                "end_exclusive": 90176,
                "original_module": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source089152Count001024",
                "original_source_sha256": "713e6046d372fb31a800c86f4494db85d0ffdfa7c88fc0d4e3a07972b903869e",
                "children": [
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089152Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089280Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089408Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089536Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089664Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089792Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source089920Count000128",
                    "P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source090048Count000128"
                ],
                "facade": "P196.NeutralNineCap.DepthChainProduction.Depth4.Source089152Count001024"
            }
        ],
        "scope": {
            "new_children": 256,
            "unattempted_facades": 32,
            "public_endpoints": 288,
            "private_decisions": 256,
            "typed_joins": 224,
            "original_unique_indices": 32768,
            "external_accepted_dependency_count": 203,
            "original_accepted_prefix_targets_scheduled": 0,
            "original_suffix_prefix_dependencies": 0
        },
        "external_required_modules": [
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
        "original233_sources_preserved_as_evidence": True,
        "prior_suffix_targets_required_or_repeated": False,
        "new_acceptance_claimed": False
    }
}
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/e8-d4-remaining189-split128-02_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/d4_remaining189_split128_02_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-d4-remaining189-split128-02"
COHORT_ID = "e8-d4-remaining189-split128-02"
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
        need(repo == controls / "e8-d4-split128-prepare-source", "Unexpected nested source checkout")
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
    need(p["runner"]["path"] == C11 + "/hosted_d4_split128_prepare.py", "Runner publication path changed")
    need(pinned(controls, p["runner"]) == Path(__file__).resolve(), "Runner identity mismatch")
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
         os.environ.get("GITHUB_JOB") == "d4-source-prepare", "Wrong workflow event or job")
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
                     "User-Agent": "e8-d4-first4-source-prepare01", "X-GitHub-Api-Version": "2022-11-28"})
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
    need(manifest["schema"] == "e8-d4-split128-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_CLOSED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_commit"] == STAGING["input_checkpoint_commit"] and
         manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 562 and
         len(manifest["maintenance_files"]) == 4, "Fixed source input scope differs")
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
    spec_path = pinned(controls, SPECIFICATION)
    need(files["bundle/specification.json"] == spec_path and
         sha(pinned(controls, STAGER_BINDING)) == STAGER, "Reviewed stager or specification changed")
    spec = read_json(spec_path)
    expected = [{"path": "bundle/" + item["path"], "sha256": item["sha256"], "bytes": item["bytes"]}
                for item in spec["files"]]
    expected.append({"path": "bundle/specification.json", "sha256": SPECIFICATION["sha256"],
                     "bytes": SPECIFICATION["bytes"]})
    need(sorted(manifest["bundle_files"], key=lambda item: item["path"]) ==
         sorted(expected, key=lambda item: item["path"]), "Static inputs differ from exact562-member bundle")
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
    need(not os.path.lexists(bundle), "Preserve previous exact staging bundle")
    bundle.mkdir()
    for name, source in c["static"].items():
        if name.startswith("bundle/"):
            copy_file(source, bundle / relative(name[len("bundle/"):]))
    spec_path = regular(bundle, "specification.json")
    need(sha(spec_path) == SPECIFICATION["sha256"] and
         spec_path.stat().st_size == SPECIFICATION["bytes"], "Original closed specification changed")
    spec = read_json(spec_path)
    need(spec["stager_sha256"] == STAGER and spec["accepted_input"] == ACCEPTED and
         spec["expected_repo_head"] == SOURCE and spec["expected_repo_tree"] == SOURCE_TREE and
         spec["cohorts"] == [STAGING["cohort"]] and spec["expected_target_count"] == 288 and
         spec["expected_endpoint_count"] == 288 and spec["selected_complete_universe"] is False,
         "Fixed remaining189 cohort02 split128 source scope differs")
    expected = list(spec["files"]) + [{"path": "specification.json",
        "sha256": SPECIFICATION["sha256"], "bytes": SPECIFICATION["bytes"]}]
    need(sorted(inventory(bundle), key=lambda item: item["path"]) ==
         sorted(expected, key=lambda item: item["path"]), "Exact562 input copy readback differs")
    write_json(c["evidence"] / "ACTUAL_STAGING_BINDING.json", {
        "status": "EXACT562_PRESERVED_ORIGINAL_AND_SPLIT128_INPUTS_ACTUAL646_BOUND_PENDING_STAGING",
        "accepted_input": ACCEPTED, "specification_sha256": sha(spec_path),
        "files": len(expected), "bytes": sum(row["bytes"] for row in expected),
        "target_count": 288, "printed_endpoints": 288, "d4_indices": 32768,
        "accepted_d3_modules_reused": 6, "d3_generation_invocations": 0,
        "source_acceptance_claimed": False})
    return bundle, spec

def prepare(c):
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ORIGINAL646_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual646 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, spec = build_actual_specification(c)
    stager = pinned(c["controls"], STAGER_BINDING)
    command(c, "reviewed-d4-split128-stager", [sys.executable, str(stager),
        "--repo", str(c["source_repo"]), "--bundle", str(bundle),
        "--specification-sha256", SPECIFICATION["sha256"],
        "--intake", str(c["root"] / "accepted646/intake"), "--intake-receipt-relative", "intake_receipt.json",
        "--payload-relative", "payload", "--input-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--runner-relative", NEW_GATE_PATH,
        "--out", str(c["evidence"] / "staging")], c["source_repo"], LIMITS["wall_seconds"])
    record, plan = checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original646 metadata changed while staging")
    return {"status": "D4_SPLIT128_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": record["source_plan_outputs"][COHORT_ID],
        "specification_sha256": SPECIFICATION["sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "target_count": 288, "printed_endpoints": 288, "d4_indices": 32768, "acceptance_claimed": False}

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
    need(record["schema"] == "e8-d4-remaining189-split128-cohort-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and record["helper_sha256"] == STAGER and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Reviewed stager has not produced the fixed remaining189 cohort02 split128 scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and record["initial_git_status"] == [],
         "Stager source-preservation or freshness checks absent")
    for key in ("compiler_invoked", "checker_invoked", "intake_invoked", "generator_invoked",
                "predicate_evaluated", "catalog_invoked", "git_mutation",
                "source_commit_or_context_created", "fanin_invoked"):
        need(record[key] is False, "Unexpected staging action: " + key)
    spec_path = regular(c["root"], "input_bundle/specification.json")
    need(record["specification_sha256"] == sha(spec_path) == SPECIFICATION["sha256"],
         "Staging specification changed")
    spec = read_json(spec_path)
    for item in spec["files"]:
        pinned(c["root"] / "input_bundle", item)
    need(record["cohort_selections"] == spec["cohorts"] == [STAGING["cohort"]] and
         record["selected_target_count"] == 288 and record["selected_endpoint_count"] == 288 and
         record["reused_pairs_bytes_checked"] == 646 and record["source_interval_overlap"] is False and
         record["import_closure_pass"] is True and record["same_original_cohort_dependency_order"] is True,
         "Stager cohort or import scope differs")
    need(set(record["source_plan_outputs"]) == {COHORT_ID}, "Unexpected source-plan output scope")
    output = record["source_plan_outputs"][COHORT_ID]
    path = pinned(c["source_repo"], output)
    need(output["path"] == NEW_PLAN, "Unexpected new proof-plan path")
    plan = read_json(path)
    base = read_json(regular(c["source_repo"], SOURCE_PLAN_PATH))
    need(sha(c["source_repo"] / SOURCE_PLAN_PATH) == SOURCE_PLAN_SHA and
         plan["status"] == "SOURCE_READY_NOT_RUN" and plan["native_input"] == ACCEPTED and
         plan["target_order"] == STAGING["cohort"]["target_order"], "Source plan or base changed")
    need(set(plan["modules"]) == set(plan["target_order"]) and
         len(plan["target_order"]) == len(plan["modules"]) == 288 and
         all(item["definition_only"] is False and len(item["endpoints"]) == 1
             for item in plan["modules"].values()), "Split128 count or endpoint scope changed")
    expected_counts = {"modules": 288, "restoration_modules": 0, "new_proof_modules": 288,
        "literal_data_modules": 0, "printed_endpoints": 288, "restored_endpoints": 0, "new_endpoints": 288}
    need(plan["target_counts"] == expected_counts and plan["runner_sha256"] == NEW_GATE and
         plan["runner_path"] == NEW_GATE_PATH and
         plan["required_result_intake"] == {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258},
         "Original gate/result pairing or target counts changed")
    for key in ("runtime", "limits", "intake_path", "intake_sha256", "utility_path",
                "utility_sha256", "historical_attempts"):
        need(plan[key] == base[key], "Original proof control changed: " + key)
    need(plan["branch"] == LOCAL_BRANCH and plan["proposal_parent_commit"] == SOURCE and
         plan["scope"]["cohort_id"] == COHORT_ID and
         plan["scope"]["d4_source_modules_pending"] == 288 and
         plan["scope"]["d4_source_indices_pending"] == 32768 and
         plan["scope"]["d4_private_decisions_pending"] == 256 and
         plan["scope"]["d4_facade_modules_pending"] == 32 and
         plan["scope"]["d4_typed_joins_pending"] == 224 and
         plan["scope"]["d4_module_range_indices_including_facades"] == 65536 and
         plan["scope"]["maximum_private_decision_indices"] == 128 and
         plan["scope"]["maximum_private_decisions_per_module"] == 1 and
         plan["scope"]["maximum_d4_module_indices"] == 1024 and
         plan["scope"]["d3_assembly_modules_pending"] == 0 and
         plan["scope"]["d3_assembly_modules_reused"] == 6 and
         plan["scope"]["d3_assembly_endpoints_reused"] == 7 and
         plan["scope"]["full_d4_range_assembly_included"] is False and
         plan["scope"]["HeadRigid7_proved"] is False and
         plan["scope"]["physical_return_exclusion_proved"] is False,
         "Split128 descriptive scope changed")
    allowed = {"status", "native_input", "modules", "target_order", "target_counts", "scope",
        "native_d4_cohort_staging", "evidence", "support_files", "branch", "proposal_parent_commit",
        "source_restoration_policy", "actual_intake_control", "intake_path", "intake_sha256"}
    need(all(plan.get(key) == base.get(key) for key in set(plan) | set(base) if key not in allowed),
         "Unrelated original source-plan field changed")
    stage = plan["native_d4_cohort_staging"]
    need(stage["specification_sha256"] == SPECIFICATION["sha256"] and
         stage["base_plan_sha256"] == SOURCE_PLAN_SHA and stage["cohort_id"] == COHORT_ID and
         stage["explicit_selected_cohorts"] == spec["cohorts"] and
         stage["selected_complete_universe"] is False and stage["all_new_targets_uncompiled"] is True and
         stage["new_acceptance_claimed"] is False and
         stage["universe_currently_accepted_modules"] == record["universe_currently_accepted_modules"] ==
         base["target_order"][:6], "Original accepted D3 summaries or staging history changed")
    need(stage["split128_repair"] == record["split128_repair"] == STAGING["split128_repair"] and
         stage["approved_target_universe_modules"] == 495 and
         stage["approved_target_universe_endpoints"] == 496 and
         record["facades_cover_their_children_exactly"] is True,
         "Fixed split128 source, dependency, or coverage provenance differs")
    universe = read_json(regular(c["root"] / "input_bundle", spec["target_universe"]))
    selected = {item["source_binding"]["module"]: item["source_binding"] for item in universe["targets"]
                if item["source_binding"]["module"] in plan["modules"]}
    need(selected == plan["modules"], "Selected source bytes or full metadata differ from exact universe")
    roles = {item["source_binding"]["module"]: item["role"] for item in universe["targets"]
             if item["source_binding"]["module"] in plan["modules"]}
    intervals = [[item["range"]["start"], item["range"]["start"] + item["range"]["count"], name, COHORT_ID]
                 for name, item in plan["modules"].items() if roles[name] == "d4_split128_child"]
    facades = [[item["range"]["start"], item["range"]["start"] + item["range"]["count"], name, COHORT_ID]
               for name, item in plan["modules"].items() if roles[name] == "d4_split128_facade"]
    need(len(intervals) == 256 and len(facades) == 32 and
         sum(item[1] - item[0] for item in intervals) == 32768 and
         record["selected_d4_intervals"] == sorted(intervals) and
         record["selected_d4_facades"] == sorted(facades), "Exact child or facade coverage ledger differs")
    need(git(c, label + "-head", ["rev-parse", "HEAD"]).strip() == SOURCE and
         git(c, label + "-tree", ["rev-parse", "HEAD^{tree}"]).strip() == SOURCE_TREE,
         "Source checkout moved before authorized freeze")
    need(git(c, label + "-index", ["diff", "--cached", "--name-only", "-z"]) == "",
         "Unexpected staged changes before freeze")
    writes = {}
    for item in record["writes"]:
        need(set(item) == {"path", "sha256", "bytes", "replaced_original_sha256"} and
             item["path"] not in writes and item["replaced_original_sha256"] is None,
             "Invalid stager write ledger or preexisting-source replacement")
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
        need(item["path"].startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/")),
             "Stager wrote outside reviewed source/evidence scope")
        writes[item["path"]] = item
    source_paths = {item["path"] for item in plan["modules"].values()}
    need({name for name in writes if name.startswith(SOURCE_PREFIX + "/")} == source_paths,
         "Stager wrote an unselected source or missed a selected source")
    for item in list(plan["modules"].values()) + plan["evidence"] + plan["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    for item in list(base["modules"].values()) + base["evidence"] + base["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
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
    prior = prior_phase(c, "prepare", "D4_SPLIT128_STAGED_SOURCE_ONLY_NOT_COMPILED")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "d4_split128_source_pins.json")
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
        "Preserve fixed remaining189 cohort02 split128 D4 sources over original accepted646"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "d4_split128_source.bundle"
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
    result = {"schema": "e8-d4-split128-source-freeze-receipt-v1",
        "status": "D4_SPLIT128_SOURCE_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "d4_split128_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "specification_sha256": record["specification_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 288, "printed_endpoints": 288, "literal_modules": 0, "proof_modules": 288,
        "d4_indices": 32768, "private_decisions": 256, "typed_joins": 224,
        "accepted_d3_modules_reused": 6, "accepted_d3_endpoints_reused": 7,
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
        rec.update(status="FAILED_D4_SOURCE_PREPARATION_PRESERVED", error_type=type(error).__name__,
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




