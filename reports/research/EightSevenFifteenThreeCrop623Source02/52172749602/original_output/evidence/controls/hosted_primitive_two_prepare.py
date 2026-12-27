#!/usr/bin/env python3
"""Bound source-only preparation for three reviewed prefix modules and five endpoints over admitted distinct Crop623.
Restores the exact original622 plus accepted CropClock input without any proof replay.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-seven-fifteen-three-crop623-source-prepare02"
WORKFLOW = ".github/workflows/research-e8-seven-fifteen-three-crop623-source-prepare02.yml"
SCHEMA = "e8-seven-fifteen-three-crop623-hosted-source-prepare-plan-v1"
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
DELTA_ZIP = {
    "bytes": 236498828,
    "sha256": "49cc6259d8474d5e6561d6e32c1e34a184763291f265bb971d7658f395344b3b"
}
RESULT_ZIP = {
    "bytes": 24224966,
    "sha256": "1613989c9caefa507dc9ac1017403fdd35eec667785895af9c614bc029ad7844"
}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "53bc0217f3261a6e3f38afc274397623d932ebf4a914f550a229a54d046ea24b"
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
        "path": "research/ci/e8_projected_core_consumer_crop623_v1/reassemble_crop623.py",
        "sha256": "e3211bfcfbc052789afb0ca07279d32311f0b025045c548a8924e8bfb17a15c6",
        "bytes": 6091
    },
    "delta_content": {
        "path": "research/ci/e8_projected_core_consumer_crop623_v1/restore_crop623.py",
        "sha256": "a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390",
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
            "bytes": 236498828,
            "sha256": "49cc6259d8474d5e6561d6e32c1e34a184763291f265bb971d7658f395344b3b"
        },
        "manifest_sha256": "53bc0217f3261a6e3f38afc274397623d932ebf4a914f550a229a54d046ea24b",
        "parts_manifest": {
            "path": "reports/research/EightCropClockAfter622Intake01/52045473043/original_member_parts/17950832600/packed/intake_delta_content.zip/PARTS.json",
            "sha256": "c48676cf4e4abf344ae3938a8b61dbf57298a815e537043627925f087899a954",
            "bytes": 25495
        },
        "logical_archive_path": "reports/research/EightCropClockAfter622Intake01/52045473043/original_output/packed/intake_delta_content.zip"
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
        "path": "research/checkpoints/e8-projected-core-consumer-crop623-fixed-profile01/references/CROP623_SOURCE_PINS.json",
        "sha256": "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09",
        "bytes": 3671
    },
    "controller_sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
}
C11 = "research/ci/e8_seven_fifteen_three_crop623_source_prepare02_v1"
ACCEPTED = {
    "intake_receipt_sha256": "2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",
    "modules_sha256": "958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",
    "pairs": 623,
    "source_plan_sha256": "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_seven_fifteen_three_crop623_source_prepare02_v1/STATIC_FILES.json",
    "sha256": "0a80438392e170f5beac937231d030b48270500ab4b4aa8dddbf7f9291e5630d",
    "bytes": 11202
}
INPUT_CHECKPOINT = "research/checkpoints/e8-seven-fifteen-three-crop623-source-prepare02"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-seven-fifteen-three-crop623-source-prepare02",
    "static_inputs": {
        "path": "research/ci/e8_seven_fifteen_three_crop623_source_prepare02_v1/STATIC_FILES.json",
        "sha256": "0a80438392e170f5beac937231d030b48270500ab4b4aa8dddbf7f9291e5630d",
        "bytes": 11202
    },
    "source_branch": "e8-native-source/e8-seven-fifteen-three-crop623-02",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/seven_fifteen_three_crop62302_source_pins.json",
    "proof_plan": {
        "path": "research/checkpoints/e8-seven-fifteen-three-crop623-source-prepare02/bundle/proof_plan.json",
        "sha256": "7e9c20ea508d23b54b1eb687592307982a789cbc3b1284d310b04b3d0a483274",
        "bytes": 338273
    },
    "evidence_copies": [
        {
            "bundle_path": "component/SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__SOURCE_PACKET.json",
            "sha256": "0698f4d6d850e2a60078d9ae30926e5f41acdd98e52135baa5e96b57c0644876",
            "bytes": 23699
        },
        {
            "bundle_path": "component/DEPLOYMENT_PROFILE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__DEPLOYMENT_PROFILE.json",
            "sha256": "b26feb3477e7e00de5bde6f0e7282b2a20e998beb8fe58acbbd56bf3f8708201",
            "bytes": 40687
        },
        {
            "bundle_path": "component/SOURCE_API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__SOURCE_API.json",
            "sha256": "7b86933b7180a814dc7cbb26e6b4bd42092a3a863a51573bda2350cf0ce149a0",
            "bytes": 55508
        },
        {
            "bundle_path": "component/DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__DEPENDENCIES.json",
            "sha256": "8d48d18ed92b603f3411dd0b821c831280d879f298574074ea3158661738d1d6",
            "bytes": 301939
        },
        {
            "bundle_path": "component/SOURCE_PREPARATION_CONTRACT.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__SOURCE_PREPARATION_CONTRACT.json",
            "sha256": "c8ff89ae2560360bbe06d3a0c42ca6f4f4ea898264989d896ffb265f24ac1ee3",
            "bytes": 7081
        },
        {
            "bundle_path": "component/CURRENT_INPUT_BINDINGS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__CURRENT_INPUT_BINDINGS.json",
            "sha256": "102eec195f50b87a5be3feeb3ab7ce8e3095c7fd3f96947db78dd4b871a6538d",
            "bytes": 25266
        },
        {
            "bundle_path": "component/CONTROL_INVERSES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/component__CONTROL_INVERSES.json",
            "sha256": "9fbb406c85d9ea567091dded864510360c9fbaa194c8242dd89f8efd8171b0ed",
            "bytes": 22167
        },
        {
            "bundle_path": "reviews/CROP623_ROOT_ADMISSION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__CROP623_ROOT_ADMISSION.json",
            "sha256": "84d2bf9a9149c3433c0b68ca3eccedd06c65b2dcf5a2a8901f84a37bb0a405c2",
            "bytes": 96706
        },
        {
            "bundle_path": "reviews/CROP_ROOT_PROOF_ACCEPTANCE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__CROP_ROOT_PROOF_ACCEPTANCE.json",
            "sha256": "cea4d11a4be2c6ecf4554c535ff67fba9193a6b9801ba5241da8620a200638e4",
            "bytes": 9214
        },
        {
            "bundle_path": "reviews/CROP_RESULT_PEER.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__CROP_RESULT_PEER.json",
            "sha256": "71e1921cace5b6132ba98b923cbab0e0ef1a42e0852b24b93045fc9bbc80e970",
            "bytes": 22944
        },
        {
            "bundle_path": "reviews/CROP_RESULT_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__CROP_RESULT_CUSTODY.json",
            "sha256": "081725b4e1a3dca6643ef33edebc6ce180863b0bd1557c500da43aecbfd1f347",
            "bytes": 4741
        },
        {
            "bundle_path": "references/AcceptedCropClock.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/references__AcceptedCropClock.lean",
            "sha256": "87a4c4c05308714556e36cc5e130917d9fd97dcdb84f8d5ee81ff13a7297b803",
            "bytes": 25500
        },
        {
            "bundle_path": "history/intake_after_scalar_moving622_ebb307.py",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/history__intake_after_scalar_moving622_ebb307.py",
            "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
            "bytes": 73969
        },
        {
            "bundle_path": "history/ORIGINAL622_SOURCE_PINS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/history__ORIGINAL622_SOURCE_PINS.json",
            "sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
            "bytes": 6699
        },
        {
            "bundle_path": "sources/SEVEN_EIGHT/SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__SEVEN_EIGHT__SOURCE_PACKET.json",
            "sha256": "78ace68c2a8f7c5966ea54dee3f096e47abfa226974aba23f01e4da15ea7028e",
            "bytes": 22408
        },
        {
            "bundle_path": "sources/SEVEN_EIGHT/SOURCE_API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__SEVEN_EIGHT__SOURCE_API.json",
            "sha256": "7f7186db4cca8ae4f80443c69fcbc2e9cb6797a0b202331ebb715b5f4a510505",
            "bytes": 98052
        },
        {
            "bundle_path": "sources/SEVEN_EIGHT/DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__SEVEN_EIGHT__DEPENDENCIES.json",
            "sha256": "8f6d399685e520f52457fca1a55981f5d1e3814590e9d0170d2f4c8204ed5dab",
            "bytes": 151857
        },
        {
            "bundle_path": "reviews/SEVEN_EIGHT/SOURCE_REVIEW.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__SEVEN_EIGHT__SOURCE_REVIEW.json",
            "sha256": "014f45dadcbcc4a27ec1642de7c6dcfb9cb389cb6ceb9b61c236a043c011a668",
            "bytes": 13688
        },
        {
            "bundle_path": "reviews/SEVEN_EIGHT/SOURCE_CHECKS_COMPLETE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__SEVEN_EIGHT__SOURCE_CHECKS_COMPLETE.json",
            "sha256": "2c0b9f458ac29751e9b98a4402c797828cd57b5a4d1ee94b8fe07aceee4a0ff4",
            "bytes": 689568
        },
        {
            "bundle_path": "reviews/SEVEN_EIGHT/SOURCE_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__SEVEN_EIGHT__SOURCE_CUSTODY.json",
            "sha256": "791f25c91ee0f347ec58da632d93b9e92218e4cedcae74cb84775742bd2be1f7",
            "bytes": 3215
        },
        {
            "bundle_path": "sources/POST_SEVEN/SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__POST_SEVEN__SOURCE_PACKET.json",
            "sha256": "d0562e137eee6aa2bc836bde1c2a5803ea732bc762b753f143d61b5284c8d764",
            "bytes": 25901
        },
        {
            "bundle_path": "sources/POST_SEVEN/SOURCE_API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__POST_SEVEN__SOURCE_API.json",
            "sha256": "e306a2adc828d79ade2fd41362a0c9d103d0ee12b012998bce3d937eeba314d4",
            "bytes": 150139
        },
        {
            "bundle_path": "sources/POST_SEVEN/DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__POST_SEVEN__DEPENDENCIES.json",
            "sha256": "745ffe70eac16c896c5b43bb720e6ba534b7c06827e53e82b619fa174f44de8f",
            "bytes": 153555
        },
        {
            "bundle_path": "reviews/POST_SEVEN/SOURCE_REVIEW.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__POST_SEVEN__SOURCE_REVIEW.json",
            "sha256": "92009049071060cfcc9d7ef6b68412858f1a585d230bf32ddd1ff0796094271e",
            "bytes": 15623
        },
        {
            "bundle_path": "reviews/POST_SEVEN/SOURCE_CHECKS_COMPLETE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__POST_SEVEN__SOURCE_CHECKS_COMPLETE.json",
            "sha256": "735470585a7407663e765b2b5314e77246fa3fa7ede6e231fb700eaf8314c183",
            "bytes": 775386
        },
        {
            "bundle_path": "reviews/POST_SEVEN/SOURCE_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__POST_SEVEN__SOURCE_CUSTODY.json",
            "sha256": "21eec891933a7e73fc32e973c7d3e646465e967972a8d101dbf1fdcc9f9f7342",
            "bytes": 3463
        },
        {
            "bundle_path": "sources/FIFTEEN/SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__FIFTEEN__SOURCE_PACKET.json",
            "sha256": "af0d57858282ae3cb791507c2ae7f2ced6caf901b59874b85735ced31ee1788d",
            "bytes": 32081
        },
        {
            "bundle_path": "sources/FIFTEEN/SOURCE_API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__FIFTEEN__SOURCE_API.json",
            "sha256": "d6741274f875a955eebd38febeaeed0bbcbef285387a321750e12b06109dbf26",
            "bytes": 120358
        },
        {
            "bundle_path": "sources/FIFTEEN/DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/sources__FIFTEEN__DEPENDENCIES.json",
            "sha256": "9955653c5e3b7ed5b8f34b4af59bc0adcb7eff2016c9f9d9939fdf41b52f814a",
            "bytes": 154712
        },
        {
            "bundle_path": "reviews/FIFTEEN/SOURCE_REVIEW.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__FIFTEEN__SOURCE_REVIEW.json",
            "sha256": "15066b7ae43759635dbcb4aeb72263a91b0dfc4120c556fb5b86e203726da609",
            "bytes": 9505
        },
        {
            "bundle_path": "reviews/FIFTEEN/SOURCE_CHECKS_SOURCE_API_DEPENDENCY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__FIFTEEN__SOURCE_CHECKS_SOURCE_API_DEPENDENCY.json",
            "sha256": "97c946521b672252ced88f7009b29b4498d64d94044de2d10c13d31fc24dfe8b",
            "bytes": 76573
        },
        {
            "bundle_path": "reviews/FIFTEEN/SOURCE_CHECKS_INDEPENDENT_MATHEMATICAL_REVIEW.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__FIFTEEN__SOURCE_CHECKS_INDEPENDENT_MATHEMATICAL_REVIEW.json",
            "sha256": "8a362c6fee529c5bd9bb5b25ab8d0741d083c8eba7c28360fdac611ead77f8b2",
            "bytes": 13808
        },
        {
            "bundle_path": "reviews/FIFTEEN/SOURCE_CHECKS_COMPLETE_ADDITIVE_TREE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__FIFTEEN__SOURCE_CHECKS_COMPLETE_ADDITIVE_TREE.json",
            "sha256": "f37918c7015d2dc53269103e20a3acb568adf22f6d781980290685f54643d69b",
            "bytes": 309686
        },
        {
            "bundle_path": "reviews/FIFTEEN/SOURCE_CHECKS_FULL_LIBRARY_REASSEMBLY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__FIFTEEN__SOURCE_CHECKS_FULL_LIBRARY_REASSEMBLY.json",
            "sha256": "43f35b278b9787547ee765d6b3baf9fee9829db8e974c1a29b1eb683cd13f0ac",
            "bytes": 206583
        },
        {
            "bundle_path": "reviews/FIFTEEN/SOURCE_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/reviews__FIFTEEN__SOURCE_CUSTODY.json",
            "sha256": "2b960caa5e6cad686e265e34f30ab4fe9c81ecc0dcee37549d20ef734b71436e",
            "bytes": 1647
        },
        {
            "bundle_path": "dependencies/COMPLETE_REQUIRED_ACCEPTED101.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/dependencies__COMPLETE_REQUIRED_ACCEPTED101.json",
            "sha256": "283c7865aca93bea6c69b64490945579f6f58ab21d5b3e078fe83b8227ece806",
            "bytes": 156929
        },
        {
            "bundle_path": "dependencies/ORIGINAL622_MODULES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/dependencies__ORIGINAL622_MODULES.json",
            "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
            "bytes": 1811540
        },
        {
            "bundle_path": "specification/THREE_SOURCE_TARGET_DESCRIPTOR.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/specification__THREE_SOURCE_TARGET_DESCRIPTOR.json",
            "sha256": "7bf48e625578cb0272812c69c775d0e31c9a29cdca8870d807cb55002d1fac5e",
            "bytes": 59439
        },
        {
            "bundle_path": "repair/CURRENT_SOURCE_PACKET.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__CURRENT_SOURCE_PACKET.json",
            "sha256": "94420dbbb848560fe439457b85931cc2efa2b75a8e3db36ef4c44260710dcc91",
            "bytes": 28275
        },
        {
            "bundle_path": "repair/CURRENT_SOURCE_API.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__CURRENT_SOURCE_API.json",
            "sha256": "b5146a12856323e62947b5a4835bfee2645a62666d4d0ea0c0cea4126409fdba",
            "bytes": 393649
        },
        {
            "bundle_path": "repair/COMPLETE_DEPENDENCIES.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__COMPLETE_DEPENDENCIES.json",
            "sha256": "77a73f8772e0f8f26d19c8afae19025e28bcec895f83e509bb849ea087b29bb8",
            "bytes": 304827
        },
        {
            "bundle_path": "repair/AUTHOR_CUSTODY.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__AUTHOR_CUSTODY.json",
            "sha256": "3c2aa205d55a39737f8d0687f0b3cc181fcc0909c566c7e781b84def23218d97",
            "bytes": 3471
        },
        {
            "bundle_path": "repair/ROOT_INTERFACE_REVIEW.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__ROOT_INTERFACE_REVIEW.json",
            "sha256": "b5bbc3bb681775926c4c922839b3e8a198bf02ef206f6d9873abbd3bd0ca4ca1",
            "bytes": 4019
        },
        {
            "bundle_path": "repair/ROOT_INTERFACE_CHECKS.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__ROOT_INTERFACE_CHECKS.json",
            "sha256": "a373f68f46e1fecaa67d42b0e1f77db619cbcf7d56a77246b9df54d5d4d001b5",
            "bytes": 34533
        },
        {
            "bundle_path": "repair/OBSERVED_NATIVE_FAILURE.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__OBSERVED_NATIVE_FAILURE.json",
            "sha256": "552430e65c006057f4f8372f2e593fb07aa82499125477cd2a698352b148f6d1",
            "bytes": 3712
        },
        {
            "bundle_path": "repair/inverse/FOUNDATION.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__inverse__FOUNDATION.json",
            "sha256": "409c2492f7187468b3645934b47a1af37764ddfb2975bce4a6ceac215e93c2a5",
            "bytes": 4028
        },
        {
            "bundle_path": "repair/inverse/POST_SEVEN.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__inverse__POST_SEVEN.json",
            "sha256": "a43eb16e8c52a9f9621441aa77d5b8e719392a7fdbe45f0643eba1826bd23889",
            "bytes": 7550
        },
        {
            "bundle_path": "repair/inverse/FIFTEEN.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__inverse__FIFTEEN.json",
            "sha256": "31475c7638fca86f0933546182578023874c3d82a021c23dee378490df6fcd6e",
            "bytes": 11927
        },
        {
            "bundle_path": "repair/baseline/EightBulkSevenEightPrefixExclusion.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__baseline__EightBulkSevenEightPrefixExclusion.lean",
            "sha256": "7b2f998b901d4de4cf825c4701b678a6673e30b5e55cefd8bf5995913f76aad3",
            "bytes": 14792
        },
        {
            "bundle_path": "repair/baseline/EightBulkPostSevenPrefixRestrictions.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__baseline__EightBulkPostSevenPrefixRestrictions.lean",
            "sha256": "f333aa2c7c524a703ca03696487bb257634498aa52ba7b1f7fdff318af024099",
            "bytes": 27234
        },
        {
            "bundle_path": "repair/baseline/EightBulkFifteenPrefixExclusion.lean",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/repair__baseline__EightBulkFifteenPrefixExclusion.lean",
            "sha256": "a4d87edcaf40ef302ea195bbdaf2fe0ec121dfec3d4f1e1603d95439e3605a9c",
            "bytes": 20940
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/actual_input__source_pins.json",
            "sha256": "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09",
            "bytes": 3671
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/actual_input__intake_receipt.json",
            "sha256": "2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",
            "bytes": 588971
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302/actual_input__modules.json",
            "sha256": "958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",
            "bytes": 1815228
        }
    ],
    "required_project_dependency_count": 101,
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
        "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock",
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
    "accepted_parent_module": "P196.NeutralNineCap.EightBulkLocalColumns",
    "accepted_parent_source_sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
    "target_count": 3,
    "printed_endpoints": 5,
    "original_bundle_members": 55,
    "fresh_write_count": 65,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_modules": [
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"
    ],
    "target_order": [
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"
    ],
    "endpoint_counts": [
        1,
        2,
        2
    ],
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
            "imports": [
                "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion",
            "imports": [
                "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"
            ]
        }
    ],
    "same_batch_predecessors_require_successful_strict_gates": True,
    "closed_source_descriptor": {
        "path": "specification/THREE_SOURCE_TARGET_DESCRIPTOR.json",
        "git_blob": "6f5d543fd493766b42608bda22615711454ca213",
        "sha256": "7bf48e625578cb0272812c69c775d0e31c9a29cdca8870d807cb55002d1fac5e",
        "bytes": 59439
    },
    "per_source_project_dependency_counts": {
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion": 101,
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions": 101,
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion": 101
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
            "role": "current_crop623_input_and_future_result_intake",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
            "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
            "bytes": 78898,
            "control_path": "research/ci/e8_projected_core_consumer_crop623_v1/fixed_input/intake_after_scalar_moving622_v1.py"
        }
    ],
    "native_result_intake": {
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
        "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
        "bytes": 78898
    },
    "current_mathematical_reviews": {
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion": {
            "packet": {
                "path": "sources/SEVEN_EIGHT/SOURCE_PACKET.json",
                "git_blob": "e8d4711b519dd3ac72b54720cbbab1bd29566695",
                "sha256": "78ace68c2a8f7c5966ea54dee3f096e47abfa226974aba23f01e4da15ea7028e",
                "bytes": 22408
            },
            "api": {
                "path": "sources/SEVEN_EIGHT/SOURCE_API.json",
                "git_blob": "8b9fb8dae5fe85eb713a21ec0d0ba6b906c33342",
                "sha256": "7f7186db4cca8ae4f80443c69fcbc2e9cb6797a0b202331ebb715b5f4a510505",
                "bytes": 98052
            },
            "dependencies": {
                "path": "sources/SEVEN_EIGHT/DEPENDENCIES.json",
                "git_blob": "ca624b8991d3ca2efe2ca933bd72db610d8545ab",
                "sha256": "8f6d399685e520f52457fca1a55981f5d1e3814590e9d0170d2f4c8204ed5dab",
                "bytes": 151857
            },
            "peer": {
                "path": "reviews/SEVEN_EIGHT/SOURCE_REVIEW.json",
                "git_blob": "31a2c53547e29b318292e2da231fd466779478f7",
                "sha256": "014f45dadcbcc4a27ec1642de7c6dcfb9cb389cb6ceb9b61c236a043c011a668",
                "bytes": 13688
            },
            "check_sets": [
                {
                    "path": "reviews/SEVEN_EIGHT/SOURCE_CHECKS_COMPLETE.json",
                    "git_blob": "092c56eff9e758a3a83c31a6f457e25d964e5df3",
                    "sha256": "2c0b9f458ac29751e9b98a4402c797828cd57b5a4d1ee94b8fe07aceee4a0ff4",
                    "bytes": 689568,
                    "schema": "e8-seven-eight-foundation-independent-checks-v1",
                    "count": 1602,
                    "pass_field": "pass",
                    "pass_value": True
                }
            ],
            "custody": {
                "path": "reviews/SEVEN_EIGHT/SOURCE_CUSTODY.json",
                "git_blob": "7dfcb8eecfd6e5d2c44174daaa02c596a5bbd798",
                "sha256": "791f25c91ee0f347ec58da632d93b9e92218e4cedcae74cb84775742bd2be1f7",
                "bytes": 3215
            },
            "packet_schema": "e8-seven-eight-actual-seed2464-source-packet-v1",
            "api_schema": "e8-seven-eight-prefix-source-api-v1",
            "dependencies_schema": "e8-seven-eight-prefix-dependencies-v1",
            "packet_target_index": 0,
            "packet_api_file_path": "research/checkpoints/e8-seven-eight-actual-seed2464-source-v1/SOURCE_API.json",
            "peer_schema": "e8-seven-eight-foundation-independent-source-review-v1",
            "peer_status": "PASS_FOUNDATION_SOURCE_MATHEMATICS_API_TREE_AND_FULL_LIBRARY_REVIEW_ONLY_UNCOMPILED",
            "check_count": 1602,
            "custody_schema": "e8-seven-eight-foundation-independent-peer-custody-v1",
            "custody_expected_fields": {
                "schema": "e8-seven-eight-foundation-independent-peer-custody-v1",
                "status": "CLOSED_PASS_SOURCE_MATHEMATICS_API_TREE_AND_FULL_LIBRARY_ONLY_UNCOMPILED",
                "subject": {
                    "candidate": "93382b78bebe8bf621edf8062be90f6cb594fb41",
                    "tree": "d233c3bcb73b15fd4979149b89206d15090ddbbc",
                    "parent": "c83e6e4197656aa1161174a02c864ba4531dbc26",
                    "parent_tree": "6baa32449c10ba3c75ae0b3d9a98eabfb20291ae",
                    "source_packet": {
                        "git_blob": "e8d4711b519dd3ac72b54720cbbab1bd29566695",
                        "sha256": "78ace68c2a8f7c5966ea54dee3f096e47abfa226974aba23f01e4da15ea7028e",
                        "bytes": 22408
                    },
                    "source": {
                        "git_blob": "235c75075a0ffda0203f8535fe0691defca9f816",
                        "sha256": "7b2f998b901d4de4cf825c4701b678a6673e30b5e55cefd8bf5995913f76aad3",
                        "bytes": 14792
                    }
                },
                "review": {
                    "git_blob": "31a2c53547e29b318292e2da231fd466779478f7",
                    "sha256": "014f45dadcbcc4a27ec1642de7c6dcfb9cb389cb6ceb9b61c236a043c011a668",
                    "bytes": 13688
                },
                "checks": {
                    "git_blob": "092c56eff9e758a3a83c31a6f457e25d964e5df3",
                    "sha256": "2c0b9f458ac29751e9b98a4402c797828cd57b5a4d1ee94b8fe07aceee4a0ff4",
                    "bytes": 689568
                },
                "check_count": 1602,
                "findings": 24,
                "manifest": {
                    "git_blob": "ea6939702ef8815a41f7b845d9e036ad38d479f4",
                    "sha256": "b21017b4189f535929f95a2e97ee50562c949dda304429375380ab33204b59ba",
                    "bytes": 217578
                },
                "index_page": "page_c77e8d28266c8191a8fff46f4e87d6f2",
                "index_url": "https://chatgpt.com/space/page_c77e8d28266c8191a8fff46f4e87d6f2",
                "manifest_pages": [
                    "page_dffb69cc39e08191a22159a85aa22ccf"
                ],
                "payload_pages": [
                    "page_b5c265be3c2881919defa3a7a3d1b2b7",
                    "page_a9b1bf3d20408191b1917505aa90b49c",
                    "page_43afb03f74f08191b103d2a7552b2cc3",
                    "page_ec7428581de08191bc89efe26747aca9",
                    "page_b063b8d685e48191a4718845bab4b43c",
                    "page_4a2ced80e71081919771f03094646cb2",
                    "page_6c350ade5d308191ac098bcd8096fa20",
                    "page_90ed3e60e3508191813512384b5026b8"
                ],
                "full_payload_count": 13,
                "full_payload_bytes": 2188599,
                "full_fragments": 152,
                "all_peer_payloads_exact": True,
                "peer_full_reassembly_checks": 165,
                "manifest_full_reassembly_checks": 16,
                "review_scope": {
                    "foundation_endpoint_count": 1,
                    "companion_mathematics_reviewed": False,
                    "whole_candidate_and_companion_bytes_preserved": True,
                    "accepted_dependencies_checked": 101,
                    "no_pending_foundation_provider": True
                },
                "author_unit": {
                    "manifest": {
                        "git_blob": "83ac6808a2e11413d5be9682809a1f3c770d4dc8",
                        "sha256": "0db08b03f19e13923ceb2a2dc17687e038fca5256498ce60dbe6fc4022a54a8a",
                        "bytes": 144253
                    },
                    "custody": {
                        "git_blob": "8fd203092de753e6523435de6e6813769bcc1bf9",
                        "sha256": "9f092fbaf0470fa01f00ec5e073eec8fa9db8061720f2e6f05afc8c0d56bb950",
                        "bytes": 4196
                    },
                    "full_payload_count": 39,
                    "full_payload_bytes": 2376252,
                    "fragments": 218,
                    "pages": 16
                },
                "blockers": [],
                "source_changes_requested": [],
                "metadata_changes_requested": [],
                "actions": {
                    "original_acquisitions": 0,
                    "opaque_body_reads": 0,
                    "lean_execution": 0,
                    "proof_replay": 0,
                    "runtime": 0,
                    "refs": 0,
                    "source_edits": 0
                }
            }
        },
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions": {
            "packet": {
                "path": "sources/POST_SEVEN/SOURCE_PACKET.json",
                "git_blob": "06ac6c5dd083b9069f0db4a4b0ec96f2c7a094fb",
                "sha256": "d0562e137eee6aa2bc836bde1c2a5803ea732bc762b753f143d61b5284c8d764",
                "bytes": 25901
            },
            "api": {
                "path": "sources/POST_SEVEN/SOURCE_API.json",
                "git_blob": "df25cb6bf5f14fe71fef697ee0bc57e94b8d32a0",
                "sha256": "e306a2adc828d79ade2fd41362a0c9d103d0ee12b012998bce3d937eeba314d4",
                "bytes": 150139
            },
            "dependencies": {
                "path": "sources/POST_SEVEN/DEPENDENCIES.json",
                "git_blob": "e7ec4e223fe96a76deccc1d0dea1b723c810a564",
                "sha256": "745ffe70eac16c896c5b43bb720e6ba534b7c06827e53e82b619fa174f44de8f",
                "bytes": 153555
            },
            "peer": {
                "path": "reviews/POST_SEVEN/SOURCE_REVIEW.json",
                "git_blob": "15102faac4c6553ca9b673f6c1b2212de80f1fa2",
                "sha256": "92009049071060cfcc9d7ef6b68412858f1a585d230bf32ddd1ff0796094271e",
                "bytes": 15623
            },
            "check_sets": [
                {
                    "path": "reviews/POST_SEVEN/SOURCE_CHECKS_COMPLETE.json",
                    "git_blob": "9a9551ba3ad62f56eab615c7de53e9d5e300468d",
                    "sha256": "735470585a7407663e765b2b5314e77246fa3fa7ede6e231fb700eaf8314c183",
                    "bytes": 775386,
                    "schema": "e8-postseven-independent-checks-v1",
                    "count": 1820,
                    "pass_field": "pass",
                    "pass_value": True
                }
            ],
            "custody": {
                "path": "reviews/POST_SEVEN/SOURCE_CUSTODY.json",
                "git_blob": "e3513e099ead8823dad4c57fba7902ca49a5d6a6",
                "sha256": "21eec891933a7e73fc32e973c7d3e646465e967972a8d101dbf1fdcc9f9f7342",
                "bytes": 3463
            },
            "packet_schema": "e8-residue-one-remaining-source-packet-v1",
            "api_schema": "e8-residue-one-source-api-v1",
            "dependencies_schema": "e8-post-seven-prefix-restrictions-dependencies-v1",
            "packet_target_index": 0,
            "packet_api_file_path": "research/checkpoints/e8-residue-one-remaining-prefixes-source-v1/SOURCE_API.json",
            "peer_schema": "e8-postseven-standalone-independent-source-review-v1",
            "peer_status": "PASS_STANDALONE_SOURCE_MATHEMATICS_API_INVERSE_TREE_AND_FULL_LIBRARY_REVIEW_ONLY_UNCOMPILED",
            "check_count": 1820,
            "custody_schema": "e8-postseven-standalone-independent-peer-custody-v1",
            "custody_expected_fields": {
                "schema": "e8-postseven-standalone-independent-peer-custody-v1",
                "status": "CLOSED_PASS_STANDALONE_SOURCE_MATHEMATICS_API_TREE_AND_FULL_LIBRARY_ONLY_UNCOMPILED",
                "subject": {
                    "candidate": "6b9a808bb2c5319cb9a1bc5d16564d1116563b8a",
                    "tree": "6fec7430ff676b22e1498a9bd757ae9e657152bf",
                    "parent": "c83e6e4197656aa1161174a02c864ba4531dbc26",
                    "parent_tree": "6baa32449c10ba3c75ae0b3d9a98eabfb20291ae",
                    "source_packet": {
                        "git_blob": "06ac6c5dd083b9069f0db4a4b0ec96f2c7a094fb",
                        "sha256": "d0562e137eee6aa2bc836bde1c2a5803ea732bc762b753f143d61b5284c8d764",
                        "bytes": 25901
                    },
                    "source": {
                        "git_blob": "5a7010f54a3f1fe30b33eaaef573c41abc0e3def",
                        "sha256": "f333aa2c7c524a703ca03696487bb257634498aa52ba7b1f7fdff318af024099",
                        "bytes": 27234
                    }
                },
                "review": {
                    "git_blob": "15102faac4c6553ca9b673f6c1b2212de80f1fa2",
                    "sha256": "92009049071060cfcc9d7ef6b68412858f1a585d230bf32ddd1ff0796094271e",
                    "bytes": 15623
                },
                "checks": {
                    "git_blob": "9a9551ba3ad62f56eab615c7de53e9d5e300468d",
                    "sha256": "735470585a7407663e765b2b5314e77246fa3fa7ede6e231fb700eaf8314c183",
                    "bytes": 775386
                },
                "check_count": 1820,
                "findings": 27,
                "manifest": {
                    "git_blob": "ffa52a869311bcbd3229aa202e291668f2dd1324",
                    "sha256": "536c0c3333dcb167d088dcc2cf1bce1654f8c3cfdd567903a2f59fdf6532c7bc",
                    "bytes": 249276
                },
                "index_page": "page_10c634a40cd08191aa34136bfb90b558",
                "index_url": "https://chatgpt.com/space/page_10c634a40cd08191aa34136bfb90b558",
                "manifest_pages": [
                    "page_62f0e5a47ff0819194d1e1ec1aa5acdf"
                ],
                "payload_pages": [
                    "page_33110f1dbf1081918e6f29b2e8bc3f33",
                    "page_ec9a7a0abc508191aeb79da2a316e92a",
                    "page_068909905a708191bc54fd08990b6357",
                    "page_b80f1a09c1148191a20d935bdb609cde",
                    "page_94dd08fe8704819183186a847e47e59b",
                    "page_f8220531ca9081919acd7556713228cc",
                    "page_eb14b34e211c81918e5b725ac25d8f99",
                    "page_258d0ea8833c8191af83410c74d5e91b",
                    "page_81008d371b1c819184bc0fa86d5c1f5e"
                ],
                "full_payload_count": 15,
                "full_payload_bytes": 2515822,
                "full_fragments": 174,
                "all_peer_payloads_exact": True,
                "peer_full_reassembly_checks": 189,
                "manifest_full_reassembly_checks": 18,
                "scope": {
                    "standalone_endpoint_count": 2,
                    "companion_mathematics_reviewed": False,
                    "whole_candidate_and_companion_bytes_preserved": True,
                    "accepted_dependencies_checked": 101,
                    "source_reviewed_uncompiled_foundation": {
                        "git_blob": "31a2c53547e29b318292e2da231fd466779478f7",
                        "sha256": "014f45dadcbcc4a27ec1642de7c6dcfb9cb389cb6ceb9b61c236a043c011a668",
                        "bytes": 13688
                    }
                },
                "author_unit": {
                    "manifest": {
                        "git_blob": "2e822cdd9b7c640c9314eb09ec21f7c7393e34e2",
                        "sha256": "9d76eed2b7ac3c9f9ed10755c36a5fe8ff26a08d00902eeccd1dcde217ca1405",
                        "bytes": 127385
                    },
                    "custody": {
                        "git_blob": "df64f29523dbd20379aad7275b943cc627c1b80e",
                        "sha256": "aaebd2b3b8e387d37ad2beae1c1daf8fb05cc4c47a5aa9fe98515f68413866f0",
                        "bytes": 10900
                    },
                    "full_payload_count": 52,
                    "full_payload_bytes": 3328073,
                    "fragments": 304,
                    "pages": 22
                },
                "blockers": [],
                "source_changes_requested": [],
                "metadata_changes_requested": [],
                "actions": {
                    "original_acquisitions": 0,
                    "opaque_body_reads": 0,
                    "lean_execution": 0,
                    "proof_replay": 0,
                    "runtime": 0,
                    "refs": 0,
                    "source_edits": 0,
                    "graph_census": 0
                }
            }
        },
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion": {
            "packet": {
                "path": "sources/FIFTEEN/SOURCE_PACKET.json",
                "git_blob": "4715994b4ea50558f3a7517ed783497ad60b8fb5",
                "sha256": "af0d57858282ae3cb791507c2ae7f2ced6caf901b59874b85735ced31ee1788d",
                "bytes": 32081
            },
            "api": {
                "path": "sources/FIFTEEN/SOURCE_API.json",
                "git_blob": "3f3b30f410dd6e1c976eab737c84b12151377e80",
                "sha256": "d6741274f875a955eebd38febeaeed0bbcbef285387a321750e12b06109dbf26",
                "bytes": 120358
            },
            "dependencies": {
                "path": "sources/FIFTEEN/DEPENDENCIES.json",
                "git_blob": "31d0a757f53c4a116631cb388e5bcbf57afe5d21",
                "sha256": "9955653c5e3b7ed5b8f34b4af59bc0adcb7eff2016c9f9d9939fdf41b52f814a",
                "bytes": 154712
            },
            "peer": {
                "path": "reviews/FIFTEEN/SOURCE_REVIEW.json",
                "git_blob": "4e82127c47d458430e0892f101022d8ed0d003ec",
                "sha256": "15066b7ae43759635dbcb4aeb72263a91b0dfc4120c556fb5b86e203726da609",
                "bytes": 9505
            },
            "check_sets": [
                {
                    "path": "reviews/FIFTEEN/SOURCE_CHECKS_SOURCE_API_DEPENDENCY.json",
                    "git_blob": "73743606c8b9d8318c7b393dfc1c3c3830d71b60",
                    "sha256": "97c946521b672252ced88f7009b29b4498d64d94044de2d10c13d31fc24dfe8b",
                    "bytes": 76573,
                    "schema": "e8-late-fifteen-root-source-api-dependencies-checks-v1",
                    "count": 364,
                    "pass_field": "result",
                    "pass_value": "PASS"
                },
                {
                    "path": "reviews/FIFTEEN/SOURCE_CHECKS_INDEPENDENT_MATHEMATICAL_REVIEW.json",
                    "git_blob": "1eba8d628f353ba016b1786c9d5d337401e89b3d",
                    "sha256": "8a362c6fee529c5bd9bb5b25ab8d0741d083c8eba7c28360fdac611ead77f8b2",
                    "bytes": 13808,
                    "schema": "e8-late-fifteen-independent-mathematical-source-review-v1",
                    "count": 22,
                    "pass_field": "result",
                    "pass_value": "PASS"
                },
                {
                    "path": "reviews/FIFTEEN/SOURCE_CHECKS_COMPLETE_ADDITIVE_TREE.json",
                    "git_blob": "e739f1fa5ff1a70bb837d8f26afe65b0925aab64",
                    "sha256": "f37918c7015d2dc53269103e20a3acb568adf22f6d781980290685f54643d69b",
                    "bytes": 309686,
                    "schema": "p196.root-independent-additive-overlay.v1",
                    "count": 134,
                    "pass_field": "result",
                    "pass_value": "PASS"
                },
                {
                    "path": "reviews/FIFTEEN/SOURCE_CHECKS_FULL_LIBRARY_REASSEMBLY.json",
                    "git_blob": "e558993d59dfc6aaf176d2aaa92cc837a6381368",
                    "sha256": "43f35b278b9787547ee765d6b3baf9fee9829db8e974c1a29b1eb683cd13f0ac",
                    "bytes": 206583,
                    "schema": "e8-late-fifteen-root-complete-library-reassembly-v1",
                    "count": 781,
                    "pass_field": "result",
                    "pass_value": "PASS"
                }
            ],
            "custody": {
                "path": "reviews/FIFTEEN/SOURCE_CUSTODY.json",
                "git_blob": "c9e982958f6cc0bb67e275c1b238d0ca6a1e279b",
                "sha256": "2b960caa5e6cad686e265e34f30ab4fe9c81ecc0dcee37549d20ef734b71436e",
                "bytes": 1647
            },
            "packet_schema": "e8-fifteen-late-crop-exclusion-source-packet-v1",
            "api_schema": "e8-fifteen-late-crop-source-api-v1",
            "dependencies_schema": "e8-fifteen-late-crop-exclusion-dependencies-v1",
            "packet_target_index": 0,
            "packet_api_file_path": "research/checkpoints/e8-fifteen-late-crop-exclusion-source-v1/SOURCE_API.json",
            "peer_schema": "e8-fifteen-late-crop-root-independent-source-review-v1",
            "peer_status": "PASS_SOURCE_ONLY_UNCOMPILED",
            "check_count": 1301,
            "custody_schema": "e8-root-independent-source-genuine-custody-v1",
            "custody_expected_fields": {
                "schema": "e8-root-independent-source-genuine-custody-v1",
                "status": "PASS_SOURCE_ONLY_UNCOMPILED",
                "root": {
                    "git_blob": "4e82127c47d458430e0892f101022d8ed0d003ec",
                    "sha256": "15066b7ae43759635dbcb4aeb72263a91b0dfc4120c556fb5b86e203726da609",
                    "bytes": 9505
                },
                "source": {
                    "git_blob": "461e00ce12255545fa380ebc5efca87cc0079e65",
                    "sha256": "a4d87edcaf40ef302ea195bbdaf2fe0ec121dfec3d4f1e1603d95439e3605a9c",
                    "bytes": 20940
                },
                "composition_source": {
                    "git_blob": "81f058740daf937b5c202b0c3ddd27f8712bbbf8",
                    "sha256": "8aa5e7c384bdb44a3f803e50ee3e879a29f0a23d9b20bb899c9e4fe0a4ad0218",
                    "bytes": 1744
                },
                "source_packet": {
                    "git_blob": "4715994b4ea50558f3a7517ed783497ad60b8fb5",
                    "sha256": "af0d57858282ae3cb791507c2ae7f2ced6caf901b59874b85735ced31ee1788d",
                    "bytes": 32081
                },
                "candidate": "2cdd8fd742d7e75e157ac5793fbb7312208f4f91",
                "tree": "1c99ead41db7d28ab5dd3b8ada7abbdc581e2a3f",
                "check_count": 1301,
                "finding_count": 8,
                "manifest": {
                    "git_blob": "4b6085ccc843f14ed48edf2c407fe7dce348b337",
                    "sha256": "dc10201a5fe61b9eb5544560637c3d6a2caf4f2451ea1b06a788ebb570dccaef",
                    "bytes": 29104
                },
                "manifest_pages": [
                    "page_ccb213bcbcb88191a7e5e6684c523230"
                ],
                "payload_pages": [
                    "page_d4b859b1592c8191913697af5825d660",
                    "page_4d27598016ac8191b10718156493e45b",
                    "page_19652bd86fcc81919bd0960bd663db87"
                ],
                "payload_count": 5,
                "total_bytes": 616155,
                "fragment_count": 46,
                "all_full_payloads_read_back": True,
                "source_changes_requested": [],
                "metadata_changes_requested": [],
                "native_result": None,
                "accepted_new_objects": 0
            }
        }
    },
    "complete101_binding": {
        "path": "dependencies/COMPLETE_REQUIRED_ACCEPTED101.json",
        "git_blob": "16253553c41362c6620d5911103e83d8defa70f9",
        "sha256": "283c7865aca93bea6c69b64490945579f6f58ab21d5b3e078fe83b8227ece806",
        "bytes": 156929
    },
    "component_packet": {
        "path": "component/SOURCE_PACKET.json",
        "git_blob": "6e46d6615a120eab0c9797ac22cc67fadecc069d",
        "sha256": "0698f4d6d850e2a60078d9ae30926e5f41acdd98e52135baa5e96b57c0644876",
        "bytes": 23699
    },
    "component_profile": {
        "path": "component/DEPLOYMENT_PROFILE.json",
        "git_blob": "06aaff7e8f3b864b302d0c51bf779bafefd9e03c",
        "sha256": "b26feb3477e7e00de5bde6f0e7282b2a20e998beb8fe58acbbd56bf3f8708201",
        "bytes": 40687
    },
    "component_api": {
        "path": "component/SOURCE_API.json",
        "git_blob": "9267d6d42493ff86d2c6069b453152165c5d5fa4",
        "sha256": "7b86933b7180a814dc7cbb26e6b4bd42092a3a863a51573bda2350cf0ce149a0",
        "bytes": 55508
    },
    "component_dependencies": {
        "path": "component/DEPENDENCIES.json",
        "git_blob": "74ca338db2fb96839c6f89a9a41763f9903ddb1a",
        "sha256": "8d48d18ed92b603f3411dd0b821c831280d879f298574074ea3158661738d1d6",
        "bytes": 301939
    },
    "root_admission": {
        "path": "reviews/CROP623_ROOT_ADMISSION.json",
        "git_blob": "ce91205476bab107551fc57f711d0e2ce9f44193",
        "sha256": "84d2bf9a9149c3433c0b68ca3eccedd06c65b2dcf5a2a8901f84a37bb0a405c2",
        "bytes": 96706
    },
    "Crop_root_proof": {
        "path": "reviews/CROP_ROOT_PROOF_ACCEPTANCE.json",
        "git_blob": "16f47dbcc4847dbb3fcf0672d50f70e388cd6084",
        "sha256": "cea4d11a4be2c6ecf4554c535ff67fba9193a6b9801ba5241da8620a200638e4",
        "bytes": 9214
    },
    "historical_Crop_native_result_intake": {
        "path": "history/intake_after_scalar_moving622_ebb307.py",
        "git_blob": "ea5b53ba4df14b96149687affd4cd36ce0b9162e",
        "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
        "bytes": 73969
    },
    "fresh_data_write_count": 58,
    "exact_pending_ancestors": {
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion": [],
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions": [
            "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"
        ],
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion": [
            "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
            "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"
        ]
    },
    "original622_authority": {
        "path": "dependencies/ORIGINAL622_MODULES.json",
        "git_blob": "15acb7d1388025ec7c8ab92f17d066e2d38bf37c",
        "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
        "bytes": 1811540
    },
    "historical_component_target_order": [
        "P196.NeutralNineCap.EightBulkPhaseEightPredecessorCore",
        "P196.NeutralNineCap.EightBulkPhaseEightLeftBoundaryReachability"
    ],
    "original_dependency_count": 100,
    "accepted_crop_count": 1,
    "accepted_Crop_is_preserved_input_only": True,
    "normalization_repair": {
        "schema": "e8-three-source-normalization-repair-fixed-binding-v1",
        "status": "EXACT_CURRENT_THREE_REPAIR_SOURCES_REVIEWED_UNCOMPILED",
        "source_packet": {
            "path": "repair/CURRENT_SOURCE_PACKET.json",
            "git_blob": "28ea1c45ce75a24358045f7dfdbb9a70e70ca1d9",
            "sha256": "94420dbbb848560fe439457b85931cc2efa2b75a8e3db36ef4c44260710dcc91",
            "bytes": 28275
        },
        "source_api": {
            "path": "repair/CURRENT_SOURCE_API.json",
            "git_blob": "8daa5773856448858962260686e73e64b52c9d58",
            "sha256": "b5146a12856323e62947b5a4835bfee2645a62666d4d0ea0c0cea4126409fdba",
            "bytes": 393649
        },
        "dependencies": {
            "path": "repair/COMPLETE_DEPENDENCIES.json",
            "git_blob": "701f6e7110cb8802c0659c5604b339d404ca2cf6",
            "sha256": "77a73f8772e0f8f26d19c8afae19025e28bcec895f83e509bb849ea087b29bb8",
            "bytes": 304827
        },
        "author_custody": {
            "path": "repair/AUTHOR_CUSTODY.json",
            "git_blob": "cbca139e74990443bcd04a2aadfdcf759fdd1030",
            "sha256": "3c2aa205d55a39737f8d0687f0b3cc181fcc0909c566c7e781b84def23218d97",
            "bytes": 3471
        },
        "root_review": {
            "path": "repair/ROOT_INTERFACE_REVIEW.json",
            "git_blob": "20c5cea2d37f0f5e6a390451caf340e11ca01c6d",
            "sha256": "b5bbc3bb681775926c4c922839b3e8a198bf02ef206f6d9873abbd3bd0ca4ca1",
            "bytes": 4019
        },
        "root_checks": {
            "path": "repair/ROOT_INTERFACE_CHECKS.json",
            "git_blob": "2994ad02315fcd9ba8dffe28095a17b5426e9a97",
            "sha256": "a373f68f46e1fecaa67d42b0e1f77db619cbcf7d56a77246b9df54d5d4d001b5",
            "bytes": 34533
        },
        "observed_native_failure": {
            "path": "repair/OBSERVED_NATIVE_FAILURE.json",
            "git_blob": "63668b7df9c52b241b5ab3d9776da16d5d309b67",
            "sha256": "552430e65c006057f4f8372f2e593fb07aa82499125477cd2a698352b148f6d1",
            "bytes": 3712
        },
        "root_expected_fields": {
            "schema": "p196.e8.native3-normalization-repair.root-source-interface.v1",
            "status": "ROOT_SOURCE_REPAIR_INTERFACE_PASS_UNCOMPILED",
            "candidate": "81f5620d25c2b7cd2136b802017d975e851820e6",
            "tree": "3eac8c5ff3fd28e6004bf82887f5b13cdebc845e",
            "packet": {
                "git_blob": "28ea1c45ce75a24358045f7dfdbb9a70e70ca1d9",
                "sha256": "94420dbbb848560fe439457b85931cc2efa2b75a8e3db36ef4c44260710dcc91",
                "bytes": 28275
            },
            "API": {
                "git_blob": "8daa5773856448858962260686e73e64b52c9d58",
                "sha256": "b5146a12856323e62947b5a4835bfee2645a62666d4d0ea0c0cea4126409fdba",
                "bytes": 393649
            },
            "author_custody": {
                "git_blob": "cbca139e74990443bcd04a2aadfdcf759fdd1030",
                "sha256": "3c2aa205d55a39737f8d0687f0b3cc181fcc0909c566c7e781b84def23218d97",
                "bytes": 3471
            },
            "sources": [
                {
                    "module": "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
                    "source": {
                        "git_blob": "f8af73c3e8079e9598df54c3ebe30c6f68d07569",
                        "sha256": "1996f301272a2c2bef3dae33f6b42d01f64b3acaacdce8430da212f3f07853dd",
                        "bytes": 15062
                    },
                    "baseline_source": {
                        "git_blob": "235c75075a0ffda0203f8535fe0691defca9f816",
                        "sha256": "7b2f998b901d4de4cf825c4701b678a6673e30b5e55cefd8bf5995913f76aad3",
                        "bytes": 14792
                    },
                    "exact_inverse": {
                        "git_blob": "2708ad204642c22384380e16045072cad4f0c03c",
                        "sha256": "409c2492f7187468b3645934b47a1af37764ddfb2975bce4a6ceac215e93c2a5",
                        "bytes": 4028
                    }
                },
                {
                    "module": "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
                    "source": {
                        "git_blob": "927012fd0ef7ef5b09802464980f99a7a4dd115d",
                        "sha256": "1bb86fd3b095a1a09da0785d5c581faf8fe2c658f6e17eb1b6e7f89de41875ea",
                        "bytes": 27822
                    },
                    "baseline_source": {
                        "git_blob": "5a7010f54a3f1fe30b33eaaef573c41abc0e3def",
                        "sha256": "f333aa2c7c524a703ca03696487bb257634498aa52ba7b1f7fdff318af024099",
                        "bytes": 27234
                    },
                    "exact_inverse": {
                        "git_blob": "2a6259cbbbc0fa56185629970114d807c5e315fd",
                        "sha256": "a43eb16e8c52a9f9621441aa77d5b8e719392a7fdbe45f0643eba1826bd23889",
                        "bytes": 7550
                    }
                },
                {
                    "module": "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion",
                    "source": {
                        "git_blob": "983f1c5b55cd6fc4ba1a695eba1711f5db886d92",
                        "sha256": "2761c3fa42977183602c16a39fac96e120ffdbb102478963577714995b69d578",
                        "bytes": 21910
                    },
                    "baseline_source": {
                        "git_blob": "461e00ce12255545fa380ebc5efca87cc0079e65",
                        "sha256": "a4d87edcaf40ef302ea195bbdaf2fe0ec121dfec3d4f1e1603d95439e3605a9c",
                        "bytes": 20940
                    },
                    "exact_inverse": {
                        "git_blob": "c367489db9f83736ad3b8d255ddf2e9aba556410",
                        "sha256": "31475c7638fca86f0933546182578023874c3d82a021c23dee378490df6fcd6e",
                        "bytes": 11927
                    }
                }
            ],
            "checks": {
                "git_blob": "2994ad02315fcd9ba8dffe28095a17b5426e9a97",
                "sha256": "a373f68f46e1fecaa67d42b0e1f77db619cbcf7d56a77246b9df54d5d4d001b5",
                "bytes": 34533
            },
            "check_count": 272,
            "headers_preserved": 36,
            "entire_public_declarations_preserved": 5,
            "edit_groups": [
                7,
                13,
                21
            ],
            "semantic_changes": "Two record-literal layout changes 和39 definitional numeric-index normalizations only. No new assumptions, fields, imports, options, printed endpoints, graph queries, or axioms.",
            "observed_failure": {
                "git_blob": "63668b7df9c52b241b5ab3d9776da16d5d309b67",
                "sha256": "552430e65c006057f4f8372f2e593fb07aa82499125477cd2a698352b148f6d1",
                "bytes": 3712
            },
            "scope": {
                "targets": 3,
                "endpoints": 5,
                "required_accepted_records": 101,
                "same_cohort_pending_edges": 2
            },
            "verification_boundary": "235c failure is actual. Unrun5a/461 analogous source repairs are preventative. All current sources remain uncompiled; full current author custody is separately pinned.",
            "native_acceptance": None,
            "P196_status": "UNDECIDED"
        },
        "root_checks_schema": "p196.e8.native3-repair.independent-checks.v1",
        "root_checks_status": "PASS_SOURCE_ONLY",
        "targets": [
            {
                "module": "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
                "current_source": {
                    "path": "source/P196/NeutralNineCap/EightBulkSevenEightPrefixExclusion.lean",
                    "git_blob": "f8af73c3e8079e9598df54c3ebe30c6f68d07569",
                    "sha256": "1996f301272a2c2bef3dae33f6b42d01f64b3acaacdce8430da212f3f07853dd",
                    "bytes": 15062
                },
                "historical_source": {
                    "path": "repair/baseline/EightBulkSevenEightPrefixExclusion.lean",
                    "git_blob": "235c75075a0ffda0203f8535fe0691defca9f816",
                    "sha256": "7b2f998b901d4de4cf825c4701b678a6673e30b5e55cefd8bf5995913f76aad3",
                    "bytes": 14792
                },
                "exact_inverse": {
                    "path": "repair/inverse/FOUNDATION.json",
                    "git_blob": "2708ad204642c22384380e16045072cad4f0c03c",
                    "sha256": "409c2492f7187468b3645934b47a1af37764ddfb2975bce4a6ceac215e93c2a5",
                    "bytes": 4028
                },
                "group_count": 7,
                "declaration_count": 8,
                "public_endpoint_count": 1
            },
            {
                "module": "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
                "current_source": {
                    "path": "source/P196/NeutralNineCap/EightBulkPostSevenPrefixRestrictions.lean",
                    "git_blob": "927012fd0ef7ef5b09802464980f99a7a4dd115d",
                    "sha256": "1bb86fd3b095a1a09da0785d5c581faf8fe2c658f6e17eb1b6e7f89de41875ea",
                    "bytes": 27822
                },
                "historical_source": {
                    "path": "repair/baseline/EightBulkPostSevenPrefixRestrictions.lean",
                    "git_blob": "5a7010f54a3f1fe30b33eaaef573c41abc0e3def",
                    "sha256": "f333aa2c7c524a703ca03696487bb257634498aa52ba7b1f7fdff318af024099",
                    "bytes": 27234
                },
                "exact_inverse": {
                    "path": "repair/inverse/POST_SEVEN.json",
                    "git_blob": "2a6259cbbbc0fa56185629970114d807c5e315fd",
                    "sha256": "a43eb16e8c52a9f9621441aa77d5b8e719392a7fdbe45f0643eba1826bd23889",
                    "bytes": 7550
                },
                "group_count": 13,
                "declaration_count": 13,
                "public_endpoint_count": 2
            },
            {
                "module": "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion",
                "current_source": {
                    "path": "source/P196/NeutralNineCap/EightBulkFifteenPrefixExclusion.lean",
                    "git_blob": "983f1c5b55cd6fc4ba1a695eba1711f5db886d92",
                    "sha256": "2761c3fa42977183602c16a39fac96e120ffdbb102478963577714995b69d578",
                    "bytes": 21910
                },
                "historical_source": {
                    "path": "repair/baseline/EightBulkFifteenPrefixExclusion.lean",
                    "git_blob": "461e00ce12255545fa380ebc5efca87cc0079e65",
                    "sha256": "a4d87edcaf40ef302ea195bbdaf2fe0ec121dfec3d4f1e1603d95439e3605a9c",
                    "bytes": 20940
                },
                "exact_inverse": {
                    "path": "repair/inverse/FIFTEEN.json",
                    "git_blob": "c367489db9f83736ad3b8d255ddf2e9aba556410",
                    "sha256": "31475c7638fca86f0933546182578023874c3d82a021c23dee378490df6fcd6e",
                    "bytes": 11927
                },
                "group_count": 21,
                "declaration_count": 15,
                "public_endpoint_count": 2
            }
        ],
        "historical_source_review_qualification": "The inherited current_mathematical_reviews fields retain the exact historical source review interfaces and are checked against each historical_source. This current joint normalization authority and exact inverse bind the only three staged source texts.",
        "no_accepted_recompilation": True
    }
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/component/SOURCE_PACKET.json",
        "sha256": "0698f4d6d850e2a60078d9ae30926e5f41acdd98e52135baa5e96b57c0644876",
        "bytes": 23699
    },
    {
        "path": "bundle/component/DEPLOYMENT_PROFILE.json",
        "sha256": "b26feb3477e7e00de5bde6f0e7282b2a20e998beb8fe58acbbd56bf3f8708201",
        "bytes": 40687
    },
    {
        "path": "bundle/component/SOURCE_API.json",
        "sha256": "7b86933b7180a814dc7cbb26e6b4bd42092a3a863a51573bda2350cf0ce149a0",
        "bytes": 55508
    },
    {
        "path": "bundle/component/DEPENDENCIES.json",
        "sha256": "8d48d18ed92b603f3411dd0b821c831280d879f298574074ea3158661738d1d6",
        "bytes": 301939
    },
    {
        "path": "bundle/component/SOURCE_PREPARATION_CONTRACT.json",
        "sha256": "c8ff89ae2560360bbe06d3a0c42ca6f4f4ea898264989d896ffb265f24ac1ee3",
        "bytes": 7081
    },
    {
        "path": "bundle/component/CURRENT_INPUT_BINDINGS.json",
        "sha256": "102eec195f50b87a5be3feeb3ab7ce8e3095c7fd3f96947db78dd4b871a6538d",
        "bytes": 25266
    },
    {
        "path": "bundle/component/CONTROL_INVERSES.json",
        "sha256": "9fbb406c85d9ea567091dded864510360c9fbaa194c8242dd89f8efd8171b0ed",
        "bytes": 22167
    },
    {
        "path": "bundle/reviews/CROP623_ROOT_ADMISSION.json",
        "sha256": "84d2bf9a9149c3433c0b68ca3eccedd06c65b2dcf5a2a8901f84a37bb0a405c2",
        "bytes": 96706
    },
    {
        "path": "bundle/reviews/CROP_ROOT_PROOF_ACCEPTANCE.json",
        "sha256": "cea4d11a4be2c6ecf4554c535ff67fba9193a6b9801ba5241da8620a200638e4",
        "bytes": 9214
    },
    {
        "path": "bundle/reviews/CROP_RESULT_PEER.json",
        "sha256": "71e1921cace5b6132ba98b923cbab0e0ef1a42e0852b24b93045fc9bbc80e970",
        "bytes": 22944
    },
    {
        "path": "bundle/reviews/CROP_RESULT_CUSTODY.json",
        "sha256": "081725b4e1a3dca6643ef33edebc6ce180863b0bd1557c500da43aecbfd1f347",
        "bytes": 4741
    },
    {
        "path": "bundle/references/AcceptedCropClock.lean",
        "sha256": "87a4c4c05308714556e36cc5e130917d9fd97dcdb84f8d5ee81ff13a7297b803",
        "bytes": 25500
    },
    {
        "path": "bundle/history/intake_after_scalar_moving622_ebb307.py",
        "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
        "bytes": 73969
    },
    {
        "path": "bundle/history/ORIGINAL622_SOURCE_PINS.json",
        "sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
        "bytes": 6699
    },
    {
        "path": "bundle/sources/SEVEN_EIGHT/SOURCE_PACKET.json",
        "sha256": "78ace68c2a8f7c5966ea54dee3f096e47abfa226974aba23f01e4da15ea7028e",
        "bytes": 22408
    },
    {
        "path": "bundle/sources/SEVEN_EIGHT/SOURCE_API.json",
        "sha256": "7f7186db4cca8ae4f80443c69fcbc2e9cb6797a0b202331ebb715b5f4a510505",
        "bytes": 98052
    },
    {
        "path": "bundle/sources/SEVEN_EIGHT/DEPENDENCIES.json",
        "sha256": "8f6d399685e520f52457fca1a55981f5d1e3814590e9d0170d2f4c8204ed5dab",
        "bytes": 151857
    },
    {
        "path": "bundle/reviews/SEVEN_EIGHT/SOURCE_REVIEW.json",
        "sha256": "014f45dadcbcc4a27ec1642de7c6dcfb9cb389cb6ceb9b61c236a043c011a668",
        "bytes": 13688
    },
    {
        "path": "bundle/reviews/SEVEN_EIGHT/SOURCE_CHECKS_COMPLETE.json",
        "sha256": "2c0b9f458ac29751e9b98a4402c797828cd57b5a4d1ee94b8fe07aceee4a0ff4",
        "bytes": 689568
    },
    {
        "path": "bundle/reviews/SEVEN_EIGHT/SOURCE_CUSTODY.json",
        "sha256": "791f25c91ee0f347ec58da632d93b9e92218e4cedcae74cb84775742bd2be1f7",
        "bytes": 3215
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkSevenEightPrefixExclusion.lean",
        "sha256": "1996f301272a2c2bef3dae33f6b42d01f64b3acaacdce8430da212f3f07853dd",
        "bytes": 15062
    },
    {
        "path": "bundle/sources/POST_SEVEN/SOURCE_PACKET.json",
        "sha256": "d0562e137eee6aa2bc836bde1c2a5803ea732bc762b753f143d61b5284c8d764",
        "bytes": 25901
    },
    {
        "path": "bundle/sources/POST_SEVEN/SOURCE_API.json",
        "sha256": "e306a2adc828d79ade2fd41362a0c9d103d0ee12b012998bce3d937eeba314d4",
        "bytes": 150139
    },
    {
        "path": "bundle/sources/POST_SEVEN/DEPENDENCIES.json",
        "sha256": "745ffe70eac16c896c5b43bb720e6ba534b7c06827e53e82b619fa174f44de8f",
        "bytes": 153555
    },
    {
        "path": "bundle/reviews/POST_SEVEN/SOURCE_REVIEW.json",
        "sha256": "92009049071060cfcc9d7ef6b68412858f1a585d230bf32ddd1ff0796094271e",
        "bytes": 15623
    },
    {
        "path": "bundle/reviews/POST_SEVEN/SOURCE_CHECKS_COMPLETE.json",
        "sha256": "735470585a7407663e765b2b5314e77246fa3fa7ede6e231fb700eaf8314c183",
        "bytes": 775386
    },
    {
        "path": "bundle/reviews/POST_SEVEN/SOURCE_CUSTODY.json",
        "sha256": "21eec891933a7e73fc32e973c7d3e646465e967972a8d101dbf1fdcc9f9f7342",
        "bytes": 3463
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkPostSevenPrefixRestrictions.lean",
        "sha256": "1bb86fd3b095a1a09da0785d5c581faf8fe2c658f6e17eb1b6e7f89de41875ea",
        "bytes": 27822
    },
    {
        "path": "bundle/sources/FIFTEEN/SOURCE_PACKET.json",
        "sha256": "af0d57858282ae3cb791507c2ae7f2ced6caf901b59874b85735ced31ee1788d",
        "bytes": 32081
    },
    {
        "path": "bundle/sources/FIFTEEN/SOURCE_API.json",
        "sha256": "d6741274f875a955eebd38febeaeed0bbcbef285387a321750e12b06109dbf26",
        "bytes": 120358
    },
    {
        "path": "bundle/sources/FIFTEEN/DEPENDENCIES.json",
        "sha256": "9955653c5e3b7ed5b8f34b4af59bc0adcb7eff2016c9f9d9939fdf41b52f814a",
        "bytes": 154712
    },
    {
        "path": "bundle/reviews/FIFTEEN/SOURCE_REVIEW.json",
        "sha256": "15066b7ae43759635dbcb4aeb72263a91b0dfc4120c556fb5b86e203726da609",
        "bytes": 9505
    },
    {
        "path": "bundle/reviews/FIFTEEN/SOURCE_CHECKS_SOURCE_API_DEPENDENCY.json",
        "sha256": "97c946521b672252ced88f7009b29b4498d64d94044de2d10c13d31fc24dfe8b",
        "bytes": 76573
    },
    {
        "path": "bundle/reviews/FIFTEEN/SOURCE_CHECKS_INDEPENDENT_MATHEMATICAL_REVIEW.json",
        "sha256": "8a362c6fee529c5bd9bb5b25ab8d0741d083c8eba7c28360fdac611ead77f8b2",
        "bytes": 13808
    },
    {
        "path": "bundle/reviews/FIFTEEN/SOURCE_CHECKS_COMPLETE_ADDITIVE_TREE.json",
        "sha256": "f37918c7015d2dc53269103e20a3acb568adf22f6d781980290685f54643d69b",
        "bytes": 309686
    },
    {
        "path": "bundle/reviews/FIFTEEN/SOURCE_CHECKS_FULL_LIBRARY_REASSEMBLY.json",
        "sha256": "43f35b278b9787547ee765d6b3baf9fee9829db8e974c1a29b1eb683cd13f0ac",
        "bytes": 206583
    },
    {
        "path": "bundle/reviews/FIFTEEN/SOURCE_CUSTODY.json",
        "sha256": "2b960caa5e6cad686e265e34f30ab4fe9c81ecc0dcee37549d20ef734b71436e",
        "bytes": 1647
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkFifteenPrefixExclusion.lean",
        "sha256": "2761c3fa42977183602c16a39fac96e120ffdbb102478963577714995b69d578",
        "bytes": 21910
    },
    {
        "path": "bundle/dependencies/COMPLETE_REQUIRED_ACCEPTED101.json",
        "sha256": "283c7865aca93bea6c69b64490945579f6f58ab21d5b3e078fe83b8227ece806",
        "bytes": 156929
    },
    {
        "path": "bundle/dependencies/ORIGINAL622_MODULES.json",
        "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
        "bytes": 1811540
    },
    {
        "path": "bundle/specification/THREE_SOURCE_TARGET_DESCRIPTOR.json",
        "sha256": "7bf48e625578cb0272812c69c775d0e31c9a29cdca8870d807cb55002d1fac5e",
        "bytes": 59439
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "7e9c20ea508d23b54b1eb687592307982a789cbc3b1284d310b04b3d0a483274",
        "bytes": 338273
    },
    {
        "path": "bundle/repair/CURRENT_SOURCE_PACKET.json",
        "sha256": "94420dbbb848560fe439457b85931cc2efa2b75a8e3db36ef4c44260710dcc91",
        "bytes": 28275
    },
    {
        "path": "bundle/repair/CURRENT_SOURCE_API.json",
        "sha256": "b5146a12856323e62947b5a4835bfee2645a62666d4d0ea0c0cea4126409fdba",
        "bytes": 393649
    },
    {
        "path": "bundle/repair/COMPLETE_DEPENDENCIES.json",
        "sha256": "77a73f8772e0f8f26d19c8afae19025e28bcec895f83e509bb849ea087b29bb8",
        "bytes": 304827
    },
    {
        "path": "bundle/repair/AUTHOR_CUSTODY.json",
        "sha256": "3c2aa205d55a39737f8d0687f0b3cc181fcc0909c566c7e781b84def23218d97",
        "bytes": 3471
    },
    {
        "path": "bundle/repair/ROOT_INTERFACE_REVIEW.json",
        "sha256": "b5bbc3bb681775926c4c922839b3e8a198bf02ef206f6d9873abbd3bd0ca4ca1",
        "bytes": 4019
    },
    {
        "path": "bundle/repair/ROOT_INTERFACE_CHECKS.json",
        "sha256": "a373f68f46e1fecaa67d42b0e1f77db619cbcf7d56a77246b9df54d5d4d001b5",
        "bytes": 34533
    },
    {
        "path": "bundle/repair/OBSERVED_NATIVE_FAILURE.json",
        "sha256": "552430e65c006057f4f8372f2e593fb07aa82499125477cd2a698352b148f6d1",
        "bytes": 3712
    },
    {
        "path": "bundle/repair/inverse/FOUNDATION.json",
        "sha256": "409c2492f7187468b3645934b47a1af37764ddfb2975bce4a6ceac215e93c2a5",
        "bytes": 4028
    },
    {
        "path": "bundle/repair/inverse/POST_SEVEN.json",
        "sha256": "a43eb16e8c52a9f9621441aa77d5b8e719392a7fdbe45f0643eba1826bd23889",
        "bytes": 7550
    },
    {
        "path": "bundle/repair/inverse/FIFTEEN.json",
        "sha256": "31475c7638fca86f0933546182578023874c3d82a021c23dee378490df6fcd6e",
        "bytes": 11927
    },
    {
        "path": "bundle/repair/baseline/EightBulkSevenEightPrefixExclusion.lean",
        "sha256": "7b2f998b901d4de4cf825c4701b678a6673e30b5e55cefd8bf5995913f76aad3",
        "bytes": 14792
    },
    {
        "path": "bundle/repair/baseline/EightBulkPostSevenPrefixRestrictions.lean",
        "sha256": "f333aa2c7c524a703ca03696487bb257634498aa52ba7b1f7fdff318af024099",
        "bytes": 27234
    },
    {
        "path": "bundle/repair/baseline/EightBulkFifteenPrefixExclusion.lean",
        "sha256": "a4d87edcaf40ef302ea195bbdaf2fe0ec121dfec3d4f1e1603d95439e3605a9c",
        "bytes": 20940
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/seven_fifteen_three_crop62302_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/seven_fifteen_three_crop62302"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-seven-fifteen-three-crop623-02"
COHORT_ID = "seven_fifteen_three_crop62302"
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
    "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
    "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion": {
        "module": "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkSevenEightPrefixExclusion.lean",
        "sha256": "1996f301272a2c2bef3dae33f6b42d01f64b3acaacdce8430da212f3f07853dd",
        "bytes": 15062,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns",
            "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkSevenEightPrefixExclusion.returning_phase_eight_seven_eight_eighteen_pair_impossible"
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
    "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions": {
        "module": "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkPostSevenPrefixRestrictions.lean",
        "sha256": "1bb86fd3b095a1a09da0785d5c581faf8fe2c658f6e17eb1b6e7f89de41875ea",
        "bytes": 27822,
        "imports": [
            "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkPostSevenPrefixRestrictions.returning_phase_eight_seven_seventeen_eighteen_pair_impossible",
            "NeutralNineCap.EightBulkPostSevenPrefixRestrictions.returning_phase_eight_fifteen_prefix_late_profile"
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
    "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion": {
        "module": "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkFifteenPrefixExclusion.lean",
        "sha256": "2761c3fa42977183602c16a39fac96e120ffdbb102478963577714995b69d578",
        "bytes": 21910,
        "imports": [
            "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkFifteenPrefixExclusion.returning_phase_thirteen_two_fifteen_profiles_impossible",
            "NeutralNineCap.EightBulkFifteenPrefixExclusion.returning_phase_eight_fifteen_six_sixteen_eighteen_pair_impossible"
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
    }
}
EXPECTED_COUNTS = {
    "modules": 3,
    "restoration_modules": 0,
    "new_proof_modules": 3,
    "literal_data_modules": 0,
    "printed_endpoints": 5,
    "restored_endpoints": 0,
    "new_endpoints": 5
}
EXPECTED_SCOPE = {
    "graph_query": False,
    "reused_pairs": 623,
    "accepted_sources_repeated": False,
    "accepted_sources_recompiled": False,
    "accepted_sources_replayed": False,
    "source_only": True,
    "new_sources_uncompiled": True,
    "mathematical_acceptance_claimed": False,
    "literal_modules": 0,
    "proof_modules": 3,
    "printed_endpoints": 5,
    "endpoint_counts": [
        1,
        2,
        2
    ],
    "accepted_dependency_count": 101,
    "original_dependency_count": 100,
    "accepted_Crop_dependency_count": 1,
    "per_source_dependency_counts": {
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion": 101,
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions": 101,
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion": 101
    },
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions",
            "imports": [
                "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion",
            "imports": [
                "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"
            ]
        }
    ],
    "requires_LocalColumns": True,
    "requires_accepted_CropClock": True,
    "pending_external_source_dependencies": [],
    "no_all_path_or_realizability_claim": True,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED",
    "actual_crop623_bound": True,
    "native_consumer_dispatch_source_closed": False,
    "exact_pending_ancestors": {
        "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion": [],
        "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions": [
            "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"
        ],
        "P196.NeutralNineCap.EightBulkFifteenPrefixExclusion": [
            "P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion",
            "P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions"
        ]
    },
    "native_consumer_dispatch_required_after_actual_source_freeze": True,
    "accepted_Crop_is_preserved_input_only": True,
    "excluded_companions": [
        "P196.NeutralNineCap.EightBulkMarginTwoSeed2464Exclusion",
        "P196.NeutralNineCap.EightBulkMarginTwoResidueOneRemaining",
        "P196.NeutralNineCap.EightBulkMarginTwoResidueOneExclusion"
    ]
}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "staging", "limits"}

INPUT_VALIDATOR_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INPUT_VALIDATOR_SHA = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
INPUT_PROFILE = {
    "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
    "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
    "bytes": 44980
}
INPUT_PLAN_VALUE = {
    "schema": "e8-native-passed-prefix-intake-plan-v1",
    "execution_mode": "native_metadata_intake",
    "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
    "intake_sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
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
    "status": "ORIGINAL_CROPCLOCK_ACTUAL_NATIVE_RESULT_INPUT_PLAN",
    "transport_artifact": {
        "bytes": 25833463,
        "sha256": "6edb088e0056ca32c257eadb519a49c7350575c688b3617bfb59c451b822af68",
        "gate_prefix": "gate",
        "gate_manifest": "gate/artifact_files.json",
        "gate_manifest_sha256": "7b74253c6ecd61603934115d0aac1e8bee9445ab5cdb29dbecee132f8bc288ef",
        "gate_manifest_entries": 1798,
        "execution_sha256": "4faa026d36ef41988b5928992e5dd590a0ca54c28abe2c2d8a6e76e90f394e5a",
        "source_plan_sha256": "990beea0dfb18d1b8eb8ccf40190704c3ac07968e111bb78649956a937dfe4f5",
        "master_status": "passed",
        "source_commit": "68899da4f782815151d8e4cd8d5b27df6b05e280",
        "baseline_intake_prefix": None,
        "baseline_intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
        "baseline_modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
        "baseline_pair_count": 622,
        "accepted_target_order": [
            "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"
        ],
        "accepted_targets": {
            "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock": {
                "source_sha256": "87a4c4c05308714556e36cc5e130917d9fd97dcdb84f8d5ee81ff13a7297b803",
                "object_sha256": "9a9f0b18b90345a543d8330fe6efd057a161dedcfc48fae1cb76068e5e8e07f4",
                "receipt_sha256": "a1e3239c42b3bc72ba2dcb4aa593a8bc5d597a5a2fdc2058562f109ee4c994ef"
            }
        },
        "accepted_pair_count": 623,
        "execution_mode": "native",
        "native_run_id": "e8-native-scalar-moving622-cropclockrepair02-52039029530",
        "source_tree": "5cf4d8eb9effdb32de645c9c70421ee578771a5f",
        "native_context_sha256": "6f911694ebfd0092ab4047c3989a85c18637ab7f9acd951bc7a2cf2962cb3d4a",
        "baseline_source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
        "native_source_packet": {
            "prefix": "native_source",
            "manifest_sha256": "a47677ace5b483276a49faed86b850b2cb3db8a3bf13baf7c74227cb3b2c433f",
            "manifest_bytes": 547543,
            "bundle_sha256": "e88d5e79a8de91b1ea44b034445cf2b0006a664bb58a9befcb55d7bc71e23481",
            "bundle_bytes": 5299288,
            "delta_sha256": "8a1ebf8d94515b6c8c60c3d1e44bfab7f651a7d219481a12f199afdae43f7567",
            "delta_bytes": 12903196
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
    "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
    "bytes": 78898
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
        "role": "current_crop623_input_and_future_result_intake",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
        "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
        "bytes": 78898,
        "control_path": "research/ci/e8_projected_core_consumer_crop623_v1/fixed_input/intake_after_scalar_moving622_v1.py"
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
        need(repo == controls / "e8-seven-fifteen-three-crop623-checkout", "Unexpected nested source checkout")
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
    need(manifest["schema"] == "e8-seven-fifteen-three-crop623-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 55 and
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
         sorted(expected, key=lambda item: item["path"]), "Exact 55-input copy readback differs")
    plan = read_json(regular(bundle, "proof_plan.json"))
    need(sha(bundle / "proof_plan.json") == STAGING["proof_plan"]["sha256"] and
         (bundle / "proof_plan.json").stat().st_size == STAGING["proof_plan"]["bytes"],
         "Closed source-plan bytes differ")
    return bundle, plan

def scoped_endpoints(text, expected, literal=False):
    ns = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
    ends = re.findall(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", text, re.M)
    assert len(ns) == 1 and ends == ns
    active, closed, resolved = None, False, []
    for line in text.splitlines():
        begin = re.fullmatch(r"\s*namespace\s+([A-Za-z0-9_.]+)\s*", line)
        end = re.fullmatch(r"\s*end\s+([A-Za-z0-9_.]+)\s*", line)
        printed = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*", line)
        if begin:
            assert active is None and not closed
            active = begin[1]
        elif end:
            assert active == end[1]
            active = None
            closed = True
        elif printed:
            if active == ns[0]:
                name = printed[1] if "." in printed[1] else active+"."+printed[1]
            else:
                assert active is None and closed and not literal
                bindings = [TARGET_BINDINGS[module] for module in (
                    "P196.NeutralNineCap.EightBulkFourEdgeLocalCycles",
                    "P196.NeutralNineCap.EightBulkRightBoundaryPorts",
                    "P196.NeutralNineCap.EightBulkAnchoredFourEdgeCertificates",
                    "P196.NeutralNineCap.EightBulkFullCapAlternatingExclusion",
                    "P196.NeutralNineCap.EightBulkPhaseSevenNineDefect")
                    if TARGET_BINDINGS[module]["endpoints"] == expected]
                assert len(bindings) == 1
                raw = text.encode("utf-8")
                assert (len(raw) == bindings[0]["bytes"] and
                        hashlib.sha256(raw).hexdigest() == bindings[0]["sha256"])
                name = printed[1]
                assert name in expected
            assert name.startswith(ns[0]+".")
            assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",name[len(ns[0])+1:])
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
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE,
         "New source plan remains unbound or has a different parent")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Crop_native_required_result_intake",
               "seven_fifteen_three_crop623_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE and
         new["scope"]["actual_crop623_bound"] is True and
         new["scope"]["native_consumer_dispatch_source_closed"] is False and
         new["scope"]["native_consumer_dispatch_required_after_actual_source_freeze"] is True,
         "Only the fixed three-source five-endpoint prefix scope is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current distinct Crop623 validator differs")
    need(new["historical_Crop_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969},
         "Historical accepted Crop native result-intake identity was changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 623, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Crop623 validation authority differs")
    extra = [{"path": item["path"], "sha256": item["sha256"], "bytes": item["bytes"]}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra,
         "Original465 complete evidence dictionaries were removed or rebound")
    extra_controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                      for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + extra_controls,
         "Original21 support files or seven fixed validator additions differ")
    stage = new["seven_fifteen_three_crop623_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_CROP623_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 101 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 100 and stage["accepted_crop_count"] == 1 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         stage["exact_pending_ancestors"] == STAGING["exact_pending_ancestors"] and
         stage["endpoint_counts"] == [1, 2, 2] and
         stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all101_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_Crop_proof_repetition"] is True and
         stage["accepted_Crop_is_preserved_input_only"] is True,
         "Current exact accepted101 and fixed same-cohort dependency graph differs")
    specification = read_json(pinned(bundle, {key: STAGING["closed_source_descriptor"][key]
                                            for key in ("path", "sha256", "bytes")}))
    need(specification["schema"] == "e8-seven-fifteen-three-crop623-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCES_AND_GENUINE_REVIEWS_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 3 and
         specification["scope"]["target_count"] == 3 and
         specification["scope"]["endpoint_count"] == 5 and
         specification["scope"]["endpoint_counts"] == [1, 2, 2] and
         specification["scope"]["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         specification["scope"]["exact_pending_ancestors"] == STAGING["exact_pending_ancestors"] and
         specification["scope"]["union_dependency_count"] == 101 and
         specification["scope"]["original_dependency_count"] == 100 and
         specification["scope"]["accepted_crop_count"] == 1 and
         specification["scope"]["pending_external_source_dependencies"] == [] and
         specification["scope"]["no_all_path_or_realizability_claim"] is True and
         specification["scope"]["accepted_Crop_is_preserved_input_only"] is True and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed three-source five-endpoint prefix descriptor differs")
    need(specification["current_source_reviews"] == stage["current_source_reviews"] ==
         STAGING["current_mathematical_reviews"] and
         set(STAGING["current_mathematical_reviews"]) == set(TARGET_ORDER),
         "Fixed three genuine source-review bindings differ")
    source_apis, source_packets, source_dependency_records = {}, {}, {}
    for original in specification["targets"]:
        name = original["module"]
        binding = STAGING["current_mathematical_reviews"][name]
        source_pin = original["historical_source"]
        source_packet = read_json(pinned(bundle, {key: binding["packet"][key]
                                               for key in ("path", "sha256", "bytes")}))
        source_api = read_json(pinned(bundle, {key: binding["api"][key]
                                            for key in ("path", "sha256", "bytes")}))
        source_dependencies = read_json(pinned(bundle, {key: binding["dependencies"][key]
                                                      for key in ("path", "sha256", "bytes")}))
        source_peer = read_json(pinned(bundle, {key: binding["peer"][key]
                                             for key in ("path", "sha256", "bytes")}))
        source_custody = read_json(pinned(bundle, {key: binding["custody"][key]
                                                for key in ("path", "sha256", "bytes")}))
        need(source_packet["schema"] == binding["packet_schema"] and
             source_api["schema"] == binding["api_schema"] and
             source_dependencies["schema"] == binding["dependencies_schema"] and
             binding["packet_target_index"] == 0 and len(source_packet["targets"]) == 2,
             "Exact standalone source schemas or companion-preserving packet differs: " + name)
        selected = source_packet["targets"][binding["packet_target_index"]]
        api_entries = [item["pin"] for item in source_packet["files"]
                       if item["path"] == binding["packet_api_file_path"]]
        need(selected["module"] == name and selected["source"] == source_api["source"] == source_pin and
             api_entries == [{key: binding["api"][key] for key in ("git_blob", "sha256", "bytes")}] and
             source_api["namespace"] == original["namespace"] and
             source_api["imports"] == original["imports"] and
             source_api["options"] == original["options"],
             "Exact standalone source packet, API, imports or namespace differs: " + name)
        need(source_peer["schema"] == binding["peer_schema"] and
             source_peer["status"] == binding["peer_status"] and
             binding["peer_status"].startswith("PASS_") and
             source_peer["source"] == source_pin and
             {key: source_peer["source_packet"][key] for key in ("git_blob", "sha256", "bytes")} ==
             {key: binding["packet"][key] for key in ("git_blob", "sha256", "bytes")} and
             source_peer["check_count"] == binding["check_count"] and
             source_peer.get("blockers", []) == [] and
             source_peer.get("source_changes_requested", []) == [] and
             source_peer.get("source_change_requested", False) is False,
             "Genuine independent source review differs: " + name)
        check_count = 0
        for check_binding in binding["check_sets"]:
            source_checks = read_json(pinned(bundle, {key: check_binding[key]
                                                     for key in ("path", "sha256", "bytes")}))
            need(source_checks["schema"] == check_binding["schema"] and
                 len(source_checks["checks"]) == check_binding["count"] and
                 all(item[check_binding["pass_field"]] == check_binding["pass_value"]
                     for item in source_checks["checks"]),
                 "Complete genuine source check set differs: " + name)
            check_count += len(source_checks["checks"])
        need(check_count == binding["check_count"] and
             source_custody["schema"] == binding["custody_schema"] and
             source_custody == binding["custody_expected_fields"],
             "Complete genuine check count or exact source-review custody differs: " + name)
        crop_name = "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"
        need(source_dependencies["original_count"] == 100 and
             len(source_dependencies["original622_records"]) == 100 and
             crop_name not in source_dependencies["original622_records"] and
             source_dependencies["accepted_dependency_count"] == 101 and
             [item["module"] for item in source_dependencies.get("pending_suppliers", [])] ==
             STAGING["exact_pending_ancestors"][name],
             "Exact original100 plus accepted Crop and earlier-target closure differs: " + name)
        for pending in source_dependencies.get("pending_suppliers", []):
            provider = next(item for item in specification["targets"]
                            if item["module"] == pending["module"])
            need(pending["source"] == provider["historical_source"] and
                 pending["imports"] == provider["imports"],
                 "Pending provider must be the exact earlier selected source")
        declared = {**source_dependencies["original622_records"],
                    crop_name: source_dependencies["accepted_crop"]["complete_record"]}
        need(set(declared) == set(original["required_project_dependency_names"]),
             "Current source dependency record names differ: " + name)
        source_apis[name], source_packets[name] = source_api, selected
        source_dependency_records[name] = declared
    repair = STAGING["normalization_repair"]
    need(stage["normalization_repair"] == specification["normalization_repair"] == repair and
         repair["schema"] == "e8-three-source-normalization-repair-fixed-binding-v1" and
         repair["status"] == "EXACT_CURRENT_THREE_REPAIR_SOURCES_REVIEWED_UNCOMPILED" and
         repair["no_accepted_recompilation"] is True and len(repair["targets"]) == 3,
         "Fixed normalization repair authority differs")
    repair_inputs = {}
    for label in ("source_packet", "source_api", "dependencies", "author_custody",
                  "root_review", "root_checks", "observed_native_failure"):
        repair_inputs[label] = read_json(pinned(bundle,
            {key: repair[label][key] for key in ("path", "sha256", "bytes")}))
    repair_root = repair_inputs["root_review"]
    need(repair_root == repair["root_expected_fields"] and
         repair_root["schema"] == "p196.e8.native3-normalization-repair.root-source-interface.v1" and
         repair_root["status"] == "ROOT_SOURCE_REPAIR_INTERFACE_PASS_UNCOMPILED" and
         repair_root["scope"] == {"targets": 3, "endpoints": 5,
                                  "required_accepted_records": 101, "same_cohort_pending_edges": 2} and
         repair_root["headers_preserved"] == 36 and
         repair_root["entire_public_declarations_preserved"] == 5 and
         repair_root["edit_groups"] == [7, 13, 21] and
         repair_root["native_acceptance"] is None,
         "Complete current root source-repair interface receipt differs")
    for root_field, repair_field in (("packet", "source_packet"), ("API", "source_api"),
                                     ("author_custody", "author_custody"),
                                     ("checks", "root_checks"),
                                     ("observed_failure", "observed_native_failure")):
        need(repair_root[root_field] ==
             {key: repair[repair_field][key] for key in ("git_blob", "sha256", "bytes")},
             "Current repair root authority pin differs: " + root_field)
    repair_checks = repair_inputs["root_checks"]
    need(repair_checks["schema"] == repair["root_checks_schema"] and
         repair_checks["status"] == repair["root_checks_status"] == "PASS_SOURCE_ONLY" and
         len(repair_checks["checks"]) == repair_root["check_count"] == 272 and
         all(item["pass"] is True for item in repair_checks["checks"]) and
         repair_inputs["observed_native_failure"]["accepted_modules"] == 0 and
         repair_inputs["observed_native_failure"]["accepted_endpoints"] == 0,
         "Complete current source-interface checks or observed failure scope differs")
    repair_packet, repair_api = repair_inputs["source_packet"], repair_inputs["source_api"]
    repair_deps, repair_custody = repair_inputs["dependencies"], repair_inputs["author_custody"]
    need(repair_packet["schema"] == "e8-seven-fifteen-three-normalization-repair02-source-packet-v1" and
         repair_packet["status"] == "SOURCE_ONLY_UNCOMPILED" and
         repair_packet["target_order"] == TARGET_ORDER and len(repair_packet["targets"]) == 3 and
         repair_packet["current_api"] == repair_root["API"] and
         repair_packet["dependencies"] ==
         {key: repair["dependencies"][key] for key in ("git_blob", "sha256", "bytes")} and
         repair_api["schema"] == "e8-seven-fifteen-three-normalization-repair02-api-v1" and
         repair_api["status"] == "SOURCE_ONLY_UNCOMPILED" and
         repair_api["target_count"] == len(repair_api["targets"]) == 3 and
         repair_api["endpoint_count"] == 5 and repair_api["own_declaration_count"] == 36,
         "Current joint repair packet or full source API differs")
    need(repair_deps["schema"] ==
         "e8-seven-fifteen-three-normalization-repair02-complete-dependencies-v1" and
         repair_deps["target_order"] == TARGET_ORDER and len(repair_deps["targets"]) == 3 and
         repair_deps["accepted_dependency_count"] == len(repair_deps["accepted_records"]) == 101 and
         repair_deps["logical_count"] == 104 and
         repair_deps["runtime_input_map"] is None and
         repair_deps["accepted_object_union_created"] is False and
         repair_custody["candidate"]["commit"] == repair_root["candidate"] and
         repair_custody["candidate"]["tree"] == repair_root["tree"] and
         repair_custody["source_packet"] == repair_root["packet"],
         "Current repair dependency or author-custody binding differs")
    for index, original in enumerate(specification["targets"]):
        name = original["module"]
        current_binding = repair["targets"][index]
        current_packet = repair_packet["targets"][index]
        current_api = repair_api["targets"][index]
        current_deps = repair_deps["targets"][index]
        current_root = repair_root["sources"][index]
        current_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}
        previous_api = source_apis[name]
        need(name == current_binding["module"] == current_packet["module"] ==
             current_api["module"] == current_deps["module"] == current_root["module"] and
             current_packet["source"] == current_api["source"] == current_deps["source"] ==
             current_root["source"] == current_pin ==
             {key: current_binding["current_source"][key]
              for key in ("git_blob", "sha256", "bytes")} and
             current_packet["baseline_source"] == current_api["baseline_source"] ==
             current_root["baseline_source"] == original["historical_source"] ==
             {key: current_binding["historical_source"][key]
              for key in ("git_blob", "sha256", "bytes")} and
             current_packet["exact_inverse"] == current_api["exact_inverse"] ==
             current_root["exact_inverse"] ==
             {key: current_binding["exact_inverse"][key]
              for key in ("git_blob", "sha256", "bytes")},
             "Exact old/current repair source and inverse pins differ: " + name)
        need(current_api["namespace"] == original["namespace"] and
             current_api["imports"] == current_packet["imports"] ==
             current_deps["imports"] == original["imports"] and
             current_api["options"] == original["options"] and
             current_api["printed_endpoints"] == original["endpoints"] and
             current_api["native_acceptance"] is False and
             current_api["prior_source_api"] ==
             {key: STAGING["current_mathematical_reviews"][name]["api"][key]
              for key in ("git_blob", "sha256", "bytes")} and
             repair_deps["accepted_records"] == source_dependency_records[name],
             "Current repair changed a source interface or accepted record: " + name)
        before = pinned(bundle, {key: current_binding["historical_source"][key]
                                 for key in ("path", "sha256", "bytes")}).read_text(encoding="utf-8")
        after = pinned(bundle, {key: current_binding["current_source"][key]
                                for key in ("path", "sha256", "bytes")}).read_text(encoding="utf-8")
        inverse = read_json(pinned(bundle, {key: current_binding["exact_inverse"][key]
                                           for key in ("path", "sha256", "bytes")}))
        need(inverse["baseline"] == original["historical_source"] and
             inverse["current"] == current_pin and
             len(inverse["groups"]) == current_binding["group_count"] == [7, 13, 21][index] and
             all(ord(character) <= 65535 for character in before + after),
             "Fixed inverse or UTF-16/code-point offset qualification differs: " + name)
        pieces, cursor = [], 0
        for group in inverse["groups"]:
            start = group["old_start_utf16"]
            need(type(start) is int and cursor <= start <= len(before) and
                 before[start:start + len(group["old"])] == group["old"],
                 "Forward normalization source region differs: " + name)
            pieces.extend((before[cursor:start], group["new"]))
            cursor = start + len(group["old"])
        pieces.append(before[cursor:])
        need("".join(pieces) == after, "Full forward normalization inverse differs: " + name)
        restored = after
        for group in inverse["groups"]:
            start = group["old_start_utf16"]
            need(restored[start:start + len(group["new"])] == group["new"],
                 "Reverse normalization source region differs: " + name)
            restored = restored[:start] + group["old"] + restored[start + len(group["new"]):]
        need(restored == before, "Full reverse normalization inverse differs: " + name)
        need(current_api["declaration_count"] == len(current_api["declarations"]) ==
             current_binding["declaration_count"] == [8, 13, 15][index] and
             [(item["name"], item["kind"], item["private"], item["header"])
              for item in current_api["declarations"]] ==
             [(item["name"], item["kind"], item["private"], item["header"])
              for item in previous_api["declarations"]] and
             current_api["public_endpoint_count"] == len(current_api["public_types"]) ==
             current_binding["public_endpoint_count"] == [1, 2, 2][index] and
             [item["definition"] for item in current_api["public_types"]] ==
             [item["definition"] for item in previous_api["public_types"]],
             "A complete declaration header or public proof changed: " + name)
        for declaration in current_api["declarations"]:
            need(after[declaration["start_utf16"]:declaration["type_end_utf16"]] ==
                 declaration["header"] and
                 after[declaration["start_utf16"]:declaration["end_utf16"]] ==
                 declaration["definition"],
                 "Current complete declaration span differs: " + name + "." + declaration["name"])
        source_apis[name], source_packets[name] = current_api, current_packet
    component = read_json(pinned(bundle, {key: STAGING["component_profile"][key]
                                        for key in ("path", "sha256", "bytes")}))
    component_api = read_json(pinned(bundle, {key: STAGING["component_api"][key]
                                            for key in ("path", "sha256", "bytes")}))
    component_deps = read_json(pinned(bundle, {key: STAGING["component_dependencies"][key]
                                             for key in ("path", "sha256", "bytes")}))
    need(component["schema"] == "e8-fixed-actual-crop623-core-consumer-deployment-profile-v1" and
         component["scope"]["target_order"] == STAGING["historical_component_target_order"] and
         component["scope"]["endpoint_counts"] == [6, 13] and
         component["scope"]["minimal_already_accepted_prerequisites_observed"] == 101 and
         component["actual_Crop623"]["contract"] == ACCEPTED and
         component["controls"]["gate"]["sha256"] == NEW_GATE and
         component["controls"]["utility"]["sha256"] == UTILITY and
         component["controls"]["input_validator"]["sha256"] == INPUT_VALIDATOR_SHA and
         component["controls"]["restoration_transport"]["sha256"] == PARTITION_TRANSPORT and
         component_api["target_order"] == STAGING["historical_component_target_order"] and
         component_api["current_input"]["contract"] == ACCEPTED and
         component_api["no_all_path_or_realizability_claim"] is True and
         len(component_api["public_types"]) == 19 and
         len(component_api["accepted_crop_api_compatibility"]) == 5 and
         all(item["byte_exact"] is True and item["old_statement"] == item["current_original_statement"]
             for item in component_api["accepted_crop_api_compatibility"]),
         "Fixed Crop623 helper profile or original public APIs differ")
    admission = read_json(pinned(bundle, {key: STAGING["root_admission"][key]
                                        for key in ("path", "sha256", "bytes")}))
    crop_proof = read_json(pinned(bundle, {key: STAGING["Crop_root_proof"][key]
                                         for key in ("path", "sha256", "bytes")}))
    crop_module = "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"
    need(admission["schema"] == "e8-distinct-crop623-original-metadata-root-admission-v1" and
         admission["status"] == "ADMITTED_EXACT_ORIGINAL622_PLUS_ACCEPTED_CROP_ONLY" and
         admission["actual_tuple"] == ACCEPTED and admission["module"] == crop_module and
         admission["pairs"] == 623 and admission["reused_original_pairs"] == 622 and
         admission["added_targets"] == 1 and admission["all622_complete_records_identical"] is True and
         admission["required_original_closure"] == 100 and admission["check_count"] == 700 and
         admission["all_checks_pass"] is True and
         admission["proof_acceptance"] ==
         {key: STAGING["Crop_root_proof"][key] for key in ("git_blob", "sha256", "bytes")} and
         crop_proof["schema"] == "e8-cropclock-repair02-root-proof-acceptance-v1" and
         crop_proof["status"] == "LEAN_VERIFIED_FIVE_CONDITIONAL_CROP_CLOCK_ENDPOINTS" and
         crop_proof["source"] == component_deps["current_crop"]["source"] and
         crop_proof["object"] == component_deps["current_crop"]["object"] and
         crop_proof["all622_full_records_exact"] is True and
         crop_proof["required_original_records"] == 100 and
         crop_proof["accepted_dependencies_recompiled"] is False and
         crop_proof["accepted_dependencies_replayed"] is False,
         "Exact distinct Crop623 admission or already completed Crop proof differs")
    for name, original in zip(TARGET_ORDER, specification["targets"]):
        target = TARGET_BINDINGS[name]
        need(all(original[key] == target[key] for key in
                 ("module", "path", "sha256", "bytes", "imports", "endpoints", "options",
                  "classification", "definition_only")), "Fixed mathematical source descriptor differs")
        need(original["actual_acceptance"] is False and target["new_mathematical_credit"] is True,
             "Source-only status or future proof classification differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Original mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"], "Source imports differ")
        need(re.findall(r"^set_option .+$", text, re.M) == target["options"], "Source options differ")
        need(re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Expected exact retained source namespace")
        scoped_endpoints(text, target["endpoints"], False)
        scan_text = text
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", scan_text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]),
             "Original theorem headers differ")
        fields = original["api_endpoint_fields"]
        api_types = [{"endpoint": original["namespace"] + "." + item[fields["name"]],
                      "statement": item[fields["statement"]]}
                     for item in source_apis[name]["public_types"]]
        need(api_types == [{"endpoint": item["endpoint"], "statement": item["statement"]}
                           for item in original["intended_types"]] and
             source_packets[name]["source"] ==
             {key: original[key] for key in ("git_blob", "sha256", "bytes")},
             "Exact reviewed public statements or current source identity differs")
    accepted_root = c["root"] / "accepted_crop623/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 623 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete = read_json(pinned(bundle, {key: STAGING["complete101_binding"][key]
                                       for key in ("path", "sha256", "bytes")}))
    original622 = read_json(pinned(bundle, {key: STAGING["original622_authority"][key]
                                          for key in ("path", "sha256", "bytes")}))
    need(complete["schema"] == "e8-seven-fifteen-three-crop623-complete-accepted101-v1" and
         complete["count"] == len(complete["records"]) == 101 and
         complete["original_record_count"] == 100 and complete["accepted_crop_count"] == 1 and
         complete["canonical_map_created"] is False and complete["input"] == ACCEPTED and
         len(original622) == 622 and
         set(complete["records"]) - set(original622) == {crop_module} and
         sum(name in original622 for name in complete["records"]) == 100 and
         all(name == crop_module or original622[name] == record
             for name, record in complete["records"].items()) and
         component_deps["input"] == ACCEPTED and
         component_deps["all_original100_full_records_identical"] is True and
         component_deps["all_original622_full_records_identical"] is True,
         "Exact accepted101 required records in preserved admitted Crop623 differ")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    for original in specification["targets"]:
        declared = source_dependency_records[original["module"]]
        need(all(record == complete["records"][name] for name, record in declared.items()),
             "Complete per-source accepted records differ")
    crop = accepted[crop_module]
    need(crop == component_deps["accepted_crop_complete_record"] and
         crop["source_sha256"] == crop_proof["source"]["sha256"] and
         crop["object_sha256"] == crop_proof["object"]["sha256"] and
         crop_module not in TARGET_BINDINGS, "Accepted Crop source/object reuse differs")
    crop_source = pinned(accepted_root / "payload",
        {"path": crop["source"], "sha256": crop["source_sha256"], "bytes": crop_proof["source"]["bytes"]})
    pinned(accepted_root / "payload",
        {"path": crop["object"], "sha256": crop["object_sha256"], "bytes": crop_proof["object"]["bytes"]})
    crop_text = crop_source.read_text(encoding="utf-8")
    need(all(crop_text.count(item["current_original_statement"] + ":=") == 1
             for item in component_api["accepted_crop_api_compatibility"]),
         "Accepted Crop public statements no longer match the reviewed consumer interface")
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
        need(local_pending == set(STAGING["exact_pending_ancestors"][name]),
             "Only the fixed exact pending ancestor set is permitted")
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source accepted project dependency closure differs")
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 101 and
         all(complete["per_target"][name]["names"] ==
             next(item for item in specification["targets"] if item["module"] == name)
             ["required_project_dependency_names"] for name in TARGET_ORDER),
         "Exact accepted101 union and fixed prefix predecessor graph differ")
    old_parent = old["modules"][STAGING["accepted_parent_module"]]
    need(old_parent["sha256"] == accepted[STAGING["accepted_parent_module"]]["source_sha256"] ==
         STAGING["accepted_parent_source_sha256"], "Original accepted LocalColumns source differs")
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
    need(len(prepared) == len({name for name, _ in prepared}) == 58, "Exact fresh data-write scope differs")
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
    need(len(writes) == len({item["path"] for item in writes}) == STAGING["fresh_write_count"] == 65,
         "Exact complete control/source write scope differs")
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-seven-fifteen-three-crop623-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 3, "selected_endpoint_count": 5,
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
    return {"status": "SEVEN_FIFTEEN_THREE_CROP623_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 3, "printed_endpoints": 5, "required_project_dependencies": 101,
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
    need(record["schema"] == "e8-seven-fifteen-three-crop623-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed three-source five-endpoint prefix scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 3 and record["selected_endpoint_count"] == 5 and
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
    prior = prior_phase(c, "prepare", "SEVEN_FIFTEEN_THREE_CROP623_STAGED_SOURCE_ONLY_NOT_COMPILED")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "seven_fifteen_three_crop623_source_pins.json")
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
        "Freeze three reviewed prefix modules and five endpoints over admitted distinct Crop623"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "seven_fifteen_three_crop623_source.bundle"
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
    result = {"schema": "e8-seven-fifteen-three-crop623-source-freeze-receipt-v1",
        "status": "SEVEN_FIFTEEN_THREE_CROP623_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "seven_fifteen_three_crop623_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 3, "printed_endpoints": 5, "literal_modules": 0, "proof_modules": 3,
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




