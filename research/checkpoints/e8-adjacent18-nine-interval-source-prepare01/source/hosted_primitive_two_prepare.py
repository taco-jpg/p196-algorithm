#!/usr/bin/env python3
"""Bound source-only preparation for Adjacent18, NineScan and Interval: three modules and nine endpoints over actual622.
Restores the original accepted input; native-result dispatch is separately source-reviewed.
No intake main, compiler/checker, predicate, query, data generation or accepted-source replay.
"""
from pathlib import Path, PurePosixPath
import argparse, ast, contextlib, hashlib, importlib.util, json, os, re, resource
import shutil, signal, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
sys.dont_write_bytecode = True

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-adjacent18-nine-interval-source-prepare01"
WORKFLOW = ".github/workflows/research-e8-adjacent18-nine-interval-source-prepare01.yml"
SCHEMA = "e8-adjacent18-nine-interval-hosted-source-prepare-plan-v1"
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
PARTITION_TRANSPORT = "7a003c49c0daed107d2afb5fa0973151b6dd6ba0faf03bd66feac02a38e65409"
BASE_HELPER = "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
INTAKE_PLAN_SHA = "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5"
INTAKE_STATUS = "EXACT_FIXED_SCALAR_MOVING622_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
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
    "bytes": 197446762,
    "sha256": "361a1c649ce5e450e79a0426d54fbe98664a4b4c1c2e6e421315f1eee3e7bf4c"
}
RESULT_ZIP = {
    "bytes": 24224966,
    "sha256": "1613989c9caefa507dc9ac1017403fdd35eec667785895af9c614bc029ad7844"
}
BASE_MANIFEST = "6a862fd286c5f5aa3213dd32aea3b4d03343595e8fdfe5b2eb2ccec53fa0f9c2"
DELTA_MANIFEST = "59b1dff17f058bd677eedeee76644e599ed8be6c82800f87d9907efd05ebe493"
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
        "path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/reassemble_fixed622_original_member.py",
        "sha256": "4b97090aecf76a13c36ed02a5a789b29efd282e586d87dfd9e1429fc518f2d09",
        "bytes": 6104
    },
    "delta_content": {
        "path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/intake_delta_content_transport_scalar622_v1.py",
        "sha256": "7a003c49c0daed107d2afb5fa0973151b6dd6ba0faf03bd66feac02a38e65409",
        "bytes": 15484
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
            "bytes": 197446762,
            "sha256": "361a1c649ce5e450e79a0426d54fbe98664a4b4c1c2e6e421315f1eee3e7bf4c"
        },
        "manifest_sha256": "59b1dff17f058bd677eedeee76644e599ed8be6c82800f87d9907efd05ebe493",
        "parts_manifest": {
            "path": "reports/research/EightScalarMovingCompatible622Intake/51896049670/original_member_parts/17892508186/packed/intake_delta_content.zip/PARTS.json",
            "sha256": "b535edbcf0e6df2f1110f76bc120169095b09019c55dc136afae50eff835241e",
            "bytes": 19805
        },
        "logical_archive_path": "reports/research/EightScalarMovingCompatible622Intake/51896049670/original_output/packed/intake_delta_content.zip"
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
        "path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/references/ACTUAL622_SOURCE_PINS.json",
        "sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
        "bytes": 6699
    },
    "controller_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "legacy_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"
}
C11 = "research/ci/e8_adjacent18_nine_interval_source_prepare01_v1"
ACCEPTED = {
    "pairs": 622,
    "source_plan_sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
    "intake_receipt_sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
    "modules_sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0"
}
STATIC_INPUTS = {
    "path": "research/ci/e8_adjacent18_nine_interval_source_prepare01_v1/STATIC_FILES.json",
    "sha256": "0a85f17b6c5b5328590dbb47097cf212f893a6e70b430a2b5dd6fe31c3f17e91",
    "bytes": 9287
}
INPUT_CHECKPOINT = "research/checkpoints/e8-adjacent18-nine-interval-source-prepare01"
STAGING = {
    "input_checkpoint_prefix": "research/checkpoints/e8-adjacent18-nine-interval-source-prepare01",
    "static_inputs": {
        "path": "research/ci/e8_adjacent18_nine_interval_source_prepare01_v1/STATIC_FILES.json",
        "sha256": "0a85f17b6c5b5328590dbb47097cf212f893a6e70b430a2b5dd6fe31c3f17e91",
        "bytes": 9287
    },
    "source_branch": "e8-native-source/e8-adjacent18-nine-interval01",
    "source_plan_path": "research/ci/e8_prefix_certificate_recovery/adjacent18_nine_interval01_source_pins.json",
    "proof_plan": {
        "path": "research/checkpoints/e8-adjacent18-nine-interval-source-prepare01/bundle/proof_plan.json",
        "sha256": "18034a23b3eb4ee2fb912b95a866c0791aac24aeb097da21d9b04c3c1c6d52e3",
        "bytes": 317768
    },
    "evidence_copies": [
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/fixed_input__SOURCE_PACKET.fixed622.json",
            "bundle_path": "fixed_input/SOURCE_PACKET.fixed622.json",
            "sha256": "cf512a0a70089c9910fba4dbf775b5e14f9c482e810eae741dae7e5774121610",
            "bytes": 12568
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/fixed_input__SOURCE_REVIEW.fixed622.json",
            "bundle_path": "fixed_input/SOURCE_REVIEW.fixed622.json",
            "sha256": "04517f0202943d2add3139a4d16f67b53ff4fa5c15527fab0679dc6a1b301514",
            "bytes": 12404
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/packets__after622.SOURCE_PACKET.json",
            "bundle_path": "packets/after622.SOURCE_PACKET.json",
            "sha256": "a8fe120f912c25ac89b0158dd8e8f626db57373a1b1d09540090127dd9a3a4f1",
            "bytes": 5980
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/packets__fixed622_native_dispatch.SOURCE_PACKET.json",
            "bundle_path": "packets/fixed622_native_dispatch.SOURCE_PACKET.json",
            "sha256": "62307124a26c3031869e97fcb440aaef5a8246ce9db4aec25cfeef6d290cb34b",
            "bytes": 16598
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__after622.source_peer.json",
            "bundle_path": "reviews/after622.source_peer.json",
            "sha256": "efe08e5c41f1e1211374a239e32d90cb0b82c0d46435bae30e29c535c3555c29",
            "bytes": 8274
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__fixed622_native_dispatch.root.json",
            "bundle_path": "reviews/fixed622_native_dispatch.root.json",
            "sha256": "a684147fc0cd015221da05289d3704c6dd658729bb840e052f25183fd41b6e8a",
            "bytes": 5956
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/specification__FIXED622_NATIVE_DISPATCH.json",
            "bundle_path": "specification/FIXED622_NATIVE_DISPATCH.json",
            "sha256": "aec88b8428fbd5bb427c2fe3de641688325e515d0826cef7f51b5d2ccadd2364",
            "bytes": 5267
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__LocalColumns.lean",
            "bundle_path": "references/LocalColumns.lean",
            "sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
            "bytes": 15156
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__Rotation.lean",
            "bundle_path": "references/Rotation.lean",
            "sha256": "a8da7b3a81ad22cc3192a34be3062fe664f06ac54ce4046577f1aa7b003d70ce",
            "bytes": 11974
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__PrefixReturn.lean",
            "bundle_path": "references/PrefixReturn.lean",
            "sha256": "8d1b8670e4026ec80ba6a77670fccb326f3e5e214b3f79d92f91c6511f639033",
            "bytes": 6514
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__WidthFourFrames.lean",
            "bundle_path": "references/WidthFourFrames.lean",
            "sha256": "99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911",
            "bytes": 20814
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__LiteralAdapter.lean",
            "bundle_path": "references/LiteralAdapter.lean",
            "sha256": "192947e588fb21dbc13dc498a20a91f69469eb35b18aaba8ea616effcce78acc",
            "bytes": 10923
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__PeriodicCapGluingCore.lean",
            "bundle_path": "references/PeriodicCapGluingCore.lean",
            "sha256": "bb347441cc0cb0b1da3cd1eb2bb14dafc20d2b03a726da10f7c73c51eccaf890",
            "bytes": 15104
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__Mass.lean",
            "bundle_path": "references/Mass.lean",
            "sha256": "702621162dc188e9431df3c9b9c743c0358203065fc84c16b890a3e84c9d9eba",
            "bytes": 11641
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__LiteralBridge.lean",
            "bundle_path": "references/LiteralBridge.lean",
            "sha256": "29cf012f33293eeb02c8d2daab434c06f0626d4899158d44b391636c8efce869",
            "bytes": 8184
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/packets__Adjacent18.SOURCE_PACKET.json",
            "bundle_path": "packets/Adjacent18.SOURCE_PACKET.json",
            "sha256": "5f51f761eb63a722470adff3511818b56bcb96bc6267a30f9e58d5ebdb5851c2",
            "bytes": 14237
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__Adjacent18.API.json",
            "bundle_path": "references/Adjacent18.API.json",
            "sha256": "fc94d91e2479dd915d86f43c9a7a995327ea3d2f6ca8229ae1b65f64a7c7ed8f",
            "bytes": 26406
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/dependencies__Adjacent18.COMPLETE100.json",
            "bundle_path": "dependencies/Adjacent18.COMPLETE100.json",
            "sha256": "3376b878cc3aa1fb7d47bd442de9c64f7b5d0c82439164e19c531cb89d9c7eeb",
            "bytes": 137917
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/derivation__Adjacent18.SOURCE_INVERSE.json",
            "bundle_path": "derivation/Adjacent18.SOURCE_INVERSE.json",
            "sha256": "781eddec25170ceca117e7fb19c9feab4d0ecabe612dad023010476f625383d8",
            "bytes": 8544
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Adjacent18.source_peer.json",
            "bundle_path": "reviews/Adjacent18.source_peer.json",
            "sha256": "96c844c1a152f684d7aebe086dd3d14fcd5d017c7df89641bd17f5ab4391420e",
            "bytes": 13658
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Adjacent18.SOURCE_CHECKS.json",
            "bundle_path": "reviews/Adjacent18.SOURCE_CHECKS.json",
            "sha256": "1360e06a6c4b2042d3aad6ed520e43e56ff699a3194fca7592c6e8641f6b5026",
            "bytes": 158775
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__ACTUAL_CROP_DEFINITIONS.json",
            "bundle_path": "references/ACTUAL_CROP_DEFINITIONS.json",
            "sha256": "5bc3eea9299c0bee458a79149b894b627d5271ed494fe8e7ba4aeea77edc3694",
            "bytes": 11079
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/history__Adjacent18.odd_only.lean",
            "bundle_path": "history/Adjacent18.odd_only.lean",
            "sha256": "9c1dfa660720cea5401eb3f3739cf77deabefddea6554d319318efbb7da6fb34",
            "bytes": 8458
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/dependencies__COMPLETE_ORIGINAL100.json",
            "bundle_path": "dependencies/COMPLETE_ORIGINAL100.json",
            "sha256": "8d9c540e4af8fe4325dd8bc8dc9b7270b853f470f79b1ba63fb04e3081e722c1",
            "bytes": 166016
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/specification__ADJACENT18_NINE_INTERVAL_TARGET_DESCRIPTOR.json",
            "bundle_path": "specification/ADJACENT18_NINE_INTERVAL_TARGET_DESCRIPTOR.json",
            "sha256": "f15246e87b007d289b1e792f0dc60cc3f47a6d5f205bb454da9682d972309ed6",
            "bytes": 57259
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/actual_binding__ACTUAL_FIXED622_BINDING.json",
            "bundle_path": "actual_binding/ACTUAL_FIXED622_BINDING.json",
            "sha256": "5dc2bf95d7ecf1ce6f2d95d5b5c718499dc74c68a28367813988707895ae9f11",
            "bytes": 10123
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/packets__NineScan.SOURCE_PACKET.json",
            "bundle_path": "packets/NineScan.SOURCE_PACKET.json",
            "sha256": "493ea061f0c03ca9625c31ca4a9fbe817bf5ca2625a007f04712c572053d10e1",
            "bytes": 10791
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__NineScan.API.json",
            "bundle_path": "references/NineScan.API.json",
            "sha256": "a3fdc97ebec3e91186333e1a7335464a2ba18a388a69ac6713b7595fd59a985e",
            "bytes": 27195
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/dependencies__NineScan.COMPLETE100.json",
            "bundle_path": "dependencies/NineScan.COMPLETE100.json",
            "sha256": "9c9f2e0555d9cfad6b5f706037db7db04417b9383b3ef0bb5bb82764e5f390ce",
            "bytes": 139285
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/derivation__NineScan.SOURCE_DERIVATION.json",
            "bundle_path": "derivation/NineScan.SOURCE_DERIVATION.json",
            "sha256": "8fa1f2234944676b77d7aa98ea8b68de0a83517b9ab364a00917e95bc1d07a3f",
            "bytes": 3458
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/specification__NineScan.CONTRACT.json",
            "bundle_path": "specification/NineScan.CONTRACT.json",
            "sha256": "b294e606c4ff451435616d865ea86f573b5ec1a16799d5926df43371f50e772d",
            "bytes": 1601
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__NineScan.root_source_peer.json",
            "bundle_path": "reviews/NineScan.root_source_peer.json",
            "sha256": "7b8b3968af7c9af5070938a7f6deb3d71e3d87fa9431820d8f5262789ced563c",
            "bytes": 25649
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__NineScan.ROOT_SOURCE_CUSTODY.json",
            "bundle_path": "reviews/NineScan.ROOT_SOURCE_CUSTODY.json",
            "sha256": "a50574207324ddbf775005cbbcdf4593dff1db324184023d75bcca88633fe574",
            "bytes": 537
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/derivation__Interval.CANONICAL_SOURCE.json",
            "bundle_path": "derivation/Interval.CANONICAL_SOURCE.json",
            "sha256": "9e9b9d33f33cb135e44a9e960a002466f4ffd14bd15074e508aca29ab5367dcc",
            "bytes": 4257
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/references__Interval.API.json",
            "bundle_path": "references/Interval.API.json",
            "sha256": "4085ebe6cb8241a51875be074e8de00bb5758da6b834970e4da9b7b7aeeb987e",
            "bytes": 29948
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Interval.extraction_peer.json",
            "bundle_path": "reviews/Interval.extraction_peer.json",
            "sha256": "0db95db96f47dc41552713383be5ffb0144402fe93a6a99269b811fe82f80e8b",
            "bytes": 4780
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Interval.EXTRACTION_CHECKS.json",
            "bundle_path": "reviews/Interval.EXTRACTION_CHECKS.json",
            "sha256": "c188ff648ceab5ee59d6bad8e3b8ea0c7711bae5a564a9a04bd18d12ccfc0afc",
            "bytes": 39182
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Interval.ROOT_MATHEMATICS.json",
            "bundle_path": "reviews/Interval.ROOT_MATHEMATICS.json",
            "sha256": "23eb4037c6380d444a1bc22aac88ec65e837a955b9c806c0402c9f51f166adfa",
            "bytes": 21986
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Interval.CANONICAL_CUSTODY.json",
            "bundle_path": "reviews/Interval.CANONICAL_CUSTODY.json",
            "sha256": "85b66660c84f147939d988af45addd487b62649cd2e1d54fbd188641807e3445",
            "bytes": 1054
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/history__Interval.full_source02.lean",
            "bundle_path": "history/Interval.full_source02.lean",
            "sha256": "f4a281d02dcc0977fae289790fba568d07ea4d4c54f8febae82f021165dae699",
            "bytes": 28156
        },
        {
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/reviews__Interval.SOURCE02_CUSTODY.json",
            "bundle_path": "reviews/Interval.SOURCE02_CUSTODY.json",
            "sha256": "54866a524053af358e300c5b9bd735fed6e7680c260d2bba88258d1ae6dbd33a",
            "bytes": 4506
        }
    ],
    "actual_metadata": [
        {
            "filename": "source_pins.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/actual_accepted_input_source_pins.json",
            "sha256": "a63bd69ee52141fa6a506c0d31568ff20b2f517a70774c90a5c05ad9495e34e5",
            "bytes": 6699
        },
        {
            "filename": "intake_receipt.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/actual_accepted_input_receipt.json",
            "sha256": "ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3",
            "bytes": 3571
        },
        {
            "filename": "modules.json",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1/actual_accepted_input_modules.json",
            "sha256": "5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0",
            "bytes": 1811540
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
    "accepted_parent_module": "P196.NeutralNineCap.EightBulkLocalColumns",
    "accepted_parent_source_sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
    "target_count": 3,
    "printed_endpoints": 9,
    "original_bundle_members": 45,
    "fresh_write_count": 55,
    "original_intake_main_invocations": 0,
    "tools_tree": "7a2212e642c70d6c13ef32511f0817390b646618",
    "maintenance_tests": "REUSE_EXACT_ORIGINAL_104_PASS_WITH_UNCHANGED_TOOLS_TREE",
    "source_modules": [
        {
            "module": "P196.NeutralNineCap.EightBulkOddEighteenPredecessor",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkOddEighteenPredecessor.lean",
            "sha256": "3ccdd45c7acc5aa0240927c7253e67695732704164127f090db9dfcef23df7ea",
            "bytes": 15955,
            "imports": [
                "P196.NeutralNineCap.EightBulkLocalColumns"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkOddEighteenPredecessor.even_adjacent_eighteen_predecessor",
                "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_two_edge_predecessor",
                "NeutralNineCap.EightBulkOddEighteenPredecessor.odd_adjacent_eighteen_predecessor",
                "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_predecessor"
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
            "git_blob": "bb5dfed4058f64be3c5147dee1b212eda994daa7",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkOddEighteenPredecessor.even_adjacent_eighteen_predecessor",
                    "source_header": "theorem even_adjacent_eighteen_predecessor\n    (u j : Nat) (Q Z : List Nat)\n    (hu : u%2=0) (h : Accept (rightFrameAt u) Q Z)\n    (hsource : j+2<Q.length)\n    (hleft : (rightFrameAt u).targetLeft.length<=j+1)\n    (htarget : j+2-(rightFrameAt u).targetLeft.length<Z.length)\n    (hz0 : cell Z (j+1-(rightFrameAt u).targetLeft.length)=18)\n    (hz1 : cell Z (j+2-(rightFrameAt u).targetLeft.length)=18) :\n    (cell Q j=9 ∧ cell Q (j+1)=9 ∧ cell Q (j+2)=9 ∧\n      lowAt Q (rightFrameAt u).lowIn j=0 ∧\n      highAt Q (rightFrameAt u).highIn (j+3)=0) ∨\n    (cell Q j=9 ∧ cell Q (j+1)=8 ∧ cell Q (j+2)=9 ∧\n      lowAt Q (rightFrameAt u).lowIn j=1 ∧\n      highAt Q (rightFrameAt u).highIn (j+3)=1) ∨\n    (cell Q j=18 ∧ cell Q (j+1)=18 ∧ cell Q (j+2)=18) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_two_edge_predecessor",
                    "source_header": "theorem returning_phase_eight_eighteen_pair_two_edge_predecessor\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r : Nat) (hmargin : r+2<(R 0).length)\n    (hpair : cell (fullRow k R 8) (8+r)=18 ∧\n      cell (fullRow k R 8) (8+r+1)=18) :\n    (cell (fullRow k R 7) (8+r+1)=9 ∧\n      cell (fullRow k R 7) (8+r+2)=9 ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) ∨\n    ((cell (fullRow k R 7) (8+r+1)=18 ∧\n      cell (fullRow k R 7) (8+r+2)=18 ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=1) ∧\n     ((cell (fullRow k R 6) (8+r)=9 ∧\n       cell (fullRow k R 6) (8+r+1)=9 ∧\n       cell (fullRow k R 6) (8+r+2)=9 ∧\n       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=0 ∧\n       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+3)=0) ∨\n      (cell (fullRow k R 6) (8+r)=9 ∧\n       cell (fullRow k R 6) (8+r+1)=8 ∧\n       cell (fullRow k R 6) (8+r+2)=9 ∧\n       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=1 ∧\n       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+3)=1) ∨\n      (cell (fullRow k R 6) (8+r)=18 ∧\n       cell (fullRow k R 6) (8+r+1)=18 ∧\n       cell (fullRow k R 6) (8+r+2)=18))) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkOddEighteenPredecessor.odd_adjacent_eighteen_predecessor",
                    "source_header": "theorem odd_adjacent_eighteen_predecessor\n    (u j : Nat) (Q Z : List Nat)\n    (hu : ¬u%2=0) (h : Accept (rightFrameAt u) Q Z)\n    (hj : 0<j) (hsource : j+1<Q.length)\n    (hleft : (rightFrameAt u).targetLeft.length<=j)\n    (htarget : j+1-(rightFrameAt u).targetLeft.length<Z.length)\n    (hz0 : cell Z (j-(rightFrameAt u).targetLeft.length)=18)\n    (hz1 : cell Z (j+1-(rightFrameAt u).targetLeft.length)=18) :\n    (cell Q j=9 ∧ cell Q (j+1)=9 ∧\n      lowAt Q (rightFrameAt u).lowIn j=0 ∧\n      highAt Q (rightFrameAt u).highIn (j+2)=0) ∨\n    (cell Q j=18 ∧ cell Q (j+1)=18 ∧\n      lowAt Q (rightFrameAt u).lowIn j=1 ∧\n      highAt Q (rightFrameAt u).highIn (j+2)=1) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_predecessor",
                    "source_header": "theorem returning_phase_eight_eighteen_pair_predecessor\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r : Nat) (hmargin : r+2<(R 0).length)\n    (hpair : cell (fullRow k R 8) (8+r)=18 ∧\n      cell (fullRow k R 8) (8+r+1)=18) :\n    (cell (fullRow k R 7) (8+r+1)=9 ∧\n      cell (fullRow k R 7) (8+r+2)=9 ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) ∨\n    (cell (fullRow k R 7) (8+r+1)=18 ∧\n      cell (fullRow k R 7) (8+r+2)=18 ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=1) :="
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
            "topological_order": [
                "P196.Drafts.Agent120NeutralBandCalibration.A120Base",
                "P196.Drafts.Agent120NeutralBandCalibration.A120Template",
                "P196.LatticeBand.Band",
                "P196.LatticeBand.Digits",
                "P196.MovingWall.Norm",
                "P196.LatticeBand.Pairs",
                "P196.MovingWall.NineWireCore",
                "P196.NeutralNineCap.FrontierZeroCycle",
                "P196.N152CarrySeparation.CarrySeparation",
                "P196.N152CarrySeparation.TraceExit",
                "P196.N152CarrySeparation.NeutralRunInverse",
                "P196.N152CarrySeparation.NeutralEvenBarrier",
                "P196.N152CarrySeparation.TerminalPrefixProduct",
                "P196.N152CarrySeparation.TerminalPrefixConstruct",
                "P196.N152CarrySeparation.SevenFrameEntry",
                "P196.N152CarrySeparation.SevenFrameConstruct",
                "P196.N152CarrySeparation.SevenFrameLiteralBridge",
                "P196.N152CarrySeparation.TwoColumnJoin",
                "P196.N152CarrySeparation.PhaseSevenCutJoin",
                "P196.N152CarrySeparation.PhaseSevenRenewalHead",
                "P196.N152CarrySeparation.PhaseSevenTwelve",
                "P196.N152CarrySeparation.WidthEighteenRepair",
                "P196.N152CarrySeparation.RenewalPrefixBarrier",
                "P196.MovingWall.Step",
                "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
                "P196.MovingWall.Cert",
                "P196.LatticeBand.Step",
                "P196.LatticeBand.Cert",
                "P196.Agent2SaturatedProfile.ExteriorCharge",
                "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
                "P196.RootedAllPhaseMod11.Core",
                "P196.PaperMod11.Words",
                "P196.N76AssemblyMod11.Core",
                "P196.N76AssemblyMod11.Data",
                "P196.N76CycleLift.PhaseFacts",
                "P196.N76CycleLift.BorderData",
                "P196.P8UniversalPump.Data",
                "P196.V3JunctionClosure.Phases",
                "P196.V3JunctionClosure.Step",
                "P196.N76CycleLift.Normalization",
                "P196.N76CycleLift.Junction",
                "P196.N76CycleLift.Window",
                "P196.N76CycleLift.BorderChecks",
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
                "P196.N76CycleLift.BorderFacts",
                "P196.N76CycleLift.Acceptance",
                "P196.N76CycleLift.VariableWindow",
                "P196.N76CycleLift.VariableAcceptance",
                "P196.N76CycleLift.Assembly",
                "P196.N76CycleLift.Lift",
                "P196.N76CycleLift.VariableLift",
                "P196.N76DeterministicSuccessor.WidthControl",
                "P196.N76WidthFourExclusion.WidthFourFrames",
                "P196.N76LiteralBridge.Adapter",
                "P196.N228CycleLift.PhaseReduction",
                "P196.N228CycleLift.Target",
                "P196.N76LiteralBridge.PeriodicAdapter",
                "P196.N152CarrySeparation.AlternateEntry",
                "P196.N152CarrySeparation.RepairedEntry",
                "P196.N152CarrySeparation.RepairedUniform",
                "P196.UniformCapGluing.Core",
                "P196.UniformCapGluing.Collar",
                "P196.N152CycleLift.Target",
                "P196.N152CycleLift.Lift",
                "P196.N152CycleLift.Assembly",
                "P196.N228CycleLift.ClosedAssembly",
                "P196.N228CycleLift.Assembly",
                "P196.UniformCapGluing.First228",
                "P196.PeriodicCapGluing.Core",
                "P196.NeutralNineCap.EightBulkRotation",
                "P196.NeutralNineCap.EightBulkTwoColumnGraph",
                "P196.NeutralNineCap.EightBulkPrefixLift",
                "P196.UniformCapAccounting.Charge",
                "P196.NeutralNineCap.EightBulkMass",
                "P196.UniformCapGluing.SixChecker",
                "P196.UniformCapGluing.Right114",
                "P196.NeutralNineCap.EightBulkCuts",
                "P196.NeutralNineCap.EightBulkPeriod",
                "P196.NeutralNineCap.EightBulkCutPeriod",
                "P196.NeutralNineCap.EightBulkWidth",
                "P196.NeutralNineCap.EightBulkPrefixReturn",
                "P196.NeutralNineCap.EightBulkLocalColumns"
            ],
            "source_packet": {
                "git_blob": "83af9c89e57bea083b69f81bf86b03b70c01c90b",
                "sha256": "5f51f761eb63a722470adff3511818b56bcb96bc6267a30f9e58d5ebdb5851c2",
                "bytes": 14237
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkOddEighteenPredecessor.odd_adjacent_eighteen_predecessor",
                "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_predecessor",
                "NeutralNineCap.EightBulkOddEighteenPredecessor.even_adjacent_eighteen_predecessor",
                "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_two_edge_predecessor"
            ],
            "source_review": {
                "git_blob": "afd69d9ea0be79e141043a2a6e8c77a0d1200ed9",
                "sha256": "96c844c1a152f684d7aebe086dd3d14fcd5d017c7df89641bd17f5ab4391420e",
                "bytes": 13658
            }
        },
        {
            "module": "P196.NeutralNineCap.EightBulkEvenNineBalance",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkEvenNineBalance.lean",
            "sha256": "eb1497f25171fd2dfca7645a3dcae50d1af5ea49ae2127f0ef61cd6afb998915",
            "bytes": 13929,
            "imports": [
                "P196.NeutralNineCap.EightBulkOddEighteenPredecessor"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_seven_nine_pair_balance",
                "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_eight_eighteen_pair_balanced_predecessor"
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
            "git_blob": "d1d0c26258525a3bf3d9c672f5bec38bace1013d",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_seven_nine_pair_balance",
                    "source_header": "theorem returning_phase_seven_nine_pair_balance\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r : Nat) (hmargin : r+2<(R 0).length)\n    (hpair : cell (fullRow k R 7) (8+r+1)=9 ∧\n      cell (fullRow k R 7) (8+r+2)=9)\n    (hscans :\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) :\n    cell (fullRow k R 6) (8+r)+\n        9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+2)=\n      cell (fullRow k R 6) (8+r+2)+\n        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_eight_eighteen_pair_balanced_predecessor",
                    "source_header": "theorem returning_phase_eight_eighteen_pair_balanced_predecessor\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r : Nat) (hmargin : r+2<(R 0).length)\n    (hpair : cell (fullRow k R 8) (8+r)=18 ∧\n      cell (fullRow k R 8) (8+r+1)=18) :\n    ((cell (fullRow k R 7) (8+r+1)=9 ∧\n      cell (fullRow k R 7) (8+r+2)=9 ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) ∧\n     cell (fullRow k R 6) (8+r)+\n         9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+2)=\n       cell (fullRow k R 6) (8+r+2)+\n         9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1)) ∨\n    (cell (fullRow k R 7) (8+r+1)=18 ∧\n      cell (fullRow k R 7) (8+r+2)=18 ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=1) :="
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
            "topological_order": [
                "P196.Drafts.Agent120NeutralBandCalibration.A120Base",
                "P196.Drafts.Agent120NeutralBandCalibration.A120Template",
                "P196.LatticeBand.Band",
                "P196.LatticeBand.Digits",
                "P196.MovingWall.Norm",
                "P196.LatticeBand.Pairs",
                "P196.MovingWall.NineWireCore",
                "P196.NeutralNineCap.FrontierZeroCycle",
                "P196.N152CarrySeparation.CarrySeparation",
                "P196.N152CarrySeparation.TraceExit",
                "P196.N152CarrySeparation.NeutralRunInverse",
                "P196.N152CarrySeparation.NeutralEvenBarrier",
                "P196.N152CarrySeparation.TerminalPrefixProduct",
                "P196.N152CarrySeparation.TerminalPrefixConstruct",
                "P196.N152CarrySeparation.SevenFrameEntry",
                "P196.N152CarrySeparation.SevenFrameConstruct",
                "P196.N152CarrySeparation.SevenFrameLiteralBridge",
                "P196.N152CarrySeparation.TwoColumnJoin",
                "P196.N152CarrySeparation.PhaseSevenCutJoin",
                "P196.N152CarrySeparation.PhaseSevenRenewalHead",
                "P196.N152CarrySeparation.PhaseSevenTwelve",
                "P196.N152CarrySeparation.WidthEighteenRepair",
                "P196.N152CarrySeparation.RenewalPrefixBarrier",
                "P196.MovingWall.Step",
                "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
                "P196.MovingWall.Cert",
                "P196.LatticeBand.Step",
                "P196.LatticeBand.Cert",
                "P196.Agent2SaturatedProfile.ExteriorCharge",
                "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
                "P196.RootedAllPhaseMod11.Core",
                "P196.PaperMod11.Words",
                "P196.N76AssemblyMod11.Core",
                "P196.N76AssemblyMod11.Data",
                "P196.N76CycleLift.PhaseFacts",
                "P196.N76CycleLift.BorderData",
                "P196.P8UniversalPump.Data",
                "P196.V3JunctionClosure.Phases",
                "P196.V3JunctionClosure.Step",
                "P196.N76CycleLift.Normalization",
                "P196.N76CycleLift.Junction",
                "P196.N76CycleLift.Window",
                "P196.N76CycleLift.BorderChecks",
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
                "P196.N76CycleLift.BorderFacts",
                "P196.N76CycleLift.Acceptance",
                "P196.N76CycleLift.VariableWindow",
                "P196.N76CycleLift.VariableAcceptance",
                "P196.N76CycleLift.Assembly",
                "P196.N76CycleLift.Lift",
                "P196.N76CycleLift.VariableLift",
                "P196.N76DeterministicSuccessor.WidthControl",
                "P196.N76WidthFourExclusion.WidthFourFrames",
                "P196.N76LiteralBridge.Adapter",
                "P196.N228CycleLift.PhaseReduction",
                "P196.N228CycleLift.Target",
                "P196.N76LiteralBridge.PeriodicAdapter",
                "P196.N152CarrySeparation.AlternateEntry",
                "P196.N152CarrySeparation.RepairedEntry",
                "P196.N152CarrySeparation.RepairedUniform",
                "P196.UniformCapGluing.Core",
                "P196.UniformCapGluing.Collar",
                "P196.N152CycleLift.Target",
                "P196.N152CycleLift.Lift",
                "P196.N152CycleLift.Assembly",
                "P196.N228CycleLift.ClosedAssembly",
                "P196.N228CycleLift.Assembly",
                "P196.UniformCapGluing.First228",
                "P196.PeriodicCapGluing.Core",
                "P196.NeutralNineCap.EightBulkRotation",
                "P196.NeutralNineCap.EightBulkTwoColumnGraph",
                "P196.NeutralNineCap.EightBulkPrefixLift",
                "P196.UniformCapAccounting.Charge",
                "P196.NeutralNineCap.EightBulkMass",
                "P196.UniformCapGluing.SixChecker",
                "P196.UniformCapGluing.Right114",
                "P196.NeutralNineCap.EightBulkCuts",
                "P196.NeutralNineCap.EightBulkPeriod",
                "P196.NeutralNineCap.EightBulkCutPeriod",
                "P196.NeutralNineCap.EightBulkWidth",
                "P196.NeutralNineCap.EightBulkPrefixReturn",
                "P196.NeutralNineCap.EightBulkLocalColumns"
            ],
            "source_packet": {
                "git_blob": "30881e1f0f10a1a9db33800a2ed65d3f6b539d97",
                "sha256": "493ea061f0c03ca9625c31ca4a9fbe817bf5ca2625a007f04712c572053d10e1",
                "bytes": 10791
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_seven_nine_pair_balance",
                "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_eight_eighteen_pair_balanced_predecessor"
            ],
            "source_review": {
                "path": "reviews/NineScan.root_source_peer.json",
                "git_blob": "5eefead25e8bdf0b084458a9a6ccb6b3284f7473",
                "sha256": "7b8b3968af7c9af5070938a7f6deb3d71e3d87fa9431820d8f5262789ced563c",
                "bytes": 25649,
                "schema": "e8-root-even-nine-balance-source-peer-v1",
                "status": "PASS_INDEPENDENT_SOURCE_MATHEMATICS_API_AND_FULL_CUSTODY_UNCOMPILED",
                "source": {
                    "git_blob": "d1d0c26258525a3bf3d9c672f5bec38bace1013d",
                    "sha256": "eb1497f25171fd2dfca7645a3dcae50d1af5ea49ae2127f0ef61cd6afb998915",
                    "bytes": 13929
                },
                "source_packet": {
                    "git_blob": "30881e1f0f10a1a9db33800a2ed65d3f6b539d97",
                    "sha256": "493ea061f0c03ca9625c31ca4a9fbe817bf5ca2625a007f04712c572053d10e1",
                    "bytes": 10791
                },
                "source_api": {
                    "git_blob": "b0c5c278055a85f0083449a2ff1567bfc0e1269e",
                    "sha256": "a3fdc97ebec3e91186333e1a7335464a2ba18a388a69ac6713b7595fd59a985e",
                    "bytes": 27195
                },
                "dependencies": {
                    "git_blob": "7e4685d371fff2ec00c14d40f88eacd1463822b9",
                    "sha256": "9c9f2e0555d9cfad6b5f706037db7db04417b9383b3ef0bb5bb82764e5f390ce",
                    "bytes": 139285
                },
                "candidate": "185c35dcc45a7e1583d01472404908b0f027e9e1",
                "tree": "bd2d1430f562e5384997e002d77fcfc7da85a4a5",
                "parent": "cf8e275a6d0797b97b04bd422080f0a0bac365cb",
                "check_count": 173,
                "full_library": {
                    "manifest": {
                        "git_blob": "1079787bfc69bb56c1d862c98ebdb32451eb8611",
                        "sha256": "1631e59afa785e5f1ebe5421dbc1e26ea5fcbf5b4e99b292ab92c3da7cea0b44",
                        "bytes": 42973
                    },
                    "index": "page_2f2601f284248191988955dbf4d04a51",
                    "payload_count": 20,
                    "bytes": 455051,
                    "fragments": 49,
                    "pages": 4,
                    "all_payloads_reassembled_and_hash_exact": True
                },
                "custody": {
                    "path": "reviews/NineScan.ROOT_SOURCE_CUSTODY.json",
                    "git_blob": "db27f549fccd7fd2ef6d30d928199e49ea5259d5",
                    "sha256": "a50574207324ddbf775005cbbcdf4593dff1db324184023d75bcca88633fe574",
                    "bytes": 537
                }
            },
            "pending_cohort_dependency_names": [
                "P196.NeutralNineCap.EightBulkOddEighteenPredecessor"
            ],
            "logical_project_dependency_count": 101
        },
        {
            "module": "P196.NeutralNineCap.EightBulkEighteenIntervalPullback",
            "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkEighteenIntervalPullback.lean",
            "sha256": "c21535f1f09681d6b39442a42594804d61114f672c52950cfdb6cad3f0f389c9",
            "bytes": 15242,
            "imports": [
                "P196.NeutralNineCap.EightBulkEvenNineBalance"
            ],
            "endpoints": [
                "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_predecessor",
                "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_two_edge_profile",
                "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_nine_residue"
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
            "git_blob": "5f42c706cf393dbbdb2b8b548f0b1bbf512c8af4",
            "actual_acceptance": False,
            "intended_types": [
                {
                    "endpoint": "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_predecessor",
                    "source_header": "theorem returning_phase_eight_eighteen_interval_predecessor\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r n : Nat) (hn : 2<=n) (hmargin : r+n<(R 0).length)\n    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :\n    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧\n     lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∨\n    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=18) ∧\n     lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧\n     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=1) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_two_edge_profile",
                    "source_header": "theorem returning_phase_eight_eighteen_interval_two_edge_profile\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)\n    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :\n    (((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧\n     (∀ i, i+1<n →\n       cell (fullRow k R 6) (8+r+i)+\n           9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+2)=\n         cell (fullRow k R 6) (8+r+i+2)+\n           9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1))) ∨\n    (((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=18) ∧\n      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧\n      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=1) ∧\n     (((∀ i, i<=n → cell (fullRow k R 6) (8+r+i)=9) ∧\n       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=0 ∧\n       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(n+1))=0) ∨\n      (∀ i, i<=n → cell (fullRow k R 6) (8+r+i)=18))) :="
                },
                {
                    "endpoint": "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_nine_residue",
                    "source_header": "theorem returning_phase_eight_eighteen_interval_nine_residue\n    (k : Nat) (R : Nat → List Nat) (hk : 0<k)\n    (h : EightBulkMass.ReturningRightCaps (304*k) R)\n    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)\n    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)\n    (hnine : cell (fullRow k R 7) (8+r+1)=9) :\n    (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧\n     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧\n    (∀ offset count, offset<=1 → offset+2*count<=n →\n      cell (fullRow k R 6) (8+r+(offset+2*count))%9=\n        cell (fullRow k R 6) (8+r+offset)%9) :="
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
            "topological_order": [
                "P196.Drafts.Agent120NeutralBandCalibration.A120Base",
                "P196.Drafts.Agent120NeutralBandCalibration.A120Template",
                "P196.LatticeBand.Band",
                "P196.LatticeBand.Digits",
                "P196.MovingWall.Norm",
                "P196.LatticeBand.Pairs",
                "P196.MovingWall.NineWireCore",
                "P196.NeutralNineCap.FrontierZeroCycle",
                "P196.N152CarrySeparation.CarrySeparation",
                "P196.N152CarrySeparation.TraceExit",
                "P196.N152CarrySeparation.NeutralRunInverse",
                "P196.N152CarrySeparation.NeutralEvenBarrier",
                "P196.N152CarrySeparation.TerminalPrefixProduct",
                "P196.N152CarrySeparation.TerminalPrefixConstruct",
                "P196.N152CarrySeparation.SevenFrameEntry",
                "P196.N152CarrySeparation.SevenFrameConstruct",
                "P196.N152CarrySeparation.SevenFrameLiteralBridge",
                "P196.N152CarrySeparation.TwoColumnJoin",
                "P196.N152CarrySeparation.PhaseSevenCutJoin",
                "P196.N152CarrySeparation.PhaseSevenRenewalHead",
                "P196.N152CarrySeparation.PhaseSevenTwelve",
                "P196.N152CarrySeparation.WidthEighteenRepair",
                "P196.N152CarrySeparation.RenewalPrefixBarrier",
                "P196.MovingWall.Step",
                "P196.Drafts.Agent120NeutralBandCalibration.A120Certificate",
                "P196.MovingWall.Cert",
                "P196.LatticeBand.Step",
                "P196.LatticeBand.Cert",
                "P196.Agent2SaturatedProfile.ExteriorCharge",
                "P196.Drafts.D20261015Agent2ComplementarySearchAlternatingCharge.AlternatingCharge",
                "P196.RootedAllPhaseMod11.Core",
                "P196.PaperMod11.Words",
                "P196.N76AssemblyMod11.Core",
                "P196.N76AssemblyMod11.Data",
                "P196.N76CycleLift.PhaseFacts",
                "P196.N76CycleLift.BorderData",
                "P196.P8UniversalPump.Data",
                "P196.V3JunctionClosure.Phases",
                "P196.V3JunctionClosure.Step",
                "P196.N76CycleLift.Normalization",
                "P196.N76CycleLift.Junction",
                "P196.N76CycleLift.Window",
                "P196.N76CycleLift.BorderChecks",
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
                "P196.N76CycleLift.BorderFacts",
                "P196.N76CycleLift.Acceptance",
                "P196.N76CycleLift.VariableWindow",
                "P196.N76CycleLift.VariableAcceptance",
                "P196.N76CycleLift.Assembly",
                "P196.N76CycleLift.Lift",
                "P196.N76CycleLift.VariableLift",
                "P196.N76DeterministicSuccessor.WidthControl",
                "P196.N76WidthFourExclusion.WidthFourFrames",
                "P196.N76LiteralBridge.Adapter",
                "P196.N228CycleLift.PhaseReduction",
                "P196.N228CycleLift.Target",
                "P196.N76LiteralBridge.PeriodicAdapter",
                "P196.N152CarrySeparation.AlternateEntry",
                "P196.N152CarrySeparation.RepairedEntry",
                "P196.N152CarrySeparation.RepairedUniform",
                "P196.UniformCapGluing.Core",
                "P196.UniformCapGluing.Collar",
                "P196.N152CycleLift.Target",
                "P196.N152CycleLift.Lift",
                "P196.N152CycleLift.Assembly",
                "P196.N228CycleLift.ClosedAssembly",
                "P196.N228CycleLift.Assembly",
                "P196.UniformCapGluing.First228",
                "P196.PeriodicCapGluing.Core",
                "P196.NeutralNineCap.EightBulkRotation",
                "P196.NeutralNineCap.EightBulkTwoColumnGraph",
                "P196.NeutralNineCap.EightBulkPrefixLift",
                "P196.UniformCapAccounting.Charge",
                "P196.NeutralNineCap.EightBulkMass",
                "P196.UniformCapGluing.SixChecker",
                "P196.UniformCapGluing.Right114",
                "P196.NeutralNineCap.EightBulkCuts",
                "P196.NeutralNineCap.EightBulkPeriod",
                "P196.NeutralNineCap.EightBulkCutPeriod",
                "P196.NeutralNineCap.EightBulkWidth",
                "P196.NeutralNineCap.EightBulkPrefixReturn",
                "P196.NeutralNineCap.EightBulkLocalColumns"
            ],
            "source_derivation": {
                "git_blob": "51a8d8752273cc030f6d3ae0f8628787de0579e3",
                "sha256": "9e9b9d33f33cb135e44a9e960a002466f4ffd14bd15074e508aca29ab5367dcc",
                "bytes": 4257
            },
            "declaration_endpoint_order": [
                "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_predecessor",
                "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_two_edge_profile",
                "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_nine_residue"
            ],
            "source_review": {
                "path": "reviews/Interval.extraction_peer.json",
                "git_blob": "711d03682c1bd609e0f6237937b86ae9d2a5fb21",
                "sha256": "0db95db96f47dc41552713383be5ffb0144402fe93a6a99269b811fe82f80e8b",
                "bytes": 4780,
                "schema": "e8-interval-standalone-extraction-independent-source-review-v1",
                "status": "PASS_EXACT_EXTRACTION_IMPORT_NAMESPACE_API_AND_CUSTODY_ONLY_UNCOMPILED",
                "source": {
                    "git_blob": "5f42c706cf393dbbdb2b8b548f0b1bbf512c8af4",
                    "sha256": "c21535f1f09681d6b39442a42594804d61114f672c52950cfdb6cad3f0f389c9",
                    "bytes": 15242
                },
                "source_derivation": {
                    "git_blob": "51a8d8752273cc030f6d3ae0f8628787de0579e3",
                    "sha256": "9e9b9d33f33cb135e44a9e960a002466f4ffd14bd15074e508aca29ab5367dcc",
                    "bytes": 4257
                },
                "source_api": {
                    "git_blob": "eae721c959303492b4672a404992b459c4c1f1ee",
                    "sha256": "4085ebe6cb8241a51875be074e8de00bb5758da6b834970e4da9b7b7aeeb987e",
                    "bytes": 29948
                },
                "checks": {
                    "path": "reviews/Interval.EXTRACTION_CHECKS.json",
                    "git_blob": "77d886a4f88ed1a3f0cae8ecb69e0f377b926d5b",
                    "sha256": "c188ff648ceab5ee59d6bad8e3b8ea0c7711bae5a564a9a04bd18d12ccfc0afc",
                    "bytes": 39182
                },
                "check_count": 122,
                "mathematics_review": {
                    "path": "reviews/Interval.ROOT_MATHEMATICS.json",
                    "git_blob": "562e416f1c4a432fd97f5b9a4c36ce46854e181d",
                    "sha256": "23eb4037c6380d444a1bc22aac88ec65e837a955b9c806c0402c9f51f166adfa",
                    "bytes": 21986
                },
                "custody": {
                    "path": "reviews/Interval.CANONICAL_CUSTODY.json",
                    "git_blob": "3f59213f0d466a43fa9efff8dbf3f63c8e894128",
                    "sha256": "85b66660c84f147939d988af45addd487b62649cd2e1d54fbd188641807e3445",
                    "bytes": 1054
                }
            },
            "pending_cohort_dependency_names": [
                "P196.NeutralNineCap.EightBulkOddEighteenPredecessor",
                "P196.NeutralNineCap.EightBulkEvenNineBalance"
            ],
            "logical_project_dependency_count": 102
        }
    ],
    "target_order": [
        "P196.NeutralNineCap.EightBulkOddEighteenPredecessor",
        "P196.NeutralNineCap.EightBulkEvenNineBalance",
        "P196.NeutralNineCap.EightBulkEighteenIntervalPullback"
    ],
    "endpoint_counts": [
        4,
        2,
        3
    ],
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkEvenNineBalance",
            "imports": [
                "P196.NeutralNineCap.EightBulkOddEighteenPredecessor"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkEighteenIntervalPullback",
            "imports": [
                "P196.NeutralNineCap.EightBulkEvenNineBalance"
            ]
        }
    ],
    "closed_source_descriptor": {
        "path": "specification/ADJACENT18_NINE_INTERVAL_TARGET_DESCRIPTOR.json",
        "git_blob": "f4a419513237e86b9651b6ff5787acf6dab6207b",
        "sha256": "f15246e87b007d289b1e792f0dc60cc3f47a6d5f205bb454da9682d972309ed6",
        "bytes": 57259
    },
    "actual_binding_contract": {
        "path": "actual_binding/ACTUAL_FIXED622_BINDING.json",
        "git_blob": "c4ba1a7011d4f9a975b6c9cc52f46de1ab902385",
        "sha256": "5dc2bf95d7ecf1ce6f2d95d5b5c718499dc74c68a28367813988707895ae9f11",
        "bytes": 10123
    },
    "per_source_project_dependency_counts": {
        "P196.NeutralNineCap.EightBulkOddEighteenPredecessor": 100,
        "P196.NeutralNineCap.EightBulkEvenNineBalance": 100,
        "P196.NeutralNineCap.EightBulkEighteenIntervalPullback": 100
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
            "role": "future_native_result_intake",
            "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
            "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
            "bytes": 73969,
            "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py"
        }
    ],
    "native_result_intake": {
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
        "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
        "bytes": 73969
    },
    "native_consumer_dispatch": {
        "path": "specification/FIXED622_NATIVE_DISPATCH.json",
        "git_blob": "ed1396791e2df010a22546d346e41827c64734e5",
        "sha256": "aec88b8428fbd5bb427c2fe3de641688325e515d0826cef7f51b5d2ccadd2364",
        "bytes": 5267
    },
    "current_mathematical_reviews": {
        "adjacent18": {
            "path": "reviews/Adjacent18.source_peer.json",
            "git_blob": "afd69d9ea0be79e141043a2a6e8c77a0d1200ed9",
            "sha256": "96c844c1a152f684d7aebe086dd3d14fcd5d017c7df89641bd17f5ab4391420e",
            "bytes": 13658,
            "schema": "e8-odd-eighteen-predecessor-independent-source-review-v1",
            "status": "PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED",
            "source": {
                "git_blob": "bb5dfed4058f64be3c5147dee1b212eda994daa7",
                "sha256": "3ccdd45c7acc5aa0240927c7253e67695732704164127f090db9dfcef23df7ea",
                "bytes": 15955
            },
            "source_packet": {
                "git_blob": "83af9c89e57bea083b69f81bf86b03b70c01c90b",
                "sha256": "5f51f761eb63a722470adff3511818b56bcb96bc6267a30f9e58d5ebdb5851c2",
                "bytes": 14237
            },
            "checks": {
                "path": "reviews/Adjacent18.SOURCE_CHECKS.json",
                "git_blob": "907f1d67f76be083ca0b5f18114c92cf6af01f2d",
                "sha256": "1360e06a6c4b2042d3aad6ed520e43e56ff699a3194fca7592c6e8641f6b5026",
                "bytes": 158775
            },
            "candidate": "cf8e275a6d0797b97b04bd422080f0a0bac365cb",
            "tree": "1ad676261d7c1c58acd85e9113b630fdf1d4eb0c",
            "parent": "7d3f66d0f832f546d7b1fdd7633687fa4eadc39b"
        },
        "nine_scan": {
            "path": "reviews/NineScan.root_source_peer.json",
            "git_blob": "5eefead25e8bdf0b084458a9a6ccb6b3284f7473",
            "sha256": "7b8b3968af7c9af5070938a7f6deb3d71e3d87fa9431820d8f5262789ced563c",
            "bytes": 25649,
            "schema": "e8-root-even-nine-balance-source-peer-v1",
            "status": "PASS_INDEPENDENT_SOURCE_MATHEMATICS_API_AND_FULL_CUSTODY_UNCOMPILED",
            "source": {
                "git_blob": "d1d0c26258525a3bf3d9c672f5bec38bace1013d",
                "sha256": "eb1497f25171fd2dfca7645a3dcae50d1af5ea49ae2127f0ef61cd6afb998915",
                "bytes": 13929
            },
            "source_packet": {
                "git_blob": "30881e1f0f10a1a9db33800a2ed65d3f6b539d97",
                "sha256": "493ea061f0c03ca9625c31ca4a9fbe817bf5ca2625a007f04712c572053d10e1",
                "bytes": 10791
            },
            "source_api": {
                "git_blob": "b0c5c278055a85f0083449a2ff1567bfc0e1269e",
                "sha256": "a3fdc97ebec3e91186333e1a7335464a2ba18a388a69ac6713b7595fd59a985e",
                "bytes": 27195
            },
            "dependencies": {
                "git_blob": "7e4685d371fff2ec00c14d40f88eacd1463822b9",
                "sha256": "9c9f2e0555d9cfad6b5f706037db7db04417b9383b3ef0bb5bb82764e5f390ce",
                "bytes": 139285
            },
            "candidate": "185c35dcc45a7e1583d01472404908b0f027e9e1",
            "tree": "bd2d1430f562e5384997e002d77fcfc7da85a4a5",
            "parent": "cf8e275a6d0797b97b04bd422080f0a0bac365cb",
            "check_count": 173,
            "full_library": {
                "manifest": {
                    "git_blob": "1079787bfc69bb56c1d862c98ebdb32451eb8611",
                    "sha256": "1631e59afa785e5f1ebe5421dbc1e26ea5fcbf5b4e99b292ab92c3da7cea0b44",
                    "bytes": 42973
                },
                "index": "page_2f2601f284248191988955dbf4d04a51",
                "payload_count": 20,
                "bytes": 455051,
                "fragments": 49,
                "pages": 4,
                "all_payloads_reassembled_and_hash_exact": True
            },
            "custody": {
                "path": "reviews/NineScan.ROOT_SOURCE_CUSTODY.json",
                "git_blob": "db27f549fccd7fd2ef6d30d928199e49ea5259d5",
                "sha256": "a50574207324ddbf775005cbbcdf4593dff1db324184023d75bcca88633fe574",
                "bytes": 537
            }
        },
        "interval": {
            "path": "reviews/Interval.extraction_peer.json",
            "git_blob": "711d03682c1bd609e0f6237937b86ae9d2a5fb21",
            "sha256": "0db95db96f47dc41552713383be5ffb0144402fe93a6a99269b811fe82f80e8b",
            "bytes": 4780,
            "schema": "e8-interval-standalone-extraction-independent-source-review-v1",
            "status": "PASS_EXACT_EXTRACTION_IMPORT_NAMESPACE_API_AND_CUSTODY_ONLY_UNCOMPILED",
            "source": {
                "git_blob": "5f42c706cf393dbbdb2b8b548f0b1bbf512c8af4",
                "sha256": "c21535f1f09681d6b39442a42594804d61114f672c52950cfdb6cad3f0f389c9",
                "bytes": 15242
            },
            "source_derivation": {
                "git_blob": "51a8d8752273cc030f6d3ae0f8628787de0579e3",
                "sha256": "9e9b9d33f33cb135e44a9e960a002466f4ffd14bd15074e508aca29ab5367dcc",
                "bytes": 4257
            },
            "source_api": {
                "git_blob": "eae721c959303492b4672a404992b459c4c1f1ee",
                "sha256": "4085ebe6cb8241a51875be074e8de00bb5758da6b834970e4da9b7b7aeeb987e",
                "bytes": 29948
            },
            "checks": {
                "path": "reviews/Interval.EXTRACTION_CHECKS.json",
                "git_blob": "77d886a4f88ed1a3f0cae8ecb69e0f377b926d5b",
                "sha256": "c188ff648ceab5ee59d6bad8e3b8ea0c7711bae5a564a9a04bd18d12ccfc0afc",
                "bytes": 39182
            },
            "check_count": 122,
            "mathematics_review": {
                "path": "reviews/Interval.ROOT_MATHEMATICS.json",
                "git_blob": "562e416f1c4a432fd97f5b9a4c36ce46854e181d",
                "sha256": "23eb4037c6380d444a1bc22aac88ec65e837a955b9c806c0402c9f51f166adfa",
                "bytes": 21986
            },
            "custody": {
                "path": "reviews/Interval.CANONICAL_CUSTODY.json",
                "git_blob": "3f59213f0d466a43fa9efff8dbf3f63c8e894128",
                "sha256": "85b66660c84f147939d988af45addd487b62649cd2e1d54fbd188641807e3445",
                "bytes": 1054
            }
        }
    },
    "complete100_binding": {
        "path": "dependencies/COMPLETE_ORIGINAL100.json",
        "git_blob": "4c35cc0677238023b2d5e0a76e98db9c21643f39",
        "sha256": "8d9c540e4af8fe4325dd8bc8dc9b7270b853f470f79b1ba63fb04e3081e722c1",
        "bytes": 166016
    },
    "source_api": {
        "path": "references/Adjacent18.API.json",
        "git_blob": "6208641bc72ea6875522d024936debd13b5b5ba3",
        "sha256": "fc94d91e2479dd915d86f43c9a7a995327ea3d2f6ca8229ae1b65f64a7c7ed8f",
        "bytes": 26406
    },
    "source_packet": {
        "path": "packets/Adjacent18.SOURCE_PACKET.json",
        "git_blob": "83af9c89e57bea083b69f81bf86b03b70c01c90b",
        "sha256": "5f51f761eb63a722470adff3511818b56bcb96bc6267a30f9e58d5ebdb5851c2",
        "bytes": 14237
    },
    "source_dependencies": {
        "path": "dependencies/Adjacent18.COMPLETE100.json",
        "git_blob": "df7449314068227167c7dd30c75535ac29f13ed1",
        "sha256": "3376b878cc3aa1fb7d47bd442de9c64f7b5d0c82439164e19c531cb89d9c7eeb",
        "bytes": 137917
    },
    "same_batch_predecessors_require_successful_strict_gates": True,
    "nine_source_packet": {
        "path": "packets/NineScan.SOURCE_PACKET.json",
        "git_blob": "30881e1f0f10a1a9db33800a2ed65d3f6b539d97",
        "sha256": "493ea061f0c03ca9625c31ca4a9fbe817bf5ca2625a007f04712c572053d10e1",
        "bytes": 10791
    },
    "nine_source_api": {
        "path": "references/NineScan.API.json",
        "git_blob": "b0c5c278055a85f0083449a2ff1567bfc0e1269e",
        "sha256": "a3fdc97ebec3e91186333e1a7335464a2ba18a388a69ac6713b7595fd59a985e",
        "bytes": 27195
    },
    "nine_source_dependencies": {
        "path": "dependencies/NineScan.COMPLETE100.json",
        "git_blob": "7e4685d371fff2ec00c14d40f88eacd1463822b9",
        "sha256": "9c9f2e0555d9cfad6b5f706037db7db04417b9383b3ef0bb5bb82764e5f390ce",
        "bytes": 139285
    },
    "interval_source_derivation": {
        "path": "derivation/Interval.CANONICAL_SOURCE.json",
        "git_blob": "51a8d8752273cc030f6d3ae0f8628787de0579e3",
        "sha256": "9e9b9d33f33cb135e44a9e960a002466f4ffd14bd15074e508aca29ab5367dcc",
        "bytes": 4257
    },
    "interval_source_api": {
        "path": "references/Interval.API.json",
        "git_blob": "eae721c959303492b4672a404992b459c4c1f1ee",
        "sha256": "4085ebe6cb8241a51875be074e8de00bb5758da6b834970e4da9b7b7aeeb987e",
        "bytes": 29948
    }
}
BUNDLE_BINDINGS = [
    {
        "path": "bundle/fixed_input/SOURCE_PACKET.fixed622.json",
        "sha256": "cf512a0a70089c9910fba4dbf775b5e14f9c482e810eae741dae7e5774121610",
        "bytes": 12568
    },
    {
        "path": "bundle/fixed_input/SOURCE_REVIEW.fixed622.json",
        "sha256": "04517f0202943d2add3139a4d16f67b53ff4fa5c15527fab0679dc6a1b301514",
        "bytes": 12404
    },
    {
        "path": "bundle/packets/after622.SOURCE_PACKET.json",
        "sha256": "a8fe120f912c25ac89b0158dd8e8f626db57373a1b1d09540090127dd9a3a4f1",
        "bytes": 5980
    },
    {
        "path": "bundle/packets/fixed622_native_dispatch.SOURCE_PACKET.json",
        "sha256": "62307124a26c3031869e97fcb440aaef5a8246ce9db4aec25cfeef6d290cb34b",
        "bytes": 16598
    },
    {
        "path": "bundle/reviews/after622.source_peer.json",
        "sha256": "efe08e5c41f1e1211374a239e32d90cb0b82c0d46435bae30e29c535c3555c29",
        "bytes": 8274
    },
    {
        "path": "bundle/reviews/fixed622_native_dispatch.root.json",
        "sha256": "a684147fc0cd015221da05289d3704c6dd658729bb840e052f25183fd41b6e8a",
        "bytes": 5956
    },
    {
        "path": "bundle/specification/FIXED622_NATIVE_DISPATCH.json",
        "sha256": "aec88b8428fbd5bb427c2fe3de641688325e515d0826cef7f51b5d2ccadd2364",
        "bytes": 5267
    },
    {
        "path": "bundle/references/LocalColumns.lean",
        "sha256": "816b61c516702d15f199a9771259d2bad5e3a120194447ba65cb4237497cbc96",
        "bytes": 15156
    },
    {
        "path": "bundle/references/Rotation.lean",
        "sha256": "a8da7b3a81ad22cc3192a34be3062fe664f06ac54ce4046577f1aa7b003d70ce",
        "bytes": 11974
    },
    {
        "path": "bundle/references/PrefixReturn.lean",
        "sha256": "8d1b8670e4026ec80ba6a77670fccb326f3e5e214b3f79d92f91c6511f639033",
        "bytes": 6514
    },
    {
        "path": "bundle/references/WidthFourFrames.lean",
        "sha256": "99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911",
        "bytes": 20814
    },
    {
        "path": "bundle/references/LiteralAdapter.lean",
        "sha256": "192947e588fb21dbc13dc498a20a91f69469eb35b18aaba8ea616effcce78acc",
        "bytes": 10923
    },
    {
        "path": "bundle/references/PeriodicCapGluingCore.lean",
        "sha256": "bb347441cc0cb0b1da3cd1eb2bb14dafc20d2b03a726da10f7c73c51eccaf890",
        "bytes": 15104
    },
    {
        "path": "bundle/references/Mass.lean",
        "sha256": "702621162dc188e9431df3c9b9c743c0358203065fc84c16b890a3e84c9d9eba",
        "bytes": 11641
    },
    {
        "path": "bundle/references/LiteralBridge.lean",
        "sha256": "29cf012f33293eeb02c8d2daab434c06f0626d4899158d44b391636c8efce869",
        "bytes": 8184
    },
    {
        "path": "bundle/packets/Adjacent18.SOURCE_PACKET.json",
        "sha256": "5f51f761eb63a722470adff3511818b56bcb96bc6267a30f9e58d5ebdb5851c2",
        "bytes": 14237
    },
    {
        "path": "bundle/references/Adjacent18.API.json",
        "sha256": "fc94d91e2479dd915d86f43c9a7a995327ea3d2f6ca8229ae1b65f64a7c7ed8f",
        "bytes": 26406
    },
    {
        "path": "bundle/dependencies/Adjacent18.COMPLETE100.json",
        "sha256": "3376b878cc3aa1fb7d47bd442de9c64f7b5d0c82439164e19c531cb89d9c7eeb",
        "bytes": 137917
    },
    {
        "path": "bundle/derivation/Adjacent18.SOURCE_INVERSE.json",
        "sha256": "781eddec25170ceca117e7fb19c9feab4d0ecabe612dad023010476f625383d8",
        "bytes": 8544
    },
    {
        "path": "bundle/reviews/Adjacent18.source_peer.json",
        "sha256": "96c844c1a152f684d7aebe086dd3d14fcd5d017c7df89641bd17f5ab4391420e",
        "bytes": 13658
    },
    {
        "path": "bundle/reviews/Adjacent18.SOURCE_CHECKS.json",
        "sha256": "1360e06a6c4b2042d3aad6ed520e43e56ff699a3194fca7592c6e8641f6b5026",
        "bytes": 158775
    },
    {
        "path": "bundle/references/ACTUAL_CROP_DEFINITIONS.json",
        "sha256": "5bc3eea9299c0bee458a79149b894b627d5271ed494fe8e7ba4aeea77edc3694",
        "bytes": 11079
    },
    {
        "path": "bundle/history/Adjacent18.odd_only.lean",
        "sha256": "9c1dfa660720cea5401eb3f3739cf77deabefddea6554d319318efbb7da6fb34",
        "bytes": 8458
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkOddEighteenPredecessor.lean",
        "sha256": "3ccdd45c7acc5aa0240927c7253e67695732704164127f090db9dfcef23df7ea",
        "bytes": 15955
    },
    {
        "path": "bundle/dependencies/COMPLETE_ORIGINAL100.json",
        "sha256": "8d9c540e4af8fe4325dd8bc8dc9b7270b853f470f79b1ba63fb04e3081e722c1",
        "bytes": 166016
    },
    {
        "path": "bundle/specification/ADJACENT18_NINE_INTERVAL_TARGET_DESCRIPTOR.json",
        "sha256": "f15246e87b007d289b1e792f0dc60cc3f47a6d5f205bb454da9682d972309ed6",
        "bytes": 57259
    },
    {
        "path": "bundle/actual_binding/ACTUAL_FIXED622_BINDING.json",
        "sha256": "5dc2bf95d7ecf1ce6f2d95d5b5c718499dc74c68a28367813988707895ae9f11",
        "bytes": 10123
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkEvenNineBalance.lean",
        "sha256": "eb1497f25171fd2dfca7645a3dcae50d1af5ea49ae2127f0ef61cd6afb998915",
        "bytes": 13929
    },
    {
        "path": "bundle/packets/NineScan.SOURCE_PACKET.json",
        "sha256": "493ea061f0c03ca9625c31ca4a9fbe817bf5ca2625a007f04712c572053d10e1",
        "bytes": 10791
    },
    {
        "path": "bundle/references/NineScan.API.json",
        "sha256": "a3fdc97ebec3e91186333e1a7335464a2ba18a388a69ac6713b7595fd59a985e",
        "bytes": 27195
    },
    {
        "path": "bundle/dependencies/NineScan.COMPLETE100.json",
        "sha256": "9c9f2e0555d9cfad6b5f706037db7db04417b9383b3ef0bb5bb82764e5f390ce",
        "bytes": 139285
    },
    {
        "path": "bundle/derivation/NineScan.SOURCE_DERIVATION.json",
        "sha256": "8fa1f2234944676b77d7aa98ea8b68de0a83517b9ab364a00917e95bc1d07a3f",
        "bytes": 3458
    },
    {
        "path": "bundle/specification/NineScan.CONTRACT.json",
        "sha256": "b294e606c4ff451435616d865ea86f573b5ec1a16799d5926df43371f50e772d",
        "bytes": 1601
    },
    {
        "path": "bundle/reviews/NineScan.root_source_peer.json",
        "sha256": "7b8b3968af7c9af5070938a7f6deb3d71e3d87fa9431820d8f5262789ced563c",
        "bytes": 25649
    },
    {
        "path": "bundle/reviews/NineScan.ROOT_SOURCE_CUSTODY.json",
        "sha256": "a50574207324ddbf775005cbbcdf4593dff1db324184023d75bcca88633fe574",
        "bytes": 537
    },
    {
        "path": "bundle/source/P196/NeutralNineCap/EightBulkEighteenIntervalPullback.lean",
        "sha256": "c21535f1f09681d6b39442a42594804d61114f672c52950cfdb6cad3f0f389c9",
        "bytes": 15242
    },
    {
        "path": "bundle/derivation/Interval.CANONICAL_SOURCE.json",
        "sha256": "9e9b9d33f33cb135e44a9e960a002466f4ffd14bd15074e508aca29ab5367dcc",
        "bytes": 4257
    },
    {
        "path": "bundle/references/Interval.API.json",
        "sha256": "4085ebe6cb8241a51875be074e8de00bb5758da6b834970e4da9b7b7aeeb987e",
        "bytes": 29948
    },
    {
        "path": "bundle/reviews/Interval.extraction_peer.json",
        "sha256": "0db95db96f47dc41552713383be5ffb0144402fe93a6a99269b811fe82f80e8b",
        "bytes": 4780
    },
    {
        "path": "bundle/reviews/Interval.EXTRACTION_CHECKS.json",
        "sha256": "c188ff648ceab5ee59d6bad8e3b8ea0c7711bae5a564a9a04bd18d12ccfc0afc",
        "bytes": 39182
    },
    {
        "path": "bundle/reviews/Interval.ROOT_MATHEMATICS.json",
        "sha256": "23eb4037c6380d444a1bc22aac88ec65e837a955b9c806c0402c9f51f166adfa",
        "bytes": 21986
    },
    {
        "path": "bundle/reviews/Interval.CANONICAL_CUSTODY.json",
        "sha256": "85b66660c84f147939d988af45addd487b62649cd2e1d54fbd188641807e3445",
        "bytes": 1054
    },
    {
        "path": "bundle/history/Interval.full_source02.lean",
        "sha256": "f4a281d02dcc0977fae289790fba568d07ea4d4c54f8febae82f021165dae699",
        "bytes": 28156
    },
    {
        "path": "bundle/reviews/Interval.SOURCE02_CUSTODY.json",
        "sha256": "54866a524053af358e300c5b9bd735fed6e7680c260d2bba88258d1ae6dbd33a",
        "bytes": 4506
    },
    {
        "path": "bundle/proof_plan.json",
        "sha256": "18034a23b3eb4ee2fb912b95a866c0791aac24aeb097da21d9b04c3c1c6d52e3",
        "bytes": 317768
    }
]
NEW_GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
RESULT_INTAKE = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
CI = "research/ci/e8_prefix_certificate_recovery/"
NEW_GATE_PATH = "research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py"
RESULT_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
NEW_PLAN = "research/ci/e8_prefix_certificate_recovery/adjacent18_nine_interval01_source_pins.json"
SOURCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/sources"
EVIDENCE_PREFIX = "research/checkpoints/e8-prefix-certificate-recovery/evidence/adjacent18_nine_interval01_from_fixed622_v1"
TOOLS_TREE = "7a2212e642c70d6c13ef32511f0817390b646618"
CATALOG_SHA = "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a"
VERIFY_SHA = "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
LOCAL_BRANCH = "e8-native-source/e8-adjacent18-nine-interval01"
COHORT_ID = "adjacent18_nine_interval"
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkOddEighteenPredecessor",
    "P196.NeutralNineCap.EightBulkEvenNineBalance",
    "P196.NeutralNineCap.EightBulkEighteenIntervalPullback"
]
TARGET_BINDINGS = {
    "P196.NeutralNineCap.EightBulkOddEighteenPredecessor": {
        "module": "P196.NeutralNineCap.EightBulkOddEighteenPredecessor",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkOddEighteenPredecessor.lean",
        "sha256": "3ccdd45c7acc5aa0240927c7253e67695732704164127f090db9dfcef23df7ea",
        "bytes": 15955,
        "imports": [
            "P196.NeutralNineCap.EightBulkLocalColumns"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkOddEighteenPredecessor.even_adjacent_eighteen_predecessor",
            "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_two_edge_predecessor",
            "NeutralNineCap.EightBulkOddEighteenPredecessor.odd_adjacent_eighteen_predecessor",
            "NeutralNineCap.EightBulkOddEighteenPredecessor.returning_phase_eight_eighteen_pair_predecessor"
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
    "P196.NeutralNineCap.EightBulkEvenNineBalance": {
        "module": "P196.NeutralNineCap.EightBulkEvenNineBalance",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkEvenNineBalance.lean",
        "sha256": "eb1497f25171fd2dfca7645a3dcae50d1af5ea49ae2127f0ef61cd6afb998915",
        "bytes": 13929,
        "imports": [
            "P196.NeutralNineCap.EightBulkOddEighteenPredecessor"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_seven_nine_pair_balance",
            "NeutralNineCap.EightBulkEvenNineBalance.returning_phase_eight_eighteen_pair_balanced_predecessor"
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
    "P196.NeutralNineCap.EightBulkEighteenIntervalPullback": {
        "module": "P196.NeutralNineCap.EightBulkEighteenIntervalPullback",
        "path": "research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkEighteenIntervalPullback.lean",
        "sha256": "c21535f1f09681d6b39442a42594804d61114f672c52950cfdb6cad3f0f389c9",
        "bytes": 15242,
        "imports": [
            "P196.NeutralNineCap.EightBulkEvenNineBalance"
        ],
        "endpoints": [
            "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_predecessor",
            "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_two_edge_profile",
            "NeutralNineCap.EightBulkEighteenIntervalPullback.returning_phase_eight_eighteen_interval_nine_residue"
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
    "printed_endpoints": 9,
    "restored_endpoints": 0,
    "new_endpoints": 9
}
EXPECTED_SCOPE = {
    "graph_query": False,
    "reused_pairs": 622,
    "accepted_sources_repeated": False,
    "accepted_sources_recompiled": False,
    "accepted_sources_replayed": False,
    "source_only": True,
    "new_sources_uncompiled": True,
    "mathematical_acceptance_claimed": False,
    "literal_modules": 0,
    "proof_modules": 3,
    "printed_endpoints": 9,
    "endpoint_counts": [
        4,
        2,
        3
    ],
    "accepted_dependency_count": 100,
    "per_source_dependency_counts": {
        "P196.NeutralNineCap.EightBulkOddEighteenPredecessor": 100,
        "P196.NeutralNineCap.EightBulkEvenNineBalance": 100,
        "P196.NeutralNineCap.EightBulkEighteenIntervalPullback": 100
    },
    "same_cohort_imports": [
        {
            "module": "P196.NeutralNineCap.EightBulkEvenNineBalance",
            "imports": [
                "P196.NeutralNineCap.EightBulkOddEighteenPredecessor"
            ]
        },
        {
            "module": "P196.NeutralNineCap.EightBulkEighteenIntervalPullback",
            "imports": [
                "P196.NeutralNineCap.EightBulkEvenNineBalance"
            ]
        }
    ],
    "requires_LocalColumns": True,
    "requires_MovingStencil": False,
    "requires_EvenTerminalBoundary": False,
    "requires_Scalar03": False,
    "original196_to_e8_bridge_proved": False,
    "P196_status": "UNDECIDED",
    "actual622_bound": True,
    "native_consumer_dispatch_closed": True
}
PLAN_KEYS = {"schema", "binding_status", "repository", "branch", "workflow_path", "runner",
    "helpers", "artifacts", "source", "original_intake", "accepted_input", "staging", "limits"}

INPUT_VALIDATOR_PATH = "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py"
INPUT_VALIDATOR_SHA = "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231"
INPUT_PROFILE = {
    "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
    "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
    "bytes": 44980
}
INPUT_PLAN_VALUE = {
    "schema": "e8-native-scalar-moving-compatible622-plan-v1",
    "status": "ACTUAL_ORIGINAL_RECORDS_BOUND_PENDING_COMPOSITION",
    "execution_mode": "metadata_only",
    "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py",
    "intake_sha256": "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231",
    "original_native_intake": {
        "path": "research/ci/e8_prefix_certificate_recovery/intake_native_targets.py",
        "sha256": "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d",
        "bytes": 49311
    },
    "original_partitioned_intake": {
        "path": "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py",
        "sha256": "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556",
        "bytes": 55258
    },
    "utility_path": "research/ci/d13_spatial4_periodfree/gate.py",
    "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
    "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py",
    "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95",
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
    "common_parent": {
        "pairs": 620,
        "source_plan_sha256": "1f8b84dfa06a34d6d7a5a9fd2dff1f6e5a61f45d08d6ac1f1f013fb139f663df",
        "intake_receipt_sha256": "f456983472da3510597ac974b84e3c96945a895963880739742a93d4cee33149",
        "modules_sha256": "49416e618d23c50b1f70684e09784704011c78d32714c6e6f255a2c3b15a9130"
    },
    "cohorts": [
        {
            "id": "scalar",
            "intake": {
                "pairs": 618,
                "source_plan_sha256": "3155e0cc5bb771ba7f8ac24899caa2acb27b500ff93c069acb258f051ebf0cae",
                "intake_receipt_sha256": "e0102bcf5b23fa4c16c8f5cb7b12d5a0f30b43e2c6f6a4ec2f1f67aa0391220d",
                "modules_sha256": "f203ab8706a2a3225b5a6c31a239db36802bb6de5e519161201a87cb54d826f6"
            },
            "transport_artifact": {
                "bytes": 25982504,
                "sha256": "f5c4a725313158d065fc21ed02d895c880a81855827bc6bed4472b9ad43e7a6b",
                "gate_prefix": "gate",
                "gate_manifest": "gate/artifact_files.json",
                "gate_manifest_sha256": "fbcf2d16a460dd1066c2d57e1fb9e3623c90071c4fc157336ddd18d185b52ac0",
                "gate_manifest_entries": 1779,
                "execution_sha256": "629ac079d756adac0887f8eaacc4323f91971e26078a55b17e5bbbb3a263a233",
                "source_plan_sha256": "51334bc44a8f156fb539f1a5255b2d7d5edb6411dc14194fa79915cc9dc947c7",
                "master_status": "passed",
                "source_commit": "b30f9b85fe2be15c95e29aa736d0809ca159511c",
                "baseline_intake_prefix": None,
                "baseline_intake_receipt_sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
                "baseline_modules_sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a",
                "baseline_pair_count": 616,
                "accepted_target_order": [
                    "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction",
                    "P196.NeutralNineCap.EightBulkCanonicalMovingStencil"
                ],
                "accepted_targets": {
                    "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction": {
                        "source_sha256": "b0f246e481fff0b987d9f8e6a9ffdedc64c4bd8361591ff37707f5cfb393a0f1",
                        "object_sha256": "0deec5cfa774355f526fd7eaa5dfb137b03a386011e2bb182b5e99e395ca5715",
                        "receipt_sha256": "38db183ba00b4830fba8f8b7178f6d6b1282d6e734e32af90a459886739dd51b"
                    },
                    "P196.NeutralNineCap.EightBulkCanonicalMovingStencil": {
                        "source_sha256": "ebe819698918fccf2bb9ec34c6e63f3b60e312bed294a30bf02198e19a3516f8",
                        "object_sha256": "314f1fbea43028700473e3eed6dc23286aa6de662b27d21f35e713e2894d2d57",
                        "receipt_sha256": "7f8efb26b514aac91579915413f4f8aa313ba31eedf9e29c0aa39ee25d71634f"
                    }
                },
                "accepted_pair_count": 618,
                "execution_mode": "native",
                "native_run_id": "e8-native-depth4-partition-scalar03moving01-51866911949",
                "source_tree": "95a6496eeddcaf8bac572e2f0d44ccf9dbb536a9",
                "native_context_sha256": "aaf41b0631c1116394278a354e6938132e2055a6684b183eed0491a8fa852e16",
                "baseline_source_plan_sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
                "native_source_packet": {
                    "prefix": "native_source",
                    "manifest_sha256": "0e3750b7751674821661a811ca64e623191a8cf61a6806729775217b7e743f41",
                    "manifest_bytes": 535723,
                    "bundle_sha256": "65e4147ec1cc3da6c15902b35b705ba8ec78daf53b95d046c4103929f6682b70",
                    "bundle_bytes": 5152196,
                    "delta_sha256": "6864f413a512cf15708d4f8f4b54a520da5f1d95e13eee705937bce85adce78e",
                    "delta_bytes": 12752872
                }
            },
            "target_order": [
                "P196.NeutralNineCap.EightBulkWidthTwoScalarObstruction",
                "P196.NeutralNineCap.EightBulkCanonicalMovingStencil"
            ],
            "parent_cohort": "local",
            "parent_intake": {
                "pairs": 616,
                "source_plan_sha256": "03445d05ddb859f70a988b52dec9aca5e9c2bceadcb0ebf0b0717efd08ebaa12",
                "intake_receipt_sha256": "0a7075f64cac66a755eeec969c1bc9986862d14e38aad0f17dd6fd3f4a66d491",
                "modules_sha256": "05f1a89e789a22f49602d127fe35f451d7e85b3951983e5223a7f2bdef51fb5a"
            }
        }
    ],
    "storage": {
        "mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY",
        "maximum_copy_bytes": 25598848712,
        "minimum_free_after_bytes": 268435456
    },
    "base_sibling_intake": {
        "path": "research/ci/e8_prefix_certificate_recovery/intake_physical_width_compatible620_v1.py",
        "sha256": "aedfeec8c8f0f8bcaaea7787ef866c037fb957966d3c7ee34f91c059e05d0058",
        "bytes": 65482
    },
    "base_sibling_profile": {
        "path": "research/ci/e8_prefix_certificate_recovery/physical_width_compatible620_profile_v1.json",
        "sha256": "178bc89a11d3b763f5a9aaec36b5ed7d1c3a90b4bb1bbef555a3d651a344f17b",
        "bytes": 49578
    },
    "composition_profile": {
        "path": "research/ci/e8_prefix_certificate_recovery/scalar_moving_compatible622_profile_v1.json",
        "sha256": "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb",
        "bytes": 44980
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
    "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
    "bytes": 73969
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
        "role": "future_native_result_intake",
        "path": "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py",
        "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
        "bytes": 73969,
        "control_path": "research/ci/e8_outer_shifted_second_source_prepare01_v1/fixed_input/intake_after_scalar_moving622_v1.py"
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
        need(repo == controls / "e8-adjacent18-nine-interval-checkout", "Unexpected nested source checkout")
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
             for item in STAGING["actual_metadata"]), "Actual fixed622 bindings remain unclosed")
    need(isinstance(NATIVE_RESULT_INTAKE, dict) and
         set(NATIVE_RESULT_INTAKE) == {"path", "sha256", "bytes"} and
         isinstance(NATIVE_RESULT_INTAKE["path"], str) and
         isinstance(NATIVE_RESULT_INTAKE["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", NATIVE_RESULT_INTAKE["sha256"]) and
         type(NATIVE_RESULT_INTAKE["bytes"]) is int and NATIVE_RESULT_INTAKE["bytes"] > 0,
         "Separate fixed622 native-result dispatch remains unbound")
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
        for name in ("inputs", "accepted622", "input_bundle", "freeze"):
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
         "Actual fixed622 source plan differs from the independently reviewed fixed composition")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    need(plan["intake_path"] == INPUT_VALIDATOR_PATH and
         plan["intake_sha256"] == INPUT_VALIDATOR_SHA and
         plan["composition_profile"] == INPUT_PROFILE and
         plan["common_parent"] == EXPECTED_BASE620 and
         len(plan["cohorts"]) == 1 and plan["cohorts"][0]["intake"] == EXPECTED_SCALAR618,
         "Original fixed forest and Scalar branch bindings differ")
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
    spec = importlib.util.spec_from_file_location("unchanged_fixed622_original_contexts", helper_path)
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
        need(len(recovered["modules"]) == 622 and
             sha(recovered["receipt_path"]) == ACCEPTED["intake_receipt_sha256"],
             "Original fixed622 existing-input validation mismatch")
        need(accepted_metadata(c) == actual, "Original622 metadata changed during validation")
        write_json(c["evidence"] / "ORIGINAL_RECOVERED.json",
            {"status": "PASS", "controller_sha256": INPUT_VALIDATOR_SHA, "accepted_input": actual,
             "input": str(accepted), "context": c["context"], "proof_actions": 0,
             "original_intake_main_invocations": 0, "original_receipts_rewritten": False,
             "original_forest_and_scalar_contexts_preserved": True})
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
    command(c, "restore622", [sys.executable, str(pinned(c["controls"], HELPERS["delta_content"])),
        "restore", *base_arguments(c), "--delta-archive", str(delta),
        "--delta-archive-bytes", str(DELTA_ZIP["bytes"]), "--delta-archive-sha256", DELTA_ZIP["sha256"],
        "--delta-manifest-sha256", DELTA_MANIFEST, "--accepted-pairs", "622",
        "--source-plan-sha256", ACCEPTED["source_plan_sha256"],
        "--intake-receipt-sha256", ACCEPTED["intake_receipt_sha256"],
        "--modules-sha256", ACCEPTED["modules_sha256"], "--output", str(c["root"] / "accepted622")],
        c["controls"], LIMITS["wall_seconds"])
    rec = read_json(c["root"] / "accepted622/RESTORATION_ACTION.json")
    need(rec["status"] == "EXACT_DELTA_CONTENT_TRANSPORT_RESTORE_PASS" and
         rec["accepted_input"] == ACCEPTED and rec["producer_sha256"] == PARTITION_TRANSPORT,
         "Original exact622 delta restore failed")
    original_recovered(c, c["root"] / "accepted622/intake")
    write_json(c["evidence"] / "ACTUAL_INTAKE_BINDINGS.json", dict(ACCEPTED))
    check_source(c, "restored-final")
    return {"status": "EXACT_SOURCE_AND_ORIGINAL622_RESTORED", "accepted_input": ACCEPTED,
            "original_fixed622_recovered_invoked": True, "original_intake_main_invocations": 0,
            "original_receipts_rewritten": False}

# No result_archive, intake main, result packer or duplicate transport production.

def validate_static(controls):
    manifest = read_json(pinned(controls, STATIC_INPUTS))
    need(manifest["schema"] == "e8-adjacent18-nine-interval-hosted-static-input-files-v1" and
         manifest["status"] == "EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED" and
         manifest["helper_invocations"] == manifest["proof_invocations"] == 0,
         "Static source inventory is not the fixed preparation")
    need(manifest["input_checkpoint_prefix"] == INPUT_CHECKPOINT and
         manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 45 and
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
    root = c["root"] / "accepted622/intake"
    keys = {"source_pins.json": "source_plan_sha256",
            "intake_receipt.json": "intake_receipt_sha256", "modules.json": "modules_sha256"}
    for item in STAGING["actual_metadata"]:
        need(item["filename"] in keys and item["sha256"] == ACCEPTED[keys[item["filename"]]],
             "Actual metadata descriptor differs")
        pinned(root, {"path": item["filename"], "sha256": item["sha256"], "bytes": item["bytes"]})
    receipt, modules = read_json(root / "intake_receipt.json"), read_json(root / "modules.json")
    need(receipt["schema"] == "e8-native-scalar-moving-compatible622-receipt-v1" and
         receipt["status"] == INTAKE_STATUS and receipt["pairs"] == len(modules) == 622,
         "Original actual622 metadata differs")
    need(receipt["accepted_target_count"] == 2 and receipt["reused_existing_pair_count"] == 620 and
         receipt["base_forest_intake"] == EXPECTED_BASE620 and
         receipt["composition_profile_sha256"] == INPUT_PROFILE["sha256"] and
         receipt["direct_input_validation_calls"] == 2 and
         receipt["all_original_chains_preserved"] is True and
         receipt["original_entries_unchanged"] is True,
         "Original independent forest and Scalar contexts changed")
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
         sorted(expected, key=lambda item: item["path"]), "Exact 45-input copy readback differs")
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
    need(accepted_metadata(c) == ACCEPTED, "Actual622 metadata changed")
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
               "historical_required_result_intake", "adjacent18_nine_interval_staging", "original_native_intake",
               "original_partitioned_intake", "base_sibling_intake", "base_sibling_profile",
               "composition_profile"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE and
         new["scope"]["actual622_bound"] is True and new["scope"]["native_consumer_dispatch_closed"] is True,
         "Only the fixed three-source, nine-endpoint bound scope is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate, fixed622 input validator or separate result pairing differs")
    for key in ("original_native_intake", "original_partitioned_intake", "base_sibling_intake",
                "base_sibling_profile", "composition_profile"):
        need(new[key] == INPUT_PLAN_VALUE[key], "Gate-compatible original control differs: " + key)
    actual_control = {"status": INTAKE_STATUS, "pairs": 622, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual622 validation authority differs")
    extra = [{"path": item["path"], "sha256": item["sha256"], "bytes": item["bytes"]}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    need(new["evidence"] == old["evidence"] + extra, "Original evidence was removed or rebound")
    extra_controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                      for item in SOURCE_CONTROL_BINDINGS]
    need(new["support_files"] == old["support_files"] + extra_controls,
         "Original support files or fixed validator additions differ")
    stage = new["adjacent18_nine_interval_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL622_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 100 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]},
          {"module": TARGET_ORDER[2], "imports": [TARGET_ORDER[1]]}] and
         stage["endpoint_counts"] == [4, 2, 3] and
         stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all100_required_imports_must_equal_actual_restored_map"] is True,
         "Current exact dependency binding differs")
    specification = read_json(pinned(bundle, {key: STAGING["closed_source_descriptor"][key]
                                            for key in ("path", "sha256", "bytes")}))
    need(specification["schema"] == "e8-adjacent18-nine-interval-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCES_AND_GENUINE_REVIEWS_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 3 and
         specification["scope"]["target_count"] == 3 and
         specification["scope"]["endpoint_count"] == 9 and
         specification["scope"]["endpoint_counts"] == [4, 2, 3] and
         specification["scope"]["same_cohort_imports"] == STAGING["same_cohort_imports"] and
         specification["scope"]["union_dependency_count"] == 100 and
         specification["scope"]["pending_mathematical_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]],
           "role": "EARLIER_COHORT_TARGET_NOT_ACCEPTED_INPUT"},
          {"module": TARGET_ORDER[2], "imports": [TARGET_ORDER[1]],
           "role": "EARLIER_COHORT_TARGET_NOT_ACCEPTED_INPUT"}],
         "Closed Adjacent18, NineScan and Interval nine-endpoint descriptor differs")
    review_item = STAGING["current_mathematical_reviews"]["adjacent18"]
    need(isinstance(review_item, dict), "Genuine Adjacent18 source peer remains unbound")
    source_packet = read_json(pinned(bundle, {key: STAGING["source_packet"][key]
                                            for key in ("path", "sha256", "bytes")}))
    source_api = read_json(pinned(bundle, {key: STAGING["source_api"][key]
                                         for key in ("path", "sha256", "bytes")}))
    source_deps = read_json(pinned(bundle, {key: STAGING["source_dependencies"][key]
                                          for key in ("path", "sha256", "bytes")}))
    source_peer = read_json(pinned(bundle, {key: review_item[key]
                                          for key in ("path", "sha256", "bytes")}))
    source_checks = read_json(pinned(bundle, {key: review_item["checks"][key]
                                            for key in ("path", "sha256", "bytes")}))
    source_target = specification["targets"][0]
    source_pin = {key: source_target[key] for key in ("git_blob", "sha256", "bytes")}
    packet_pin = {key: STAGING["source_packet"][key] for key in ("git_blob", "sha256", "bytes")}
    need(source_packet["schema"] == "e8-odd-eighteen-predecessor-source-packet-v1" and
         source_packet["status"] == "SOURCE_ONLY_UNCOMPILED" and
         source_packet["source"] == source_pin and
         type(source_packet["target_count"]) is int and source_packet["target_count"] == 1 and
         type(source_packet["endpoint_count"]) is int and source_packet["endpoint_count"] == 4 and
         len(source_packet["source_files"]) == 1 and
         source_packet["source_files"][0]["module"] == TARGET_ORDER[0] == source_target["module"] and
         source_packet["source_files"][0]["path"] ==
         "research/checkpoints/e8-odd-eighteen-predecessor-source-v1/sources/P196/NeutralNineCap/EightBulkOddEighteenPredecessor.lean" and
         {key: source_packet["source_files"][0][key] for key in ("git_blob", "sha256", "bytes")} == source_pin and
         source_packet["source_files"][0]["imports"] == source_target["imports"] ==
         ["P196.NeutralNineCap.EightBulkLocalColumns"] and
         source_packet["source_files"][0]["endpoints"] == source_packet["printed_endpoint_order"] ==
         source_target["endpoints"] and
         source_packet["source_files"][0]["classification"] == source_target["classification"] and
         source_packet["source_files"][0]["definition_only"] is False and
         source_packet["project_dependency_count"] == 100 and source_packet["original_input_record_count"] == 622 and
         source_packet["original_input_map"]["sha256"] == ACCEPTED["modules_sha256"] and
         source_packet["pending_imports"] == [] and source_packet["controls_created"] is False and
         all(source_packet[key] is None for key in
             ("genuine_full_source_peer", "new_source_freeze", "new_native_context",
              "new_native_result", "new_proof_object", "new_acceptance")) and
         set(source_packet["actions"]) == {"original_api_reads", "original_archive_downloads",
             "original_job_log_reads", "compiler_invocations", "checker_invocations", "proof_reruns",
             "workflow_invocations", "ref_updates", "local_executor_calls"} and
         all(type(value) is int and value == 0 for value in source_packet["actions"].values()),
         "Exact Adjacent18 source packet or source-only boundary differs")
    need(source_api["schema"] == "e8-odd-eighteen-predecessor-source-api-v1" and
         source_api["status"] == "SOURCE_ONLY_UNCOMPILED" and source_api["source"] == source_pin and
         source_api["source_module"] == source_target["module"] and
         source_api["imports"] == source_target["imports"] and
         source_packet["api"] == {key: STAGING["source_api"][key]
                                   for key in ("git_blob", "sha256", "bytes")} and
         source_packet["dependency_map"] == {key: STAGING["source_dependencies"][key]
                                              for key in ("git_blob", "sha256", "bytes")} and
         source_api["public_types"] == source_packet["new_public_types"] and
         [item["name"] for item in source_api["public_types"]] == source_packet["public_declaration_order"] and
         len(source_api["public_types"]) == 4 and len(source_api["spans"]) == 19 and
         source_api["new_proof_object"] is None and source_api["native_result"] is None and
         source_deps["schema"] == "e8-odd-eighteen-predecessor-accepted-dependencies-v1" and
         source_deps["status"] == "SOURCE_ONLY_UNCOMPILED" and
         source_deps["module"] == source_target["module"] and source_deps["source"] == source_pin and
         source_deps["imports"] == source_target["imports"] and
         source_deps["canonical_input"]["record_count"] == 622 and
         source_deps["canonical_input"]["map"] == source_packet["original_input_map"] and
         source_deps["project_dependency_count"] == len(source_deps["records"]) == 100 and
         source_deps["records"] == read_json(regular(bundle, "dependencies/COMPLETE_ORIGINAL100.json"))["records"] and
         source_deps["pending_dependencies"] == [] and source_deps["compiled"] is False and
         source_deps["new_proof_object"] is None and source_deps["new_native_result"] is None,
         "Current Adjacent18 API or complete original100 records differ")
    need(source_peer["schema"] == review_item["schema"] ==
         "e8-odd-eighteen-predecessor-independent-source-review-v1" and
         source_peer["status"] == review_item["status"] ==
         "PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED" and
         source_peer["subject"]["candidate"] == review_item["candidate"] ==
         "cf8e275a6d0797b97b04bd422080f0a0bac365cb" and
         source_peer["subject"]["tree"] == review_item["tree"] ==
         "1ad676261d7c1c58acd85e9113b630fdf1d4eb0c" and
         source_peer["subject"]["parent"] == review_item["parent"] == source_packet["parent"] and
         source_peer["subject"]["source"] == source_peer["source"] == review_item["source"] == source_pin and
         source_peer["subject"]["source_packet"] == source_peer["source_packet"] ==
         review_item["source_packet"] == source_target["source_packet"] == packet_pin and
         source_peer["source_files"] == source_packet["source_files"] and
         source_peer["source_api"] == source_packet["api"] and
         source_peer["source_inverse"] == source_packet["source_inverse"] and
         source_peer["public_declaration_order"] == source_packet["public_declaration_order"] and
         source_peer["printed_endpoint_order"] == source_packet["printed_endpoint_order"] and
         source_peer["scope"]["modules"] == 1 and source_peer["scope"]["endpoints"] == 4 and
         source_peer["scope"]["original_input_records"] == 622 and
         source_peer["scope"]["required_project_records"] == 100 and
         source_peer["scope"]["direct_imports"] == source_target["imports"] and
         source_peer["scope"]["pending_imports"] == [] and
         source_peer["scope"]["actual_crops"] == {"phase6": 0, "phase7": 1} and
         source_peer["scope"]["necessary_only"] is True and
         source_peer["dependencies"]["descriptor"] == source_packet["dependency_map"] and
         source_peer["dependencies"]["original_map"] == source_packet["original_input_map"] and
         source_peer["dependencies"]["records_checked"] == 100 and
         source_peer["dependencies"]["complete_records_equal"] is True and
         source_peer["dependencies"]["recursive_closure_exact"] is True and
         source_peer["dependencies"]["no_synthetic_context"] is True and
         source_peer["blockers"] == [] and source_peer["source_changes_requested"] == [] and
         type(source_peer["new_mathematical_acceptance"]) is int and
         source_peer["new_mathematical_acceptance"] == 0 and
         set(source_peer["actions"]) == set(source_packet["actions"]) | {"new_numerical_census"} and
         all(type(value) is int and value == 0 for value in source_peer["actions"].values()),
         "Genuine independent Adjacent18 source peer or actual caller scope differs")
    need(source_checks["schema"] == "e8-odd-eighteen-predecessor-independent-source-checks-v1" and
         source_checks["status"] == "PASS_SOURCE_ONLY_UNCOMPILED" and
         source_checks["subject"]["candidate"] == source_peer["subject"]["candidate"] and
         source_checks["subject"]["source"] == source_pin and
         source_checks["subject"]["source_packet"] == packet_pin and
         source_peer["checks"] == {key: review_item["checks"][key] for key in ("git_blob", "sha256", "bytes")} and
         type(source_checks["check_count"]) is int and
         source_checks["check_count"] == source_peer["check_count"] == len(source_checks["checks"]) == 491 and
         all(item["status"] == "PASS" for item in source_checks["checks"]) and
         all(type(source_checks[key]) is int and source_checks[key] == 0 for key in
             ("new_enumeration", "compiler_invocations", "original_actions", "ref_updates")) and
         len(source_target["intended_types"]) == 4 and
         all(item["source_header"] ==
             next(original["type_text"] for original in source_api["public_types"]
                  if original["name"] == item["endpoint"]) + " :="
             for item in source_target["intended_types"]) and
         specification["current_source_reviews"] == stage["current_source_reviews"] ==
         STAGING["current_mathematical_reviews"] and
         source_peer["correction_boundary"]["accepted_original_frame_source"]["git_blob"] ==
         "f846c0786ad091e9ccf95b5d0454a0ee880b93fb" and
         source_peer["correction_boundary"]["accepted_original_frame_source"]["sha256"] ==
         "99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911" and
         source_peer["correction_boundary"]["source_change_required"] is False,
         "Completed source checks, exact public headers or accepted frame revision differs")
    nine_item = STAGING["current_mathematical_reviews"]["nine_scan"]
    need(isinstance(nine_item, dict), "Genuine NineScan source peer remains unbound")
    nine_packet = read_json(pinned(bundle, {key: STAGING["nine_source_packet"][key]
                                          for key in ("path", "sha256", "bytes")}))
    nine_api = read_json(pinned(bundle, {key: STAGING["nine_source_api"][key]
                                       for key in ("path", "sha256", "bytes")}))
    nine_deps = read_json(pinned(bundle, {key: STAGING["nine_source_dependencies"][key]
                                        for key in ("path", "sha256", "bytes")}))
    nine_peer = read_json(pinned(bundle, {key: nine_item[key]
                                        for key in ("path", "sha256", "bytes")}))
    nine_custody = read_json(pinned(bundle, {key: nine_item["custody"][key]
                                           for key in ("path", "sha256", "bytes")}))
    nine_target = specification["targets"][1]
    nine_pin = {key: nine_target[key] for key in ("git_blob", "sha256", "bytes")}
    nine_packet_pin = {key: STAGING["nine_source_packet"][key]
                       for key in ("git_blob", "sha256", "bytes")}
    need(nine_packet["schema"] == "e8-even-nine-scan-balance-source-packet-v1" and
         nine_packet["status"] == "SOURCE_ONLY_UNCOMPILED" and
         nine_packet["source"] == nine_pin and
         nine_packet["module"] == TARGET_ORDER[1] == nine_target["module"] and
         nine_packet["namespace"] == TARGET_ORDER[1].removeprefix("P196.") and
         type(nine_packet["target_count"]) is int and nine_packet["target_count"] == 1 and
         type(nine_packet["public_endpoint_count"]) is int and
         nine_packet["public_endpoint_count"] == 2 and len(nine_packet["source_files"]) == 1 and
         nine_packet["source_files"][0]["source"] == nine_pin and
         nine_packet["source_files"][0]["module"] == nine_target["module"] and
         nine_packet["source_files"][0]["path"] ==
         "sources/P196/NeutralNineCap/EightBulkEvenNineBalance.lean" and
         nine_packet["source_files"][0]["imports"] == nine_target["imports"] == [TARGET_ORDER[0]] and
         [nine_packet["namespace"] + "." + name
          for name in nine_packet["source_files"][0]["public_endpoints"]] == nine_target["endpoints"] and
         nine_packet["frozen_provider_changed"] is False and
         nine_packet["pending_provider"]["module"] == TARGET_ORDER[0] and
         nine_packet["pending_provider"]["source"] == source_pin and
         nine_packet["pending_provider"]["packet"] == packet_pin and
         nine_packet["pending_provider"]["candidate"] == source_peer["subject"]["candidate"] and
         nine_packet["pending_provider"]["genuine_source_review"] ==
         {key: review_item[key] for key in ("git_blob", "sha256", "bytes")} and
         nine_packet["pending_provider"]["accepted"] is False and
         nine_packet["dependency_counts"] ==
         {"original_accepted_context": 622, "complete_accepted_project_records": 100,
          "additional_pending_project_modules": 1, "logical_project_closure": 101,
          "executable_merged_context": None} and
         set(nine_packet["runtime"]) == {"compiler", "proof_object", "native_result", "source_freeze", "workflow"} and
         all(value is None for value in nine_packet["runtime"].values()) and
         set(nine_packet["actions"]) == {"original_api_calls", "opaque_reads", "runtime_invocations",
             "compiler_calls", "checker_calls", "ref_writes", "workflow_activations"} and
         all(type(value) is int and value == 0 for value in nine_packet["actions"].values()),
         "Exact NineScan source or pending-provider role differs")
    need(nine_api["schema"] == "e8-even-nine-scan-balance-source-api-v1" and
         nine_api["status"] == "SOURCE_API_ONLY_UNCOMPILED" and
         nine_api["source"] == nine_pin and nine_api["namespace"] == nine_packet["namespace"] and
         nine_packet["source_api"] == {key: STAGING["nine_source_api"][key]
                                      for key in ("git_blob", "sha256", "bytes")} and
         nine_packet["dependencies"] == {key: STAGING["nine_source_dependencies"][key]
                                        for key in ("git_blob", "sha256", "bytes")} and
         nine_api["public_types"] == nine_packet["new_public_types"] and
         len(nine_api["public_types"]) == 2 and len(nine_api["excerpts"]) == 25 and
         nine_api["printed_endpoint_order"] ==
         nine_packet["source_files"][0]["public_endpoints"] and
         nine_api["new_lean_acceptance"] is False and
         nine_deps["schema"] == "e8-even-nine-scan-balance-dependencies-v1" and
         nine_deps["status"] == "SOURCE_ONLY_UNCOMPILED" and
         nine_deps["source"] == nine_pin and nine_deps["module"] == nine_target["module"] and
         nine_deps["imports"] == [TARGET_ORDER[0]] and
         nine_deps["canonical_input"]["map"] == source_packet["original_input_map"] and
         nine_deps["canonical_input"]["record_count"] == 622 and
         nine_deps["accepted_project_dependency_count"] == len(nine_deps["records"]) == 100 and
         nine_deps["logical_project_dependency_count"] == 101 and
         nine_deps["records"] == source_deps["records"] and
         len(nine_deps["pending_dependencies"]) == 1 and
         nine_api["pending_import"] == nine_deps["pending_dependencies"][0] and
         nine_deps["pending_dependencies"][0]["module"] == TARGET_ORDER[0] and
         nine_deps["pending_dependencies"][0]["source"] == source_pin and
         nine_deps["pending_dependencies"][0]["source_packet"] == packet_pin and
         nine_deps["pending_dependencies"][0]["independent_source_review"] ==
         {key: review_item[key] for key in ("git_blob", "sha256", "bytes")} and
         nine_deps["pending_dependencies"][0]["status"] == "PENDING_NATIVE_ACCEPTANCE" and
         nine_deps["pending_dependencies"][0]["accepted"] is False and
         nine_deps["compiled"] is False and nine_deps["new_proof_object"] is None and
         nine_deps["new_native_result"] is None and nine_deps["compatible_input_context"] is None and
         all(item["source_header"] ==
             next(original["text"] for original in nine_api["public_types"]
                  if nine_packet["namespace"] + "." + original["name"] == item["endpoint"]) + ":="
             for item in nine_target["intended_types"]),
         "NineScan exact API, original100 closure or public statements differ")
    need(nine_peer["schema"] == nine_item["schema"] ==
         "e8-root-even-nine-balance-source-peer-v1" and
         nine_peer["status"] == nine_item["status"] ==
         "PASS_INDEPENDENT_SOURCE_MATHEMATICS_API_AND_FULL_CUSTODY_UNCOMPILED" and
         nine_peer["subject"]["commit"] == nine_item["candidate"] ==
         "185c35dcc45a7e1583d01472404908b0f027e9e1" and
         nine_peer["subject"]["tree"] == nine_item["tree"] ==
         "bd2d1430f562e5384997e002d77fcfc7da85a4a5" and
         nine_peer["subject"]["parent"] == nine_item["parent"] ==
         nine_packet["parent"]["commit"] == source_peer["subject"]["candidate"] and
         nine_peer["subject"]["packet"] == nine_peer["source_packet"] ==
         nine_item["source_packet"] == nine_target["source_packet"] == nine_packet_pin and
         nine_peer["source"] == nine_item["source"] == nine_pin and
         nine_peer["source_api"] == nine_item["source_api"] == nine_packet["source_api"] and
         nine_peer["dependencies"] == nine_item["dependencies"] == nine_packet["dependencies"] and
         nine_peer["pending_provider"]["source"] == source_pin and
         nine_peer["pending_provider"]["candidate"] == source_peer["subject"]["candidate"] and
         nine_peer["pending_provider"]["genuine_source_peer"] ==
         {key: review_item[key] for key in ("git_blob", "sha256", "bytes")} and
         nine_peer["pending_provider"]["compiled"] is False and
         nine_peer["public_types"] == nine_packet["new_public_types"] and
         type(nine_peer["check_count"]) is int and
         nine_peer["check_count"] == nine_item["check_count"] == len(nine_peer["checks"]) == 173 and
         all(item["status"] == "PASS" for item in nine_peer["checks"]) and
         len(nine_peer["mathematical_findings"]) == 12 and
         nine_peer["full_library"] == nine_item["full_library"] and
         nine_peer["full_library"]["payload_count"] == 20 and
         nine_peer["full_library"]["bytes"] == 455051 and
         nine_peer["full_library"]["all_payloads_reassembled_and_hash_exact"] is True and
         nine_peer["tree"]["additions"] == 18 and nine_peer["tree"]["changed_nodes"] == 9 and
         nine_peer["tree"]["all_parent_sources_unchanged"] is True and
         nine_peer["tree"]["fresh_canonical_reconstruction"] is True and
         nine_peer["source_changes_requested"] == [] and nine_peer["blockers"] == [] and
         nine_peer["native_acceptance"] is False and nine_peer["compatible_accepted_context"] is None and
         nine_peer["new_mathematical_acceptance"] is False and
         type(nine_peer["proof_invocations"]) is int and nine_peer["proof_invocations"] == 0 and
         type(nine_peer["original_acquisitions"]) is int and nine_peer["original_acquisitions"] == 0 and
         nine_custody["schema"] == "e8-root-nine-scan-source-review-custody-v1" and
         nine_custody["root_review"] == {key: nine_item[key] for key in ("git_blob", "sha256", "bytes")} and
         nine_custody["source"] == nine_pin and nine_custody["compiled"] is False and
         nine_custody["all_full_readbacks_exact"] is True,
         "Genuine NineScan root source review or complete custody differs")
    interval_item = STAGING["current_mathematical_reviews"]["interval"]
    interval_derivation = read_json(pinned(bundle, {key: STAGING["interval_source_derivation"][key]
                                                   for key in ("path", "sha256", "bytes")}))
    interval_api = read_json(pinned(bundle, {key: STAGING["interval_source_api"][key]
                                            for key in ("path", "sha256", "bytes")}))
    interval_peer = read_json(pinned(bundle, {key: interval_item[key]
                                             for key in ("path", "sha256", "bytes")}))
    interval_checks = read_json(pinned(bundle, {key: interval_item["checks"][key]
                                               for key in ("path", "sha256", "bytes")}))
    interval_math = read_json(pinned(bundle, {key: interval_item["mathematics_review"][key]
                                             for key in ("path", "sha256", "bytes")}))
    interval_custody = read_json(pinned(bundle, {key: interval_item["custody"][key]
                                                for key in ("path", "sha256", "bytes")}))
    interval_target = specification["targets"][2]
    interval_pin = {key: interval_target[key] for key in ("git_blob", "sha256", "bytes")}
    interval_derivation_pin = {key: STAGING["interval_source_derivation"][key]
                              for key in ("git_blob", "sha256", "bytes")}
    need(interval_target["module"] == TARGET_ORDER[2] ==
         "P196.NeutralNineCap.EightBulkEighteenIntervalPullback" and
         interval_target["imports"] == [TARGET_ORDER[1]] and
         interval_derivation["schema"] == "e8-interval-standalone-source-derivation-v1" and
         interval_derivation["source"] == interval_item["source"] == interval_pin and
         interval_derivation["module"] == interval_target["module"] and
         interval_derivation["namespace"] == TARGET_ORDER[2].removeprefix("P196.") and
         interval_derivation["imports"] == interval_target["imports"] and
         interval_derivation["public_endpoints"] == interval_target["endpoints"] and
         len(interval_target["endpoints"]) == 3 and
         interval_derivation["public_type_bytes_unchanged"] is True and
         interval_derivation["proof_bodies_exact_from_added_region"] is True and
         interval_derivation["old_d1_proof_bodies_included"] is False and
         interval_derivation["header_change"]["preparer_namespace_guard_unchanged"] is True and
         interval_derivation["accepted_original_context"] == 622 and
         interval_derivation["accepted_original_project_records"] == 100 and
         interval_derivation["logical_project_dependencies"] == 102 and
         interval_derivation["compatible_accepted_context"] is None and
         interval_derivation["pending_providers"] ==
         [{"module": TARGET_ORDER[0], "source": source_pin},
          {"module": TARGET_ORDER[1], "source": nine_pin}] and
         type(interval_derivation["compiler_calls"]) is int and interval_derivation["compiler_calls"] == 0 and
         type(interval_derivation["original_calls"]) is int and interval_derivation["original_calls"] == 0,
         "Canonical interval extraction or pending predecessor roles differ")
    need(interval_api["schema"] == "e8-interval-standalone-extraction-api-v1" and
         interval_api["status"] == "SOURCE_ONLY_UNCOMPILED" and
         interval_api["source"] == interval_pin and
         interval_api["module"] == interval_target["module"] and
         interval_api["namespace"] == interval_derivation["namespace"] and
         interval_api["imports"] == interval_target["imports"] and
         interval_api["options"] == interval_target["options"] and
         interval_api["printed_endpoints"] == interval_target["endpoints"] and
         [item["name"] for item in interval_api["public_types"]] == interval_target["endpoints"] and
         [item["source_header"] for item in interval_api["public_types"]] ==
         [item["source_header"] for item in interval_target["intended_types"]] and
         len(interval_api["source_declarations"]) == 9 and
         len(interval_api["imported_public_supplier_types"]) == 3 and
         interval_api["exact_region"] == interval_derivation["exact_added_region"] and
         interval_api["mathematics_review"] == interval_derivation["mathematics_review"] ==
         {key: interval_item["mathematics_review"][key] for key in ("git_blob", "sha256", "bytes")} and
         interval_api["accepted_dependency_count"] == 100 and
         interval_api["pending_providers"] == interval_derivation["pending_providers"],
         "Interval canonical API or exact imported public suppliers differ")
    need(interval_math["schema"] == "e8-root-supplied-interval-source-peer-v1" and
         interval_math["status"] == "PASS_SOURCE_MATHEMATICS_API_AND_FULL_CUSTODY_UNCOMPILED" and
         interval_math["source"] == interval_derivation["derived_from"] and
         interval_math["added_region"] == interval_derivation["exact_added_region"] and
         type(interval_math["check_count"]) is int and
         interval_math["check_count"] == len(interval_math["checks"]) == 145 and
         all(item["status"] == "PASS" for item in interval_math["checks"]) and
         interval_math["source_changes_requested"] == [] and
         [item["text"] for item in interval_math["public_types"]] ==
         [item["text"] for item in interval_api["public_types"]],
         "Reviewed complete original interval arithmetic or unchanged type bodies differ")
    need(interval_peer["schema"] == "e8-interval-standalone-extraction-independent-source-review-v1" and
         interval_peer["status"] == "PASS_EXACT_EXTRACTION_IMPORT_NAMESPACE_API_AND_CUSTODY_ONLY_UNCOMPILED" and
         interval_peer["source"] == interval_peer["subject"]["source"] == interval_pin and
         interval_peer["source_derivation"] == interval_peer["subject"]["derivation"] ==
         interval_item["source_derivation"] == interval_derivation_pin and
         interval_peer["reused_mathematics_review"] == interval_derivation["mathematics_review"] and
         interval_peer["api"] == {key: STAGING["interval_source_api"][key]
                                  for key in ("git_blob", "sha256", "bytes")} and
         interval_peer["checks"] == {key: interval_item["checks"][key]
                                     for key in ("git_blob", "sha256", "bytes")} and
         interval_peer["public_endpoints"] == interval_target["endpoints"] and
         interval_peer["source_files"] ==
         [{"module": TARGET_ORDER[2], "path": "source/" + TARGET_ORDER[2].replace(".", "/") + ".lean",
           **interval_pin}] and
         interval_peer["dependencies"]["records_checked"] == 100 and
         interval_peer["dependencies"]["original_input_pairs"] == 622 and
         interval_peer["dependencies"]["pending_providers"] == interval_derivation["pending_providers"] and
         interval_peer["dependencies"]["compatible_accepted_context"] is None and
         type(interval_peer["check_count"]) is int and
         interval_peer["check_count"] == interval_checks["check_count"] ==
         len(interval_checks["checks"]) == 122 and
         all(item["status"] == "PASS" for item in interval_checks["checks"]) and
         interval_peer["blockers"] == [] and interval_peer["source_changes_requested"] == [] and
         type(interval_peer["new_mathematical_acceptance"]) is int and
         interval_peer["new_mathematical_acceptance"] == 0 and
         all(type(value) is int and value == 0 for value in interval_peer["actions"].values()) and
         interval_custody["schema"] == "e8-interval-canonical-namespace-library-custody-v1" and
         interval_custody["all_full_readbacks_exact"] is True and
         interval_custody["compiled"] is False and
         interval_custody["reused_math_review"] == interval_derivation["mathematics_review"],
         "Genuine independent interval extraction review or source custody differs")
    dispatch = read_json(pinned(bundle, {key: STAGING["native_consumer_dispatch"][key]
                                       for key in ("path", "sha256", "bytes")}))
    need(dispatch["schema"] == "e8-outer-shifted-second-fixed622-native-dispatch-binding-v1" and
         dispatch["status"] == "SOURCE_REVIEWED_FIXED_DISPATCH_ACTUAL_INPUT_BOUND_NATIVE_PENDING" and
         dispatch == stage["native_consumer_dispatch"] and
         dispatch["result_intake"] == NATIVE_RESULT_INTAKE and
         dispatch["input_validator"]["sha256"] == INPUT_VALIDATOR_SHA and
         dispatch["input_validator"]["path"] == INPUT_VALIDATOR_PATH and
         dispatch["gate_source_unchanged"]["sha256"] == NEW_GATE,
         "Existing-input and future-result APIs must remain distinct and exactly reviewed")
    binding = read_json(pinned(bundle, {key: STAGING["actual_binding_contract"][key]
                                      for key in ("path", "sha256", "bytes")}))
    need(binding["schema"] == "e8-adjacent18-nine-interval-fixed622-actual-binding-contract-v1" and
         binding["status"] == "ACTUAL_FIXED622_BOUND_SOURCE_UNCOMPILED" and
         binding["expected_input_pairs"] == 622 and binding["expected_depth"] == 16 and
         binding["expected_dependency_count"] == 100 and
         binding["actual622"]["source_pins"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         binding["actual622"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         binding["actual622"]["modules"]["sha256"] == ACCEPTED["modules_sha256"] and
         binding["actual622"]["root_acceptance"] is not None and
         binding["native_consumer_dispatch"] == dispatch,
         "Actual forest622 or its separately reviewed native dispatch remains unbound")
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
        need(re.findall(r"^namespace (\S+)$", text, re.M) == [name.removeprefix("P196.")],
             "Expected one module namespace")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]),
             "Original theorem headers differ")
    accepted = read_json(regular(c["root"], "accepted622/intake/modules.json"))
    need(len(accepted) == 622 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete = read_json(pinned(bundle, {key: STAGING["complete100_binding"][key]
                                       for key in ("path", "sha256", "bytes")}))
    need(complete["schema"] == "e8-adjacent18-nine-interval-logical100-complete-records-v1" and
         complete["count"] == len(complete["records"]) == 100 and
         complete["original_local616_count"] == 100 and complete["canonical_map_created"] is False,
         "Original100 logical record scope differs")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete original record changed: " + name)
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual622")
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
        need(local_pending == set(TARGET_ORDER[:positions[name]]),
             "Only the fixed Adjacent18 to NineScan to Interval predecessor chain is permitted")
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source original project dependency closure differs")
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]},
          {"module": TARGET_ORDER[2], "imports": [TARGET_ORDER[1]]}] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 100 and
         all(complete["per_target"][name]["names"] ==
             next(item for item in specification["targets"] if item["module"] == name)
             ["required_project_dependency_names"] for name in TARGET_ORDER),
         "Exact accepted union100 and two pending predecessor edges differ")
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
    prior_phase(c, "restore", "EXACT_SOURCE_AND_ORIGINAL622_RESTORED")
    need(accepted_metadata(c) == ACCEPTED, "Actual622 changed before preparation")
    check_source(c, "prepare-initial")
    bundle, plan = build_actual_specification(c)
    dependencies = validate_primitive_plan(c, bundle, plan)
    prepared = [(TARGET_BINDINGS[name]["path"],
                 regular(bundle, "source/" + name.replace(".", "/") + ".lean")) for name in TARGET_ORDER]
    prepared.append((NEW_PLAN, regular(bundle, "proof_plan.json")))
    prepared += [(item["path"], regular(bundle, item["bundle_path"]))
                 for item in STAGING["evidence_copies"]]
    prepared += [(item["path"], regular(c["root"] / "accepted622/intake", item["filename"]))
                 for item in STAGING["actual_metadata"]]
    need(len(prepared) == len({name for name, _ in prepared}) == 48, "Exact fresh data-write scope differs")
    writes = []
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
        writes.append({key: item[key] for key in ("path", "sha256", "bytes")})
        writes[-1]["replaced_original_sha256"] = None
    for path, source in prepared:
        binding = copy_file(source, c["source_repo"] / relative(path))
        writes.append({"path": path, **binding, "replaced_original_sha256": None})
    need(len(writes) == len({item["path"] for item in writes}) == STAGING["fresh_write_count"] == 55,
         "Exact complete control/source write scope differs")
    need(git_status(c, "exact-staged-inputs") == {item["path"]: "??" for item in writes},
         "Unexpected source changes")
    review_dir = c["evidence"] / "staging"
    need(not os.path.lexists(review_dir), "Preserve previous staging record")
    review_dir.mkdir()
    output = {"path": NEW_PLAN, "sha256": sha(c["source_repo"] / NEW_PLAN),
              "bytes": (c["source_repo"] / NEW_PLAN).stat().st_size}
    write_json(review_dir / "STAGING_REVIEW.json", {
        "schema": "e8-adjacent18-nine-interval-source-staging-review-v1",
        "status": "STAGED_SOURCE_ONLY_NOT_RUN", "helper_sha256": sha(Path(__file__)),
        "base_head": SOURCE, "base_tree": SOURCE_TREE, "base_plan_sha256": SOURCE_PLAN_SHA,
        "native_input": ACCEPTED,
        "initial_git_status_before_validator_overlay": [],
        "initial_git_status": {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS},
        "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "source_plan_outputs": {COHORT_ID: output}, "writes": writes,
        "selected_target_count": 3, "selected_endpoint_count": 9,
        "accepted_dependency_count": len(dependencies),
        "accepted_dependency_bindings": dependencies, "all_accepted_source_files_preserved": True,
        "all_new_targets_uncompiled": True, "compiler_invoked": False, "checker_invoked": False,
        "intake_main_invoked": False, "predicate_evaluated": False, "catalog_invoked": False,
        "git_mutation": False, "source_commit_or_context_created": False,
        "new_acceptance_claimed": False})
    checked_staging(c, "post-stage")
    git(c, "working-diff", ["diff", "--binary", "--no-ext-diff", "--no-textconv",
        "--output=" + str(c["evidence"] / "STAGED_WORKING_DIFF.patch"), SOURCE, "--"])
    need(accepted_metadata(c) == ACCEPTED, "Original622 metadata changed while staging")
    return {"status": "ADJACENT18_NINE_INTERVAL_STAGED_SOURCE_ONLY_NOT_COMPILED", "accepted_input": ACCEPTED,
        "source_plan": output, "source_input_plan_sha256": STAGING["proof_plan"]["sha256"],
        "staging_review_sha256": sha(review_dir / "STAGING_REVIEW.json"),
        "target_count": 3, "printed_endpoints": 9, "required_project_dependencies": 100,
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
    need(record["schema"] == "e8-adjacent18-nine-interval-source-staging-review-v1" and
         record["status"] == "STAGED_SOURCE_ONLY_NOT_RUN" and
         record["helper_sha256"] == sha(Path(__file__)) and
         record["base_head"] == SOURCE and record["base_tree"] == SOURCE_TREE and
         record["base_plan_sha256"] == SOURCE_PLAN_SHA and record["native_input"] == ACCEPTED,
         "Source staging has not produced the fixed three-source, nine-endpoint scope")
    need(record["all_accepted_source_files_preserved"] is True and
         record["all_new_targets_uncompiled"] is True and
         record["initial_git_status_before_validator_overlay"] == [] and
         record["initial_git_status"] == {item["path"]: "??" for item in SOURCE_CONTROL_BINDINGS} and
         record["selected_target_count"] == 3 and record["selected_endpoint_count"] == 9 and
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
    prior = prior_phase(c, "prepare", "ADJACENT18_NINE_INTERVAL_STAGED_SOURCE_ONLY_NOT_COMPILED")
    need(accepted_metadata(c) == ACCEPTED, "Original622 changed before source freeze")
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
    copy_file(regular(c["source_repo"], NEW_PLAN), out / "adjacent18_nine_interval_source_pins.json")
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
        "Freeze reviewed Adjacent18, NineScan and Interval nine endpoints over original fixed622"])
    commit = digest(git(c, "new-head", ["rev-parse", "HEAD"]).strip(), 40)
    tree = digest(git(c, "new-tree", ["rev-parse", "HEAD^{tree}"]).strip(), 40)
    need(tree == candidate_tree and git(c, "new-parent", ["rev-parse", "HEAD^"]).strip() == SOURCE,
         "Frozen source parent or tree differs from intent")
    check_source(c, "frozen-source", commit, tree)
    write_json(out / "ACTUAL_SOURCE_COMMIT.json", {"status": "LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED",
        "source_commit": commit, "source_tree": tree, "parent_commit": SOURCE,
        "local_branch": LOCAL_BRANCH, "remote_ref_mutations": 0, "new_acceptance_claimed": False})
    bundle = out / "adjacent18_nine_interval_source.bundle"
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
    need(accepted_metadata(c) == ACCEPTED, "Original622 metadata changed during local freeze")
    result = {"schema": "e8-adjacent18-nine-interval-source-freeze-receipt-v1",
        "status": "ADJACENT18_NINE_INTERVAL_FROZEN_NOT_COMPILED", "source_commit": commit, "source_tree": tree,
        "parent_commit": SOURCE, "bundle_base": BASE, "branch": LOCAL_BRANCH,
        "bundle": {"path": "adjacent18_nine_interval_source.bundle", "sha256": sha(bundle), "bytes": bundle.stat().st_size},
        "source_plan": record["source_plan_outputs"][COHORT_ID], "actual_input": ACCEPTED,
        "source_input_plan_sha256": record["source_input_plan_sha256"],
        "staging_review_sha256": sha(c["evidence"] / "staging/STAGING_REVIEW.json"),
        "source_validation_sha256": sha(c["evidence"] / "SOURCE_VALIDATION.json"),
        "changed_files_sha256": sha(out / "CHANGED_FILES.json"),
        "source_delta_sha256": sha(out / "SOURCE_DELTA.patch"),
        "target_count": 3, "printed_endpoints": 9, "literal_modules": 0, "proof_modules": 3,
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




